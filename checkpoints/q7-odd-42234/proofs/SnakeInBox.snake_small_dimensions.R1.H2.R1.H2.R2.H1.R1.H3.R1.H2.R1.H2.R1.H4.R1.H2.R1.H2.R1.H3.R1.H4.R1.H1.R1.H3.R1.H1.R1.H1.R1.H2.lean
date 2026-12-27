import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1650216 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1387141674337452052) (lf 1826911) (lf 3547567)) (node (lf 7969822186296669536392) (lf 5033730115) (lf 108203214782563847118569510) (lf 3473751)) (node (lf 6644129827) (lf 120410282221763) (lf 69826572574823) (lf 123155503644696)) (node (lf 129205167022243) (lf 5570600981) (lf 7986667575) (lf 139653010145376))) (node (node (lf 13691617436) (lf 12416639145) (lf 140202833862871) (lf 3244315)) (node (lf 837756402579759250) (lf 112713432342723) (lf 7584161865) (lf 3506533)) (node (lf 11544101029) (lf 14832738507) (lf 140203907735759) (lf 102266795671606)) (node (lf 11879686309) (lf 118761685827734) (lf 8523833435) (lf 11879686309))) (node (node (lf 204821) (lf 103366643761306) (lf 53332690051153) (lf 3522869)) (node (lf 14832345237) (lf 118211393167559) (lf 58830516477995) (lf 3457393)) (node (lf 819750800968704162) (lf 14027448519) (lf 62129856946257) (lf 128655343566906)) (node (lf 11879702695) (lf 14564384921) (lf 115457138711704186634747966) (lf 11879702695))) (node (node (lf 118208171532435) (lf 69823216672799) (lf 811043) (lf 3424585)) (node (lf 12819095707) (lf 128106595147973) (lf 7315742765) (lf 3473789)) (node (lf 8560118009301034123428) (lf 12396716465226540220488) (lf 9445818463007429755056) (lf 131954818023496)) (node (lf 131953275027628) (lf 120960977551514) (lf 8657969249) (lf 131953275027628)))) (node (node (node (lf 13020446866) (lf 93696104730989123407855654) (lf 69825498701911) (lf 3195149)) (node (lf 50029725442067) (lf 13624713411) (lf 131407143297191) (lf 3440987)) (node (lf 93469629776035) (lf 129207314768067) (lf 69826572574767) (lf 139648178307096)) (node (lf 1053944579064422562) (lf 1531274456344330260) (lf 1908953) (lf 131957099724906))) (node (node (lf 1695919) (lf 1531963) (lf 122610245099727) (lf 3408169)) (node (lf 2214830101) (lf 13691846853) (lf 132506789404841) (lf 3424615)) (node (lf 56628540153895) (lf 15906513101) (lf 131407411994799) (lf 119858981978166)) (node (lf 15906218149) (lf 5973401673) (lf 8255135803) (lf 15906218149))) (node (node (lf 10470228117) (lf 499771) (lf 141302345490653) (lf 3506487)) (node (lf 4228128799) (lf 127007486173379) (lf 131407546245323) (lf 3424627)) (node (lf 26940786663461) (lf 14966972619) (lf 111225898279994892218925104) (lf 1753174)) (node (lf 12819226795) (lf 14564270233) (lf 141304358887647) (lf 12819226795))) (node (node (lf 963857191877664914) (lf 105015911309471) (lf 7315677253) (lf 3195211)) (node (lf 14966841503) (lf 128106595131529) (lf 7584194605) (lf 3383707)) (node (lf 8560118009301034107016) (lf 132506252353743) (lf 974899) (lf 126458199326806)) (node (lf 483379) (lf 6510321755) (lf 141304291786976) (lf 483379)))) (node (node (node (lf 11275534473) (lf 104465954168998) (lf 69825364451415) (lf 3211535)) (node (lf 10404368998033204142098) (lf 4899512387) (lf 1071984270166769830) (lf 3440993)) (node (lf 3020234789) (lf 5436448843) (lf 110620845065368920025317422) (lf 109962437656616)) (node (lf 4094042157) (lf 103367511432038939215151126) (lf 17248886969) (lf 4094042157))) (node (node (lf 10134659219) (lf 94905178124558541550665770) (lf 140202699612319) (lf 3309867)) (node (lf 10805813403) (lf 56630687899719) (lf 16175145161) (lf 3391851)) (node (lf 127004935774371) (lf 1695823) (lf 140203773452463) (lf 131953610063926)) (node (lf 4228259887) (lf 48934106505241) (lf 1711438235333132348) (lf 4228259887))) (node (node (lf 47832447000599) (lf 12685099180) (lf 8302034753247350751392) (lf 3440955)) (node (lf 4228112407) (lf 1035941177416278210) (lf 130857723322538) (lf 3252619)) (node (lf 97318121824421) (lf 16040845519) (lf 141303419347153) (lf 1917034)) (node (lf 16040583343) (lf 104576584825608357357961242) (lf 140754603065566) (lf 16040583343))) (node (node (lf 84626873552489231146975240) (lf 140200551833775) (lf 1603338648525766692) (lf 3375445)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 132507057873069) (lf 3506559)) (node (lf 10994736874783114616866) (lf 1080978823360118984) (lf 811059) (lf 123159932829786)) (node (lf 3691405347) (lf 6510321693) (lf 3219847) (lf 3691405347)))) (node (node (node (lf 147339658756124) (lf 1515577) (lf 123710025195727) (lf 3326223)) (node (lf 120409073885339) (lf 5167980613) (lf 7047274569) (lf 3375461)) (node (lf 95119098552483) (lf 7315529805) (lf 132507192090799) (lf 126455112319016)) (node (lf 11879686315) (lf 122610110881991) (lf 1007723) (lf 11879686315))) (node (node (lf 1220629) (lf 105015911211163) (lf 9371954918371161129118) (lf 3391797)) (node (lf 10805813397) (lf 12027736546106405347394) (lf 1080992019110232232) (lf 3309935)) (node (lf 100617059360931) (lf 7449731147) (lf 9372026984762365821102) (lf 117660227125306)) (node (lf 4228243495) (lf 123709622509769) (lf 2089087) (lf 4228243495))) (node (node (lf 118207768879251) (lf 69823216705591) (lf 9445746396616225063072) (lf 3547567)) (node (lf 10805829783) (lf 44535120453701) (lf 1941613) (lf 3375485)) (node (lf 101716168319113) (lf 53331750395977) (lf 9445818464107210014896) (lf 119860189937736)) (node (lf 1369155862660497452) (lf 122610245001371) (lf 2105473) (lf 1369155862660497452))) (node (node (lf 101715631349897) (lf 1144019321196298398) (lf 61029942616135) (lf 3490133)) (node (lf 123156108132508) (lf 58829979607107) (lf 131957301805228) (lf 1245208)) (node (lf 129205167038635) (lf 680003) (lf 8523800663) (lf 139652607492186)) (node (lf 4094058533) (lf 123709890977997) (lf 3416479) (lf 4094058533))))) (node (node (node (node (lf 1335443) (lf 1387139474911428628) (lf 53332690034775) (lf 3383707)) (node (lf 7969822190145161576584) (lf 5033746499) (lf 108203214782563297027211302) (lf 3490135)) (node (lf 11208532131) (lf 129207314784459) (lf 62129856897103) (lf 126454038577176)) (node (lf 837765199746654370) (lf 1531274456747098180) (lf 2105577) (lf 128658296356966))) (node (node (lf 148439304618014) (lf 12416639129) (lf 123710025162911) (lf 3277083)) (node (lf 981871590655615122) (lf 112163609419970) (lf 7584161833) (lf 3539301)) (node (lf 1368103) (lf 15906480331) (lf 140203907735727) (lf 1490998)) (node (lf 12685025453) (lf 122060220711062) (lf 8523833403) (lf 12685025453))) (node (node (lf 237589) (lf 104466155389082) (lf 53332555735073) (lf 3359031)) (node (lf 14832607389) (lf 127007486189767) (lf 109412288176133265261609034) (lf 3482023)) (node (lf 1035923583082487970) (lf 14966989007) (lf 111225898279995991999184976) (lf 131953878499386)) (node (lf 12819243183) (lf 15101272265) (lf 115457138711704186634616894) (lf 12819243183))) (node (node (lf 118209782145171) (lf 11732412989545260630046) (lf 7181492323) (lf 3457353)) (node (lf 14966579355) (lf 128107668906183) (lf 925805) (lf 3506557)) (node (lf 8560081976655523119240) (lf 12396716473473078771788) (lf 1007735) (lf 139651399532616)) (node (lf 131953275027624) (lf 122060489179290) (lf 17249067249) (lf 131953275027624)))) (node (node (node (lf 40134926082057) (lf 93696104730989123407855638) (lf 53332690001951) (lf 3244301)) (node (lf 50031738724379) (lf 13624729795) (lf 130857454854342) (lf 3318163)) (node (lf 1351717) (lf 981897982156300482) (lf 69826438324327) (lf 100066832859176)) (node (lf 1417261) (lf 1531274456746983444) (lf 1908921) (lf 139653681234026))) (node (node (lf 13825851550) (lf 34638710399019) (lf 140202699612375) (lf 3457321)) (node (lf 4093911069) (lf 1630279) (lf 15638257865) (lf 3457383)) (node (lf 56628003266595) (lf 14832738501) (lf 140203773485263) (lf 123157516910646)) (node (lf 15906349229) (lf 5973401625) (lf 8657936477) (lf 15906349229))) (node (node (lf 1237015) (lf 4094124077) (lf 123710025113761) (lf 3522871)) (node (lf 6375612447) (lf 127008023044291) (lf 130307900137643) (lf 3473779)) (node (lf 57728186064937) (lf 16040714443) (lf 141303419363561) (lf 1785946)) (node (lf 16040452267) (lf 1794139) (lf 141304358887615) (lf 16040452267))) (node (node (lf 963870386419851410) (lf 140200551866551) (lf 7315677221) (lf 3178833)) (node (lf 8191210140627843104918) (lf 8560262142083443769540) (lf 893005) (lf 3408255)) (node (lf 1400875) (lf 132506252353741) (lf 1007715) (lf 128657222615126)) (node (lf 417827) (lf 53332555816989) (lf 3162371) (lf 417827)))) (node (node (node (lf 13423018121) (lf 104465954168982) (lf 69825364418639) (lf 3244303)) (node (lf 87421711769747) (lf 4899512387) (lf 130857387475110) (lf 3473761)) (node (lf 3020234789) (lf 5167996997) (lf 132507192090855) (lf 117659019165736)) (node (lf 7315267629) (lf 103367511405016791359471638) (lf 17248755897) (lf 7315267629))) (node (node (lf 10403094675) (lf 94905178124558541550665754) (lf 140202699579599) (lf 3178801)) (node (lf 10537361557) (lf 56630687883331) (lf 16175145129) (lf 3441003)) (node (lf 100617059377319) (lf 6376005711) (lf 9372026984762366017742) (lf 139650191573046)) (node (lf 7449485359) (lf 6510288969) (lf 1711438235333001276) (lf 7449485359))) (node (node (lf 47832447049751) (lf 12685099164) (lf 9445746397716005191840) (lf 3522875)) (node (lf 6375596055) (lf 1035945575865450695) (lf 1071986469458493610) (lf 3449251)) (node (lf 101716705222823) (lf 1712209) (lf 141303419314385) (lf 1966192)) (node (lf 8781505959783715651750) (lf 122610379350219) (lf 140754603065534) (lf 8781505959783715651750))) (node (node (lf 84628054252200188107194376) (lf 140200551833759) (lf 1603340847549022244) (lf 3391829)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 131957302051020) (lf 92369177608216)) (node (lf 102816082665643) (lf 1080987069898670284) (lf 679987) (lf 126458467762266)) (node (lf 3691405331) (lf 6510321741) (lf 3227907) (lf 3691405331)))) (node (node (node (lf 1417373) (lf 3825655849) (lf 140202833862875) (lf 3277079)) (node (lf 120407194820755) (lf 5167980613) (lf 7047274537) (lf 3391845)) (node (lf 94569275629730) (lf 6241755205) (lf 140203907735783) (lf 128654135607336)) (node (lf 11611234469) (lf 122609976533143) (lf 1007707) (lf 11611234469))) (node (node (lf 1677893651) (lf 104466222637226) (lf 9371954918370892693662) (lf 3424565)) (node (lf 12684894365) (lf 113812943986883) (lf 1925227) (lf 3375473)) (node (lf 127005338427555) (lf 6375989319) (lf 9372026984762097385646) (lf 119859250413626)) (node (lf 7449468967) (lf 15101272279) (lf 70927023726687) (lf 7449468967))) (node (node (lf 100615985504407) (lf 69823216705583) (lf 843875) (lf 3211591)) (node (lf 12819112095) (lf 99135754527527676485877828) (lf 7584194667) (lf 3391869)) (node (lf 128105521160357) (lf 62127843418185) (lf 8892402629997261095088) (lf 123158724870216)) (node (lf 132503030849705) (lf 122060556427466) (lf 8658083953) (lf 132503030849705))) (node (node (lf 6789122479188201341064) (lf 1144019321196232862) (lf 108203214782563847118798918) (lf 3359063)) (node (lf 2885984291) (lf 12175256455500821782594) (lf 1957999) (lf 109961363914776)) (node (lf 102816082649251) (lf 679955) (lf 8523800631) (lf 126458870415456)) (node (lf 4094058517) (lf 123709890977949) (lf 3449251) (lf 4094058517))))) (node (node (node (node (lf 1597587) (lf 1387141673934684180) (lf 53332690034767) (lf 3227913)) (node (lf 7969822190145161560200) (lf 6644392003) (lf 131407277777095) (lf 3359067)) (node (lf 11476967587) (lf 120410416439491) (lf 62129856897071) (lf 128653061865496)) (node (lf 1053937981860438178) (lf 1531274456747098132) (lf 2105561) (lf 131956831289446))) (node (node (lf 1433759) (lf 12416524441) (lf 140202833862863) (lf 3178785)) (node (lf 1286173) (lf 13423386818) (lf 7047028777) (lf 3359079)) (node (lf 56627600613411) (lf 14027432133) (lf 140203773485287) (lf 109963377180726)) (node (lf 15906250925) (lf 1777753) (lf 8255266907) (lf 15906250925))) (node (node (lf 86321931657363) (lf 1548349) (lf 106390194929471084095537232) (lf 3408183)) (node (lf 2214846491) (lf 127008023060679) (lf 109412288176133265261609002) (lf 3359091)) (node (lf 1035927981531652258) (lf 16040730831) (lf 111225898279995991999184944) (lf 139650460008506)) (node (lf 16040468655) (lf 123709622395033) (lf 115457138711701987074490430) (lf 16040468655))) (node (node (lf 118209782210711) (lf 11732696719070832476190) (lf 6913024067) (lf 3490121)) (node (lf 12819095703) (lf 128107132035269) (lf 7584194637) (lf 3539325)) (node (lf 8560118005452542083208) (lf 123709085573321) (lf 974947) (lf 119861129461846)) (node (lf 131953275011240) (lf 1810525) (lf 17249067233) (lf 131953275011240)))) (node (node (node (lf 145140367032329) (lf 93696104703966975552176150) (lf 69825498701903) (lf 3326221)) (node (lf 50031738707987) (lf 111063963566275) (lf 130857454854310) (lf 3375457)) (node (lf 2751766563) (lf 1053955576194228418) (lf 69826438291535) (lf 102265856147496)) (node (lf 3020251173) (lf 1761367) (lf 1777849) (lf 139654083887216))) (node (node (lf 1812111379) (lf 33539064487979) (lf 122610245099679) (lf 3162411)) (node (lf 4093878293) (lf 56629748359235) (lf 15638257833) (lf 3506535)) (node (lf 96218610196643) (lf 15906480325) (lf 140203773485231) (lf 126456051843126)) (node (lf 8707709976289488486564) (lf 53332287348809) (lf 7315628093) (lf 8707709976289488486564))) (node (node (lf 30238247673875) (lf 499757) (lf 141302345474209) (lf 3359035)) (node (lf 4228112411) (lf 127008023109831) (lf 131407411765419) (lf 3506547)) (node (lf 89464347826477860678582308) (lf 14966972615) (lf 132507192074449) (lf 1835104)) (node (lf 12819226791) (lf 52233044189259) (lf 141304358756543) (lf 12819226791))) (node (node (lf 18143619768341) (lf 140200551866543) (lf 1603340847951921220) (lf 3211601)) (node (lf 1297054836638056472) (lf 8560226109437932765320) (lf 892973) (lf 3441023)) (node (lf 58827831877675) (lf 132506252353737) (lf 1007699) (lf 131955757547606)) (node (lf 417811) (lf 761947) (lf 3187075) (lf 417811)))) (node (node (node (lf 13423149193) (lf 101167352037526) (lf 69825364418591) (lf 3260687)) (node (lf 120407194837147) (lf 5167947843) (lf 1908841) (lf 3490145)) (node (lf 335909) (lf 5436448837) (lf 140203907735787) (lf 119858042454056)) (node (lf 4094009381) (lf 103367511432038939215052822) (lf 140753059381432) (lf 4094009381))) (node (node (lf 10403111059) (lf 94905178115550791936065562) (lf 140202699579551) (lf 3211569)) (node (lf 12684861595) (lf 56630687948871) (lf 132506789159081) (lf 3457387)) (node (lf 127005338443943) (lf 7449747535) (lf 9372026984762366017710) (lf 1523770)) (node (lf 4228243499) (lf 6510288921) (lf 1711434935858593852) (lf 4228243499))) (node (node (lf 10256632915856673923090) (lf 12684984476) (lf 9445746397716005126304) (lf 3277119)) (node (lf 6375858207) (lf 1035945575865442498) (lf 129758144315562) (lf 3187075)) (node (lf 97318121824393) (lf 53331750412361) (lf 141303419117745) (lf 2080894)) (node (lf 62125695672361) (lf 122610379350171) (lf 140754602934462) (lf 62125695672361))) (node (node (lf 101715094462601) (lf 860289795624386718) (lf 1603340847951675428) (lf 3424597)) (node (lf 123705863938201) (lf 1663051) (lf 131957302050988) (lf 100065759117336)) (node (lf 102815948431523) (lf 712787) (lf 13651140118577370775602) (lf 128657491050586)) (node (lf 3959840803) (lf 761933) (lf 3326211) (lf 3959840803)))) (node (node (node (lf 1679517) (lf 3825655833) (lf 123710025195679) (lf 3375385)) (node (lf 120409073901723) (lf 598085) (lf 62129454243913) (lf 3424613)) (node (lf 11275640994) (lf 14027432139) (lf 132507192058063) (lf 131952670539816)) (node (lf 12684992683) (lf 122060287959238) (lf 1007675) (lf 12684992683))) (node (node (lf 172051) (lf 104466222637210) (lf 9371950412022486253726) (lf 3473717)) (node (lf 14832378013) (lf 118210990497987) (lf 61030076801099) (lf 3408241)) (node (lf 127005875298467) (lf 7449862223) (lf 9372022478413690945710) (lf 123157785346106)) (node (lf 7449600047) (lf 123709622509721) (lf 69826438225983) (lf 7449600047))) (node (node (lf 118208171548823) (lf 69823216705567) (lf 876643) (lf 3342663)) (node (lf 14966595743) (lf 99135754527523827993837576) (lf 7584194667) (lf 3416479)) (node (lf 101716705222793) (lf 62128917192777) (lf 9445818464107209818288) (lf 126457259802696)) (node (lf 132503030833321) (lf 999920078253801626) (lf 8658083937) (lf 132503030833321))) (node (node (lf 7969714099905612644488) (lf 1144019320927797406) (lf 108203214782563847118798886) (lf 3408215)) (node (lf 2886000675) (lf 12175328513094859710530) (lf 62129856929895) (lf 117657945423896)) (node (lf 129204361715875) (lf 6107619411) (lf 7986798679) (lf 128657893703776)) (node (lf 3422855189) (lf 121510666272924) (lf 3482023) (lf 3422855189))))) (node (node (node (node (lf 1597603) (lf 1499191) (lf 69825498701915) (lf 3178765)) (node (lf 1269787) (lf 13356277955) (lf 128108608413863) (lf 3391835)) (node (lf 11476983971) (lf 129207314800843) (lf 69826572574799) (lf 131951596797976)) (node (lf 1053944579064430763) (lf 1531272257321074708) (lf 2105529) (lf 139653412798566))) (node (node (lf 1695903) (lf 101717040758936) (lf 140202833862815) (lf 3211553)) (node (lf 1946378261) (lf 13691822274) (lf 16175145191) (lf 3408231)) (node (lf 56628003282983) (lf 14832771277) (lf 131407411994831) (lf 117659958689846)) (node (lf 12684992677) (lf 6510288983) (lf 8255266875) (lf 12684992677))) (node (node (lf 10470203538) (lf 4094124061) (lf 106390194929471084095537184) (lf 3424567)) (node (lf 2214846487) (lf 118211393151171) (lf 109412288167125515646877738) (lf 3391859)) (node (lf 1384489) (lf 13893198023) (lf 111225898279995991998988336) (lf 1638472)) (node (lf 11745452199) (lf 15101272217) (lf 115457101795695841518534718) (lf 11745452199))) (node (node (lf 819742003801809042) (lf 105015911309487) (lf 6913024035) (lf 3162443)) (node (lf 14966579351) (lf 128107668906181) (lf 7584194605) (lf 3359103)) (node (lf 8560118009301034123400) (lf 132505178595529) (lf 974931) (lf 123159664394326)) (node (lf 450611) (lf 6510321755) (lf 17248952545) (lf 450611)))) (node (node (node (lf 110512261243017) (lf 105015777091735) (lf 69825498701855) (lf 3162383)) (node (lf 10404224882845128286226) (lf 1613893) (lf 127558852591782) (lf 3408225)) (node (lf 303139) (lf 1053962173398212802) (lf 69826438291503) (lf 1376296)) (node (lf 4094009387) (lf 103367511432038939215151174) (lf 17248887001) (lf 4094009387))) (node (node (lf 3422740499) (lf 33539064487963) (lf 140202699612367) (lf 3260715)) (node (lf 6241624093) (lf 56630151028807) (lf 128108608430249) (lf 3359083)) (node (lf 100616656707747) (lf 15906611405) (lf 140203773452495) (lf 128655075131446)) (node (lf 3288719399) (lf 53332287348761) (lf 1711438235333132380) (lf 3288719399))) (node (node (lf 30238650343447) (lf 499741) (lf 9445746397716005191888) (lf 3391803)) (node (lf 6375596059) (lf 963883583378350274) (lf 130857723322570) (lf 3539315)) (node (lf 89464347826474012186542088) (lf 16040714439) (lf 141303419363505) (lf 1884262)) (node (lf 16040452263) (lf 104576584825608357357961290) (lf 140203773386943) (lf 16040452263))) (node (node (lf 13745439023113) (lf 140200551866527) (lf 1603340847951921188) (lf 3342673)) (node (lf 1297089471455674396) (lf 8560262138234951729288) (lf 132507057873101) (lf 3473791)) (node (lf 58827831861283) (lf 1008921229322191048) (lf 811091) (lf 139652339056726)) (node (lf 3959873587) (lf 794717) (lf 3195139) (lf 3959873587)))) (node (node (node (lf 368669) (lf 104465886920854) (lf 123710025195735) (lf 3293455)) (node (lf 120407060603027) (lf 565315) (lf 7584161895) (lf 3514795)) (node (lf 368677) (lf 6241787981) (lf 132507192090831) (lf 123156577386536)) (node (lf 7315365933) (lf 103367511432038389123694614) (lf 1040507) (lf 7315365933))) (node (node (lf 84672462880915) (lf 105016045559963) (lf 8265145767599913156766) (lf 3375413)) (node (lf 14832345243) (lf 12027664488512367419458) (lf 15638012073) (lf 3285391)) (node (lf 127005875314855) (lf 5302214727) (lf 8855513644349823500462) (lf 109963645616186)) (node (lf 7449468971) (lf 5973286937) (lf 1711438234393477180) (lf 7449468971))) (node (node (lf 87421443301523) (lf 1564735) (lf 9445746397715736690848) (lf 3350935)) (node (lf 10805829787) (lf 1646665) (lf 130857655943338) (lf 3219847)) (node (lf 101716705222821) (lf 62128917192783) (lf 9445818464107210014928) (lf 117661166649416)) (node (lf 1369121227842879528) (lf 121510733373595) (lf 140203706269886) (lf 1369121227842879528))) (node (node (lf 101715094446217) (lf 1144019321196298414) (lf 1892455) (lf 3473749)) (node (lf 88521290514584) (lf 58829979623499) (lf 130307833036972) (lf 102264782405656)) (node (lf 129204227498147) (lf 745555) (lf 8523800679) (lf 131956025983066)) (node (lf 3959840787) (lf 761885) (lf 3350935) (lf 3959840787)))) (node (node (node (lf 1679533) (lf 3825541145) (lf 123710025162959) (lf 3490073)) (node (lf 120409073868947) (lf 630853) (lf 62129454243881) (lf 3457381)) (node (lf 11544076450) (lf 13758980293) (lf 132507192058031) (lf 139649252048936)) (node (lf 15906218155) (lf 122060287959190) (lf 8523833451) (lf 15906218155))) (node (node (lf 1946361877) (lf 855787295844155546) (lf 1843297) (lf 3506485)) (node (lf 12684861589) (lf 127007083520195) (lf 61030076801067) (lf 3441009)) (node (lf 127005875364007) (lf 14027448523) (lf 1974385) (lf 126456320278586)) (node (lf 11879702699) (lf 14564384969) (lf 115457138711704186634747998) (lf 11879702699))) (node (node (lf 118209782161559) (lf 69823216672815) (lf 811075) (lf 3408201)) (node (lf 10671579287) (lf 99135754527527676485861384) (lf 893035) (lf 3441021)) (node (lf 6789194545579406164104) (lf 12396644407632502292552) (lf 9445818464106941382832) (lf 128656283091016)) (node (lf 97318457409704) (lf 122060556427418) (lf 70927023743073) (lf 97318457409704))) (node (node (lf 7969822190145161576596) (lf 4765294659) (lf 108203214755541699262988326) (lf 3424599)) (node (lf 3422904355) (lf 120410416455883) (lf 69826572574827) (lf 119856968712216)) (node (lf 129205167055019) (lf 5839151171) (lf 7986798647) (lf 131956428636256)) (node (lf 1387141674337452068) (lf 123160135041180) (lf 3514795) (lf 1387141674337452068))))))
set_option maxRecDepth 524288 in
private def p1650216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c01148f388421752478c261081f103c2e148ef8ade11b2373c4dd0b611b062ac83290abd1a4e2ed835d0dce2172324c6c10d861a4a1cac1e70b02014410e820d0c920e52476c6db0cf923ae2cb85b08bdf17bc00045f183ae00642f8863491d305fc11d48e7896e0f242ca48e5806602cc02348e3820a047a470c1070475186600783c90105140e2cd83e90b5d099628185050046186413248df896e0efc2ca48dd8a1616fa448c18104751a9644886a491b71b6c35e44f5848608ec05a87b089e713cc00f84f48f9f16643e748d988b615dc280847c91af04dc10848d58f3e1c8a469c8d30af616043b748d38e4e15e439948d18f0e15e43b44279827a085a13bc279004a09da467c261082a170a1d8c05107620e4a0adc2cf06820d3c2ad415982b6056417948cd86ba13f424e84dd0a85232e1d388708a23116c28846c78d8e15d2464c52304da174a463c29d0e8d231621a84330055230e1d9837710e923060f481e70e411f6614e87d908da1ee436548bd80561efc45e48bf805609cc45ec4350ba922e608a88b9110522ee22d845d0f05183e36a860e91731fbc0ff487985120c3232ac47b0caa11b230dc57510f20e3a02ac02300aa185435b861a916f0e0c34f8470913f15f444f48b58dbe16d2459c59909be16ba42ec59710b922c62cb85ae915f125c23648ad89c60a74455c5af10220e0a33ac6d30ce922a629285d0914f178425085af0bf611ba34ec6d30d39224e2cb84e3101e224c2d746618da61982325c6590c95218e002803510c522962cf85c09147001416580670745228622d84e31095227e1c7847b0d561a0243ec3ad10f9227636186c08fe70d7416d46798cf21fcc100489b89b6117423746138c26008a34ac6970d2922662cc84dd0b5d225e002809f10c522562ce82490b65224e3ef86d88dcf150c37388918dd21aea447c53b099d223641085b2911720842df4889888e16cc443c6db0d1d221627e846308f5220e08a87da90df167c437414982921512440c041040521fe1d9887d86ba11122fcc1290aea11f42fc86c68c8f1b4c323487b8dda1aa636986a88c931a0c34b864890f319f436e86c690ef15f41ba82b1053a0e3c3d98382903b2074435467b8b0201441c846038ce2160402886030cf60e4243ac29d070521ce2f085ae90e30dd41c1486f89fe16fa436c221042921ae1ba838490d304f42494867827a123a432c30d07b5218e18683e290c30c341f0485f8a1611ea42ec4090b7d17ee2fd869c90b70d742a148598bb2174242bc50b08f9215626f85b490a7137c2d8485187e20de41bd87a28bdf1b5c2f746118c22008a303c6070031213e1ba884d80820e12425c29d08d917b63fb846c8bd717b42f5484985620e3a35cc0410401144614e846d0d3e0e0a0b7c0230a22185c34586b882db05b40b783d1079e022c04682f905ee1e8a423c565022a211c3f7846e908f15a40208115043e080a333c6d50ccd094e144831f054d0946129801b04a121162cb85b30db2180c373879e908704dc0b348418a3e20fe09d848c90470b34411483d80ca00aa41dc48b091e147c0a0483990721d6c1dd875690730efc1e18766906f0cac1534831906212842518710906b147c2af4833892e1da2039c21f001601ca418c761094a1c72417c82f0eba129438c482f8932126c388482d86960cfc2af43c5878a115a415c2c3091520a6297802a904f15840e28556904b04bc10a46638d86198a411c51d091520863f686d8903f14543e247e98fd20e3a33fc6d30cfd20763d9838e8cab1f7c34c42638046098c30cc6150d6e195219ac2b108f50cce19983348bef008c2fb86189037092411948198aee14342df4817813e090a40ac5b3102717ec31d48118bf619d2407c50108b611ea406c45b08fd202e09b848c901310242bc85c2900f10cc402c52f0ba1200e162848a8d3707340154335866a16fa31cc6dd0c7118ae20b839e8c3f1b7434d45fd8d2e187a241c50b09050cf62e1833d0b81053e31e814f0bfa18aa400c5750c6e1ba436247ff88520c1c1f147fd8a36174a36dc6dd0db517e62fc86a68ff710041cf47f9885a0e8a320c30907c5180630086408bff17fc33c47f7870e1a7e34f86c30ced1fd633c87f38d2e18fa3f8c65f0ce71b7433947ef8f7218f23f6c6e90dcd1fae21583a28c9b180c32646658bfe19923f4c67f0da61bb23f3c2c5091d1f96139827100551f8e311862f8d6e18ba3f0c1e9049207fa3efc6e90d491f7614e84708fb7116c23747d98b4a0ddc2ba47d7869e1f1a3eac5310fa70d3c01547d18302135a3e7c45d09b613123e6c131095a123a3e5c51309ad1f2622e84df09851abe37486ae8f8f074401547c58bc617423e1c32307c11f0604e802a8f7f09bc136802a8d571b0c35547958f2a00023dec26f086a175a3ddc09f07bd1ee62fe869e8f6f014410547b38f6619ea3dac42f00551ece30186708f43000408b87a08f63134426b81ab064600823d7c1cd02111eb618180208c231844304c0190be317c430447ab89fa11f22f5c5eb00011ea618484d48f4f00f43d2c0430f4700043d0c0190bd61b5430346438dd2190a3cfc57b04b217023cec2c507391e6e14e875a8f3315f423d42bb85761e5e182828c8f2b008c2f786d70c211e4e30880228bf717ec36f47918512133a3c7c05f0741) (ReplayFast.packedGroup 6 0x7520c8c5010aee125c22d85db0b2e138c2a1854506b60b6423686990f721fb437085c10b5e16c40dc81d5015e064430441b98a02125c2ed84e3037206c446c86a50a890cf612483ed04021fd41c2425b81be019a0eac33b01aa1e4a0dbc137044205920c6c4630f55052e289848c81f70ddc1e8402380461c3a067c0fb031a05c2011c01704b61d4c0a582490b4607a408a84a309c616c436f86d90d3a18ec32687ed08de08cc318833d019e008c3c9414b84b616f43a985a3087e1b744c986df0dc21b6434e863b113a1fb408a84a309c606ec0db81d5029625843048333053a19b41af425b8492168c3a9825b0b861bac36d854684b71d4c4c985a30db21fb42df850703d2092436f863b0d3a096c12e8793022a128c271802308dd264e12485a30a8f138c2d8414b8a86052c2a349838db219641e746e58ca61b924c0c5ff0d8925fe3a4897d88221d2a4bcc4a31137045444d46b98fea0e1a337c5bf10de14043c1463f8f721832318c5a304b6181628485c0897f118c3434247803219ba0ddc1e9048e25f20dbc29f09ca25820a4c041070d01b633f867512ce01b4435410d91b2138c0a487da802f005c3aa40a98c0a17d200bc0170e99008e08a89810bf9005e38782490b4607a405484bf07de225436c864d0fda08cc2e1833d0b82033c0f486d90c9a08c40db82330dbe18ec011860b0f2618c4311801706f606ec048810d12f902a612485a303d2095c12e825b122a0fbc44a86df0db21b8c33a863b0fda1a5435c86f9132618fc4c1897901521004204897e9327088c1d389530e911ae610f86b89027204c10044e986fe0e3a0eac1d509d215124c8c895110e11124c7c375071d2636255880293170efc3ce498993120f6a1f5c3eb01160f424c4c0e307c1261e1848008930b04e4108498384ba096c3c9494783de251a498c31d06dd18961f4874a815318fc223860f015224c225fc3e9080e22541f9c8210b8503b6076860f0c490d661f98358822304343d141018192111a00bc1e90dbe1b6431d86170c9a08cc1188101097e05c400b81110122260601e820492ff25ec3a4497d808608124bdc3c112a925e61028385021a06ea4b7c37b007a0e123f4c6ab0c19104e20987e9103118fe206896e8bfb118422f85ee888710244b342df8efe13fc3be41bb86f20dec2f740738c7e17f42ff863d0cc61ee402083b500160a740dd807308860b7a4bbc10703051fee32286eb0416170c02587fa92eb0dd43b749738c2a1a642374971859a00aa0ddc29d094a0e0c2b787dc836706cc0dd814c92df0ccc222496d853a11d24a1c9430ea125ae3a884ff0ea525a614e838a82ef05dc268496786ea0e424b2c1e9048e010c100496380160b7a4b0c11508e91e561a4887888cf119c3ca495f8a26122a4aec2030ade0e04238495b86f20dec2f5495990fe1c1a426c3b51099255e02086f292ab017c1cf4125824e04943ca435986b211124a9c05f042525460948856929f088c382494d8f120d743af494b8cce181a4a0c9410b7d25261d383a90eb5251e12c820a928b0d3c167494390de1d4a4a0c74f0a021d4a49fc08d0f4524f6139802a927716a43a5493983d21a1a0b6c6590d5e05b4262462183d617cc31049378e9215e43aa493588b6118415c49338e920e9c3a6400188c2117c22d838310d60a7401e800085730cdc000c2b900021972498c62501d924be2d185a10e7524b62d18912925707bc1044929886a00aa493c343069a0bc2492c70f09461d4a491c18109e9248626f872e8147038c051491f8396073c084491d91ea133a48dc0290692135c3678182923316742cc874090af118c2bb8856922f019c1d0491392261cd248ac2590e45244e45c87229217242c488c4df0f15243e45c873110de1cba261c4fd0985243607180a09217241c3c549099176137c236490788ba11b2482c4e309be1e2245cc57b04b2170a449c025087521de2ce85970e89217637f80510e51214e0318212901f166c2ce873a8dd3066426846dd8492167427186d3102616c236bc01d01411b5626786cf09f1046e082811a8da704543f046d186120a32367c4cf033e135a08dc19b02351b3608987da8d97176c44946c9893622e2363c3a910ed1ade2ee885c8d2f125c407468b8b32214a241c5770905195e0df89048033195c00c40018cae0002011c68b0045182e35b860a8be71b442f946058da21812334c6d70cd118b636a862c8c2f1b4c30b46878dba1b1a342c6dd0d0d193e36e864e8c2b1ba430a46598dd21a12329c6590ca51a0e34b86828aeb1b3c2ba46c58d9a15d230bc6c90ae9185636285748c1b1b2c2ba40238c2e008a305c6150045006630680188beb182c00c40018bea00022f9c5f3000105b62d3816c9127125c44947d988ba1f62132c50104c91a4e2bc8692914f138c453465588b61952288c4990a21228624e88a091e315ec47848cf8af6233a466c5e111990ec62c083b090bb15e442e480f8aee203a241c4630905239e11288e691b3125c46c4619844a1862441c49b11051e7e2d1879e8f9316643e448e38336238a43cc31f10f124160cc81e09207030c1ff8901803e095247fc3510686157a47ec559068a158247dc2d90a851b0e1838527099d1ad636186b491f3003c042463b8da618ea358c6dd0d6123de071823c91eb13bc27880208c1f)) (q (ReplayFast.packedGroup 6 0x2414200857f0ace0fbc05180b502da1cbc426894f042105b636c857f0ace159424f816d0e51127e36f869d0db2159c2b28211044205b44418714816b1c84441821104421c32051c4010ace158c121823b010e02d41e880a30e5200d410b400186ea00020cdc4e30335103e24f840e937b12644de49098bc22782039c21f00e50cf61bb833c804716e4011485f897624220c8c497032114d62bb885e8a6714cc0148534937f12844df440f8afe103a455c5991155278625089e08d73129435c4073894a01ca19ec1e9067901b61d5806c921f168c487492d845224b246ac5a311a90fae2d483ea85730a0c15c4935850a24d248dc3511235217e231885e8d4b16744f4449d893a1a92308c45d0c21212e285884a86b3147c1ac49b18af226c245cc5a3117127de292849292ef071c4bb49cf868e273a0c1c1050305096e01a825a93eb0a3c17549f38afa1d3a3eac57d0e9e16043ea8722936f22b439247d584e609c43ea85650ac61c3c08a802b0a5e26dc245834d058617443e288310e8e17642f2875313c21d324dbc52f0ace159424a8583095617443a38425053a0ea43a683ef116d20ae415802a8fab04dc256880b0faa123a495c035136d096612c892a93e30fbc465414f84d60842005c00b029e22024f7c5dd116127b62ce824904c127ae020821d04011036206881893d309242d849bd88b626f2477c6730c3e23ba4f3c12f04212796001804693c712dc17948ef91de0e0a4f0c29d13bf0fbc4e349dd800e0b3a4edc88d0b8127661f788b091db15e4204837507de0e3c47688b08be3192c2f882f093af116c23e49d5824204224e9c22300d1110e1d3844293a3139c30349cf85160b4214cc3f505320e0a4e6c30907b5272e04f82409393137c2374247848e0d824e3c4e3138b26ec23648ab89ba22aa308c4a10c21270e04f83e0938323341f786bd0db622624dfc35d053a150c1af846c937b0fbc1d9829d0a2211b42b689bb8f721b842d7419b8afe066a4c9c06b00f922962b685be80630214041803100d5213e17885f105e5212e2bb88a48f5f060426a46cd899206a43d784f48c0b09b429685d6836306c430246138756213a308c4db1095182e19780c3004112a634285a1079e03ec2e18339019a00b405381bd0c16184c3c986230be617f404781f50d0d0d662548355826a1232055c359088a111c1aa80ab0c2105b62d2816c89d30afc004427f83ce16044c9426584fe13a20d9c0c3016e08fa0cdc21b04c9064e2d084110b7d064627187da8307066c0c1412588121112089c29f052e0642088c45b022604440d9812482231f6c3668110824b04943c9814d032618220d9c127036611f2089c11302211fde02087f68feb14a43fa49b98a4a174a4dbc0df00d11fde252829d0fee1ae24dac42d073d268e0a181cf13451ae608a86b90ae21f72149c29308be11c22aac55502d126ce27d84d09363168420885c2935f0df42018390935b0fbc43844438af2110a0dbc4ad036d1e8e1ed8351099d032e295842f0bad032606480cb0b85152e2eb854b0ba90ef61de862a85230a443d149ab8b3212fa4d4c3ab0cf5269e1f6859b0b6526961bb83ed0709268e0e384d0934305fc26b499f83a209f24cec17f04da090a4cdc1850481266612a823c8cf301041d58679109d25a61db89688c070ddc1d5884f0822180a039c04100e5229e08a88a6932f12c42ca46b9822a129435c4261902616c2105c1410925034e2bd82610416034c2e1404f8af60984027820a932b101c2d085c307a2095c043823c9327116c30d48fb8c2e22d246cc33905f70a0417d410188160402029c053072117e615883b08667128c199440f89fa118c2fc425d8b460974207489b815e02b44354849883617523fac17f09a111a636d85af0ce61a1c234838280e7045403982028d730a743ee82030ade1ae23dbc6c50d060ec2352c2b108c61a923d9c5810f6d1eae042808101b203e23d0c29d022a22da3ccc6150db11b761d383750cf61ecc42646cb81c209d235fc0dd01f11aee2be88488d4b13f43cc466d803a006c27b464b89620bca321c64b0ae905261ba83ab02910e1e1ba83ab008219e41c345f786da0bc22f8c28705a9151e1b68458888308f40ce824284cb079c24b845b110604a434c87df0c8611f4106820901a209921afc61f0d790cce22e863f11350c5e227845901ba03da16cc29d06ee0a6e31f846c83d70f7c0eac3e301860c8401041b988c207ac30b4191821e1e82086c46103d61a1a06ac5db0b2e138c22d84970aee140408685c10b7e03540dc819108f6195436586a70d520c6c30f86db0d7e1f6c2d88543015e065430383330c1d06462ed85010aee165c08685c1037216fc24b845b09c6064435f86bd0d3a1b6c3ed846d0b5e16c418d80af032a07520c8c5970bb614042bb810d0b7e0cec0c885c10372035424b845b09c6150c30785f70cd6197414d846d0f721b842d7831708820d7a14dc33b04fe0c5415b840906bd0436280849708b6176c2cb84e30dda1bac377869d0d521b6c44e87db08da236408685af0b6215140ca831b035e02bc2f841918a0215dc24b845b0bb6165c27181910b7e1bb4377869d113a23ec2364191832214042bb849708b6176c2cb84e30d7e1af435d869d0db61fb43ed846d0b5e16c42e08195053602bc0dc81d58c12) (q (ReplayFast.packedGroup 6 0x114a542c17504752a0e1a8802a9503145c28c802a94ff08ec11e817914fb026401049c988ba272253dc1a7023d29e62e9849f042d29de2298457064e0dc253ac3ef116529ce25582ed05d60f2400849d98bba27624fac215091e27d42464a7186960f8c3f583db11ef02dc33048a581d223da2e2c5770b8a21ec4eb47798b2e166c3bc46ef8e8616a43bb43ad8d561bbc35686830a0215e41d685df0812229435d4a6f868e0a2c1854a6d860600841fd809507bd29ae256848c8fcf12bc3f34a69804a00a4167800500d1299e29885d68cc3037c330455188a615442284a6587da22c24a7c099048112d625a894e8c5b18b43034a638a421742530c0610011297e36f867510e1297601588410011296e0728036848f13641a98556824b04ec01540ad87de102436383a706ea15dc2cb86ed0dd61bc433a867f0db61a54438886b071e22c42d98125053e02b415a84ed048d17c62f88a5982ba0042498c557067e24c252bc375075222b202bc057001129562c48583089d294e04d8279001129462cb88b10af6222a527c0e701d2084a526c19903bd292e2538a3c949316340b34a478aca158c2ed84a1138d29161df89ce94870eec1ce4a2d853a28b2520c13f091928fe2cc888b11651e761df879c947b03a4246848b069a1a6a51dc255047510560d3823a872f10542e180d1072d1b3618483030132027c01086cd001128e620c802a82df1fb432c85c30b7e0f3c0de833902dd28de09d8108946b14c401545ab853a0ea41ba845b0d7616ac33e4a3386120b3a2ddc29d075215e41ba845b056212642d5867d0d4e1aec2dd847a8b57187c339846d0b560e0a518c8ef0cbd28be14e82b1145b126432a4a2b86ea0ea42884a2989620f0c1754a2786420c323cec79d02d9288e3a7874d0ea61d2422d83ef09c628861ba8a1b8f3216ba390c7430e1a1cfc0cd87209433045438647a58da61c2a302c0e504e90c3e1f183db016e02820b6c39d073e11fc2c1830f142228543028347139e0a2c179816d0bae039434d87e5005607240e187a500b2003c00481090242007c0d48a1b06191e961ce828b068e0e7c23f85870b061e94008825b000605841ef811f0642133600d83fe82db0e741cf847f061e181414583470bb20e342e58a19004a019402e80df0a6e1334121888502d9287e2718742943b167439a416d918205b437c8735043a01044f64a19805614b40e5830d003a007c190825507be08ec330c035014111fe2ea89f50ba10c3e4fd839d0556028c2ec89f30dbe0c3c330847e861f27ec2ec89f30dbe1aa41cf839d05560d1c145830f06160c8c50d84fb0a5a2864015805d1441286e2eb84d101ca072401549f39436221627187528cc31364442447f8c0a27ec2c385830bb20aac0518a1b0dbe1a7433086a9143a13cc50f8a2300560d3c4f984d711c6195c23f877b0f0a1d743f9c4a1053a0ecc3f9447f910611fc512c499092e1d8223fc45b08da11fc0918161053a1c42511c6a9073e039402e85d709f62864510c67513f61be43a583771099287e29685d70392135a50ec5d90c0a27ec50d86df0556221250dc5af0b361d2a442c6a901461d4c3a7845b092e11ec44284fb099e1d4250cc77b0efe116c24b847a93f70fbc1f687708f4b00ac00480670fca2612302c39f07c60f6c06f8035016e240c05086050f4a0b0415e8a1900551e962ec87a50f0a1f4e3bf89bd0ec1181648289fb0c0a1f4a3d2c74f0e8e138c4de874c86f30de408787a4943300241368a1782f608ea50aca1307c60f6c05b832707fd284e19f831d06e5284612983e307b602dc19583fe941f1fa44424a0d82660842505c17f09e9282605f8254940f08841218107028528160b584d693ff09c44ff4a038866280629585d093ff14b42e949fd83a214da4f9c43313c30b041ce483985de0bc419282a68843179421088f28147028c3ea856713c227cc219874f13fa10842e8852b0a420d3c1a58905073a0e941df8839120a0fbc288874690730e9441c851107ca0fb41ed877093fb10cc2ec85e50bc6172c2c2839d068e0b044fd874d137a1d1a4fdc4d9099e24124f9c0a313e61d3a210c3bb08420e7c2e8839d13eb03943eb49f38fca27e24f4c5e50ba1278605188478faa1d22051c5650ac627cc051884713d210941a6835106861d9c2e983ef0bb2178c2c185850eda20cc48489e093d327cc05188470aca158c2ea85d70bb217942f185830b0a13ec1a7834510e61d9c3b689bf07de20cc4f0c75713ea271a423c4330baa175c2c2834f0739028e3a789f30146178c2c389e113d2175c4fc821301ce00ac09c813313f61d244a9870f0df21d4c24b884693f713644d1890493f315fc39149e18afe27824f4c0a30b0a161c2bf85c902da127c4f0c2110e45253e0078166893f073c015416d8e920e7c0328722814715fc2e985d501461c9c24f81cf10e600ac07382130442088c389816d0df921ce26f84e30ed614543b6449f814615fc39385d50ba6084410b82210446039c38986fd093600ac423852d0a462412051c5d51252174c0e785230a5a15fc05189050e62084411082230e3a1c1c0b6c49b108d028e29f85d5085623cc2e984fb0ac614b40e581cf120a028c3a680b587de21ca051c53f120a15fc36f869d01461cac108888304421c5a051c6df0db2196433a869d0a7e) (ReplayFast.packedGroup 6 0xaa385c1150e15271609f82168f6b1e2c48585fb11651e4645987508de31bc428084ff0f051bc63c2850b0f110ba637886950ea621fc3a340b385d22a0c3c88b35051202cc19583e5051e125415484b1096e12ac3da8b0b15a224144e247b5800e09b43da81e307c602dc11c82370ad20082541c83701650a8e25882a2835b07240e181ac9337099c4cd47918512135457e879104720f8c0748a828f6b09b43da4b4d82f2135259ac0e916692d2e2158b490fae17425a4c42b07392d1e26884d5060e14ea5a2c3d3099e0d4429d46e58b3a092437288948143001418480a096870fec0104b3d82120022174c2e901662cf41e98b2f01d209ec07487b4967b2cf40594a5188122942372c6e504612d0601b8008967f116c4e34b3d84a620dc00280a096770cac1544b398bba1d32599c9051665028605083e2966b009c070887907c50ba614780b30656094c172883705520b9c1748b3512320f9424a84b10956241458589c59176271259bc8cd0dbd2cd648c800501420f941f180e90b9a173c215842f083600ac3f283ff038601ac06080bd0aba01f44828ac7115616bc36f867510e21d22599c6db0b5d028605b80e101412b7e56f878c95431eec00440b38166094c1ed8aa1099d2cc607083de965f07442674b158f762c541ed4b2d80560d244e14b2b95ae1e2c3b1878d0f0e27043c04aad83d22ab2594c3a3073a0f0412d4b2396461a92593c0230e712c963b183a90edd227e3c587630f1a1dbc3c382b106ea118c27e889e90f721ec29a4b238f1613743c6449d8e921d1c3a7849d0ea52c860148274962b0a24004435f86be1e3232ac2b10ca92bde163800895931d44285874e91572b243a94569823a06b2059c0b30ad222aa105c4ad041522ae58a8acb08022b441298af704ae0a3c24a802b0852106456b856b0eaa1bac2e18acd0af222ac2558b1f8eae0ecc3b34b1d84a62c6e1f08b09813e00222b4c0b304a62bdc17284b109660aa4015801f07b60d442c181df0ab902ce059825304ae07440e6826d0386099c1ed82e505c20a3c24a85690802125458d8b1d09262c7c2e28b08963f1e2c3c6890b0ede1e1c3b186990fbe127258ecad10802105c56b849315f62bfa58dc5830ab902ce0598b1a962b094c57b8b149637094c57b827b04a62c560158af1885e0f6a455c5670af222aa329c78b0ec61e343c0845d121102ce12983e1162a194a019c0330165194e12983e107b6194c01286d70802095c1478495095612dc3aa8b19082e2b342e289190b861bb4375869d0db62bc258ccad7160a2bd2329c919004a1b5c12b8271085612ac25b8ac51176021c58b87211182206c3298574962f0dd43a44b15804a12c436b4aff91762bfc5874b13920a16c2588c0170e692c3e3b18787122226f43c046d7854a0aa400286d685cb0b9419282a8961b0c942ae42e185c20a1c1524b0b8b8a1d52584cafb11762b4424a8b09096624143aa8ae50b852c2657d8ad10eaa170c376869d15cd2bee57d87330afe1e1a583c399059d2c162bb874e960705ec0844b0184de00aa2b4c4ab096e12c42008569031a2c042e2c5db0ea515a6568840111a615a420b85c496032b4445d818d15ff170c376869d120a11b20c6c71f0f0e1e2c3c68733121604a434c87df03192bf60e881c909a115a62b48afb8aee15ec39645698ad2159c38f87870f16103c3994af9896e048257bc0e901c20f7257ac0170e8a1cfc579c0d50e8502ce05980a095e3241435289610e192bbe04080830172011a576c46308f92bae1ba876c95d30dd439c4ae7917611c6238885f022a1c6a566cacd11a21dba56ac4b1054919be45d890515a22b8c56a835f11a219bc572c6ed119b1a74236435f8f021d8c3c5878712160d7c4664ae3920a1e343c287890eda2b64468850b0ca917163c687850f121c743bf87310a1604a42ee85c495c303543bd84090ed12b7e38f878703361cca56ec78d0eda10243bf4adb85621daa56cc78505621d82468c57711a12b5e3a98ad58bb617843c04ad38cde2b3e567876e95a3165c2cc878a959f27c43c04acd8afa2342349c4ff0d252b2e12983da959317843a64ac7958e0e9c1d58700958f1d9c1da86fc91571d9c3b6876b07de22aa562cac50b0215fc3b44ac58e4e15f4396456b920a187c36d8ac30ad611b2561c5af15830fbc3a64abf865e133a55ec0210606247255dc1cd04f92ae606f803500d52ade26d845d05352ad61f68772941f0ac41ba82db0cca1b121c5c463141d0de63ee896f07160de41c14ab390e20e0c1bb8764878b0db41e241f783ee1852558c5250bad018603083a2927f0e741cf82cd00ba00aa045c08b127d2a5e1628a9685db094c17648758ace21d2557c0e3048622940ce8184955b092435286e504652aae1f3884c867b010419e873495530b2c0044aa795460022552c26704d200aa551c2cb09252a861a880e90f8d2a7e03183a2953b147428f802a9537157c2ab81a503bd2a660b381650342078254bc4af09210d061a082ce952b04fc1388210946b14bc51a4a6d883a29b2549c3750af2186a548c8c90ba614840154a8f826e08523d6c3df07b602643d64a8d84460884008473b8b4e169439d4a8b92f21fbc3694a8984e2299a4a2c48d128a123a116c6ed0dd61ac430b822d098905f60be802a950f14c42e945538aa6)))) (q (q (ReplayFast.packedGroup 6 0x11c1e9840106560f94147849514720aa45af84ab0f6a2b445658b330dd50a8e023832b051312c4154422b8396071c249417d8a1628fa023c17d0512011c1ed41bf8446224a023c1bf02fa0a24151800501660a3c24a80470456212421582e5096e12ac5608a1885cb0ec4486801d055108ae02381bf080205f414482a3051e125411582e515ae19ec25b84ab0d27277c5698b7b0aee0b9e124873e85cb08ac144800505ca19ec17383e1121a02c42c184588cf7009436b83e0854b22ec466422b92321004147849514722b5c2b584b9096e12b432988bb0de22b345658ae315a61fc41528aff0dd608ac35887ce8973125456b84b909562b3457a44b9851e12e22b5c429085a00aa25cc90515ae12e45bc8017164e2d9c5b487370d261cf225cc56508da1ee43708b230af21a9439c43ad86a214e2150c41d0055011e0df83ad11560eb40be828907c202644c481bf054602cc1478495008e10bc215802b054212dc25689490ad6197c25c874d0b3219ea25cc8bb120a2cdc56142a1851e125415084b9093b160c5434143893a1d42023c3ad02fa0a241f08099131206fc15180b30286011c25b84ad15a22d4c3294047805210ec35f8287000a0a3c24a804705430a84255802116fe05cc1afc2450475011e1548015003e16242c583a1008e0954042823b00ce06360e3821082870a244c4828f092a00ac2148143096e12b41af414388020a244c4802b06a210a41f080990d7e001c002818d0b12162c1098211008e224c0a18085095600520c6c287000e0a3c24a820b11a60634568828f092a2b2c376869d120a22ec23643ad837e02cc4248b0b02fa0a2415180b310922b4420b81bf08020a3c24a8ad5096e12b448288bb159a0eb45728b8695ab0a244c4841900562124568841707c20264200828f092a0b942c48aa10eaa2b2c5a488d312852b2e5668b8695432414376869d14fb241c4b0871a94771d7c38d876b0e0a0dd43ca87f6837f05f414481bf09620014154801d121a0f8248fcb390ea906fe25882a9003e05f4144898914fa0f8404c82a3123e02cc55084290056160c0df8a3a9543001c21d8029030a28ea53ec42f119200aa48fc17d0512107420c802b16be02cc20b8849094e2b34258828f092a1d543a887490e9e1d1c26f850b0ca91e8e3a4874f0b561d1a3cac3a907561bea2a9c5bb0e8d11462a9845088e3136c22e84ff137d0c7e1ba86ba85c3137c4de41bf837e05cc0e58b0d00410a8e4c487a316be00aa0bec0b302fa176417083db0baa0c7c1518b0a85c30b840be80b3163a1e544c48471109210bc01588c91155227e3bf876d16e61cc436e870688e305f456a8b0a875b2c9444f417d82fa2b2a152c7830f161d7c3b5877d0f121bc41d6833482fb0b84238817d0f2a26240598aa114fa10bc01588c9167e160c48f81a715f20a92464c5e3119129f6238817d048a2cfc200828f092a29f4569cad117161bc454285bf0aee2df43c14a858dd61b6c5894a7d82fa0b84238879507c2026448082a288e305f417080b308e22c545428a7c88e31e544e1898908e210bc0048a17942e00aa238c79513121004147849515a22b5455088e1047605ec015834d06a210a420c8493159a24141af88bb096e2e242d78b7308e21a6435087ed0bfe2b4a550c795163505f61708aa1163a1eec1ed83df0f5a02740d3830702fa002258ec0b305c22e3458e4aa185c202cc4488aa101660b844488b1b07b208f25c6c7af07b22e0a5c5cb7d0f152e2636f86d90d3a1fb44858b878de216fa53ec3db07be0c7c53e4b85813a090a581c34d06a2124a092c1251605247e2ea85d3085e247c29b4b838302090a5c0c4df0ea12dfe45d8905115611b43dc86e1158216da5bec85f0bf61a2a5bbc02b02722c0e581802a95c310c40154adb899e2d7c29d489395b601a2337c02911250d7e1af8ae315c219ba5a4cb4916c304fc10842e185c20a3c24a82a5096212dc2558b7715ae277c43b8b7b0aca15dc3c28b61138d2dee56b8af496ef0a9425584b709620b9c153801d04a60b9441b82e101662c2c5bb8b49042619841f049df95ae1e1c3c6878108b621dc4ef4b79802e1d125bbcafb0eaa008c39a4b75960a1d52447cb5f0f46223a5a4c59104460c5a170c2e1167f12ac15242e181660a3c24a82a505c20b9c25884b7169221245ba8a19967e286439e873f0e72116c58f4b3f8e9a22ac59f4b1f86ea2c7a59fc59d16de1b7c33a88cb0ed22cfc3b64b1f874e22da3f8c9490e6e1cf439f87430fe21ce24a4c949163d2dd64248ac096e70fbc3bf48498bca21225b8c87716df16cc5b6c2490e692dae02d802a935b168c4a0490f921e26b43a04b6980461d0a5b3c0230e812c8e5918744967b0fbc39e4adb81ce037c1ee49ad90de1d0a3d1c3070f4505f60be89ac95b305f408449ad89a2127c59e467b8f061d7c4a68adb05b50ec61ef83e1085e21e211ac7690cf61c0a0dac7610e0e1cc456c83b082e308d411981b502e11fc61ae82b1135a1fc416d4b658e4a1aec3964b6387de1d9a5b0c3ef0ef52d7e26781cb09a92d7608c810896b7009429d4a1f8b6e16cc2ce8a1e96b322543a14b57813600225aac4e30d492d4e3a780d50ea52d461ba829a9473107451c4b4f82fa13420bbc095013605dc0104b358da61c3a0bbc17700112a0e10880090272) (ReplayFast.packedGroup 6 0x1f4c0fb858f0baa27fc501893c93fb22ac3a9873509c61a942ce86df0e9215f422d837503d2185a4b1c4e308b61a942ce86df0db21a744508b3685371d0c2ce829a90af258c06a8857145a1d8a4b1c78d0ec21bc4516463f8c7e220a490c3df07b6273c594487b90f6242e2bb875490f72c2c2a98b690f191abe48286ae90e7009c5ad486381fa17ea42fc32f09f1215e37884fd0f151f4e0fb858f10c51f1e46a87348f6f07dc2c785d510c6174458e8a030f8d1abe5958ad701aa1f4a335c29d0ec519963a384e3053a19543a4465195e61d122fdc7530aa703543aa42ad89c626f214dc8ab0ec22dcc3bf829d0762204446540fd8e9e03f440f875509620ab4477829b0a6b154c3a4429b896203f415688ef103e21dc39a84b10e8e1d24124849507520dd4158829d08b615dc0f4893915260a6c30b86a709b20f4c2de865086c707bc3db43358d061b12157c10300110ab659c857701fa207c2598b1083ef21cc1cf40fd86c60cd4258849501fa1dec3c387830eba177426f829d14ea17ec48340fd86c60cd4258891f161e22ec48c84b30a7e125429a87470aee1d4414e84df0a16217c51686990d421ee415582af055a1f7c35786650dc20e7442b87c9098a27641d283c101fa1c5c39e81f70e0114d656685350ebe1d8c3ad89df0a9a21ec2ee8a3e8a6b2b3414e85350cd61dac3be8ac108121b1a335c4df0a160a9432a86df16c627bc3b34535959e1a7c48543638e9e0cd425984b1092a0d8c52182ab0eaa22ec29a83110e8d14d62bb86990fbe2b2423d43638e8e1d443a4829d10be1a643ef82b10a6a1d52188c29d15cd07de4b181f7062219ac1b148ef877618ac439c39d139e23da349c76f0a161daa2a6c75f0a161d8a2a5c7c90ea10cd62a685e30ba2152c25984b1092a2c9c4a484fb066a2d8c349433590e62b144a488bb12320cd42b988ef0e821cdc59e84df0a2115362f185d10a961754593854d0a4613ec2f188bb123212cc2588495158a2bb413a83e501b6115c1d2869310e60cd439a88ef83de1c94490829d0ca921ce56288bb12321cfc4fe87828d272b1427d87570d2621cc14e88ef0d4d0cd656283750c1a1aac19a874690c7174443185d493fb1da43ae872d09be0a740f78b5087170ac41c5486390c627f247bc3db11ee0f8a586c043161928861f78a2096f3220437c4b6786960c32590c02716411f8e3f18090969f1cac42686f494e30d3c1a58a188a6f009c012853694db18cc53683da90c70d3c5384035806a218c1f1832107bd130e23184c28d9f0c1c3674b498baa074449e4b47860e1b525a1c0db01ca020a55fc303157d2ab62ce8aac967f0cbc1ed4b3b84de07540044aed8a9a148c22a80db04e92b4e19083e29523243401548d98b3a2b4a1eac3d5088102be30f86db0d6202ba345c8f505c9199e2d38aec898f07bc343419584d62a42057c5991166217c34584df13920c6c12280af032a08ec303816b0cce131446c84c6966f1d5c1ba8aec8a9710ac4eb890d0a96148c58e802a964f24345934b3384e2174a593c5d10a96148c49e4b1d885603940708b1d07c52c8e5608790963b0b8c2664b1b84da248c0044b15921a1f924ebc42b0ba1151602c8008835f1aac44e850513ae06bc2a24b0d807a044a57fc179139524e62d1893895f303543bf49e790a6279c004495b933e1b524a8c0d50ed907de4ad81f70bd5167e0f3859f08b6045410d895110a21a9a4a7c94f01322bd60e4823c95db07a430a4ae58ce2184a4aec1730475214630f863912ba1a1a1bcc1e9021e0de4428868691bb167c46e487b8eae10243ad46e78ebe142c2df86e710f50de614e861f0ce60de2571c2e5005614645a74a5b83aa296c015436181320f8a18cc09f03aa1ffc121842d02fe00aa064c447088a0324307866b06c20a7c18c846c824f049c28789d692970a7c275846c8dcf167c2df86eb0d621b6c376869d147e272442f868b0f920c6c0ca80af066e0bee4a582fa8163035c05880f6845b1bac11686e695b7018c15e800895ab0dac01049b3883a0f7a4d1c9a315aa04e45a342e387460b8c1cf46518ca21bb411885c102d626ca56ac10713452b4e12481e9046125062cb894093870c344e14acb87b22866146800893bf0fbc3ad490d885e298a474c309051a133c1a78ada919b1ebc0c08109060e13440e7853a91270f7c1ed8099060200820eac09f0f7611040ea823c83d711040f542bb85760022373c6db0dcd07ae0f5823c8f9f2bf4474463387f22d0a28bcafd060913364e783a2860b146450542e5860e145c26741d98c1e18cc0ec42c7860a00aa151c01f099905d60d3825481670f8c04f817502e600241638288808f011c19582e501650a26015809d07c502ce15180b3051221245084289808e0cac14487b596a61d5236bc9150ea91a4e38987690ed61c9c0948aec8cf71a9c0a143d388b60cd2172c4ab05510a8e023832b05120a8c05982e5109222aa172c04706560a2458582a3808e0f541e98401065602cc147849505460b9420b842b085219ec25b84ab15b61a4c1ff80c3047919ee59d804689731a04355814285cb0b9405988490546011c1ea832b07ca0a3c24a83ff01860aa425b84ab047a2862172c2a3008e0cac05982e50cde0a9c15483ff000e12dc255801b168a06140d984b8876322142d742e58546)) (q (ReplayFast.packedGroup 6 0x6ac305412b8c12181c3c9812b0bd514160f483ef0b3a1e6444a412b8a0a04ac23e4501881223721bcc50108b626fc27284e7092e15dc2d185c10dda1bac34e83790fb91c2622d874e8bf71dec3c287830bf61d7233cc39f148a0e8a11ac2350e5918fe3aa863f0e6919461df839f15b60e7231fcb05002d188e3a687510e8e17ee26d89be8be32bec38f877a8a7b158447e836e8a1f17442ea890d0a4613321e2c79f0e550e1e1e382250b290e0659085d681d702f407543638bce0db41b18594819f0ea41ba857d08b6143a048c5e7078616541e2853c80c7018c1c080cf14860eec1cf8091070d03f61dd839f01fa290a1c3c73f0ca203f62f2847e81230e0403188ef0e9e018c06786230702018c1dd839f019e03f42ca8421043219e45858afb10f6239c12d83df07ca02421c0c7350e9e0e040678063144a188c06785fb147e17421c0c74f00c6033c311838100c60f0c06780fd0b2a089431f875287031d3c03183c3019e116c1c385f10bb21794566838115d603544ba4679844221ea1c0c59d03d20e022f8c0cf01fa16541108a92870f1d2422d85f1070d188e2f285fa8be30864562845b06ea167412488c10c2a18dc32a8200870f2b1403183c3019e03f42ca85d906ea167446083818c2e1b7c1a9c8850d490bae155835305d507de3b487950ed21c6438187090eb9033e0fb80630bce03f406783bb073e23bc1b68363878a115c22780bd01b203da067c06303ee03f4067822104460d8c39c8ae90e1a1bdc1d5863d0e6e0f0c1c0853c86c707dc067822300c6086407e8363070214f41c3436383ee033c03183c3044608641c340cf8e6a1d3c03181f70f421d2422d859d158a179c07e837506c6230434386a7078a1d1c1d480ce878b179c1b683c5089e01e432582f1050e20da1b1c45b0b3a2b1410c85e701fa19e429e879506c6188a29ec5e706da115c22780bd0c6603dc01380250be215842af84f10a7919e62ce85e710921f1429182750492230406d845308ae0f941b686790f2a188a3d0cac500c607dc07e87490bce0e941e1859d078e188c22d82190f6e0d8e1b189150f411ede10c85e71092095c3d0c8c106ea116c34386450d4e1ecc067872483ef07dc39a470986ea18f610f87f68c471bd40f7863c83ef018c31181f686c725d43b1876f0e121ccc15883628c4703f42f3859507760f0c1d28381159a1d3c0f4859d08b61d2431187468c7b116c37d86fd0c470dd4287c7e9019d0e1e0f482490e921be43a3829d070d0e062f38b15109107de03180fd0bce16541dd8ac50e9e179c2ca83c707760f0c1d288c103ee0ab63918261843a1be20fbc24908b6167437c8041040218f431b86ab166e033c3a440919182116c124859d112a024436f84e3092e185c1308381138d018e3a7862300c6143c3ce81f7078222ac3a683ef0f421b7c5ac82ad0e8d1e861f787e08c47188c317ca2d0e9d188e3a6874f143a143c45586230ae2288a311c50f11560fbc5b786df0cea1a74311857303d21d0c39c83a7032207f41c2462391560fbc11944cd877e00ac07080e5099a0f8a287c0630f8a148c27d881f117624642f1890d0baa028c01580e101ca09cc1f183df11820bd41f2832116ce0a2c3f5850f0e6a1d4412488548a1f1b7c37086170d6a0dd43e4876a80c7018c3da42478ef62be43c04231921215bc456409191821cc43838b5904920874020881280c71d3c3a6890b00c60fbc11840638e9a1d3c4858247123e024407e83ef0a1e0e7c1ce83df07b619841458347003a0294031830c8a1f0fbc3f84247848e1d3a1bdc9390dd5091e566891f07de1e82067c37508b618343dc829d09320f4c507846d09f6091a048c3e50f6e176404885630ace2b3457d897b16de1b7c33a874f0aee1e04426870881231d3c3a687b70bb20f9407e884b0b0a161c0fb839d073e278415e88f706420c341ff80a500c71cd400b875508b621dc031891508b607a425d83cb16de1b9436f86d902d6185c3f6864d06f6097446a881b012213ec287862309a218bc26c80cf10b1018e1cf806300ca0024541827b0d362b8c0ed816109b2042c42cc1e916de092450d86df0d3a18ec23983810409212e3db85d907ca1e863d087348f6f2dd43db874f01fa16541f2874d04630f2c39a8219123e005c110845b04611ede3a783e50f6e1fc61df83c1123e21dc5b787e38dbe1f8633a87d38e8e1be402089688f6f0f9439a891f0f4307a422d887704672dbc36f8b170c2d08c63aa891f10ee24544608b7104921b7c36c863b0c2e1fb4326837b109609742e0823104661f8428780cf12ca1f8a390c45b053a0b8a38fc7810e2e1df4395849b0b3d199629587e48cab010437c42e393020e0a14dc7630e3e25d43d040fd8e9e03f443187d305361edc25b82e3077e0e7423f85d90e421d4c27186a50dbe1a74441870e853703f456787d3158a218c07e84950536138c33287390e6e0a743f889e90ca91996332896309f6216214dc76d130a0a6c4f4c4fb13d11f4e43180fd092a1f4c4fe85e50ba228fc567c4b715271d4c39a863f89c6116c2ce87490afa0dd438781e90c7d28fe27d8a3f130928be2be8a2e947f13ec3328a2d8afa1d224c2c45b0e861db457587610b3a15f41e981e90fd11f4e3e982e3077e018c032839d05820af423f802b0012164413889848fa7) (q (ReplayFast.packedGroup 6 0xefc447832900120abc56f82e9080210a421688af0056136447642e9911e0e7c4f088d500ba00ac17480d107b6132c1ef42e9919a1f3c168c1a702410abe05683bf111a0344488839f13c20f6c1ef806505d101860ac824715ae02b444887b700c200242c682d1085210b401588ed09b203441578aa515050b46056853b119a0b4409082a3124114ee06883df07b6027418382e9899600aa168c18113461ebc2688211060e074429d4061815a1edc0ac824707de08a456b8319013e1ffc1688aa515f62b7c030840105d22502030c0ad013e1ffc4908061104922460ac824715ae02b419488dd1122136406882af11de2446214842d16ee242e0d4812091df0e744e783da855f08a456f82af12410ca63db80ac855f100445741598bd202b415783bf11ce237c11087b7111e00240c088d5085210b4015812d16ba042447684f906520cb40ac48ed95fa2e3246ac39f13c2218c033488f8632027c3ff888f013e1ffc3dd8863104b240c06887cf00550abe1238ad7015a209400987b711da23bc2c68589121623540c08003119a1ebc26882af060e14ec486c1c502cd242e4f3812f04ce2a62477c003015a224406888ef124210a421682d1122d23be0c0822113ce04bc5528b5d08521eb2476c00911ba0c6404f87ff0b1a1624552814511c629ec4e547b786121edc06889cd07c215ac04c817f09ae0744474c23b035706ac12a48dd80120c6404f87ff05a20e74447c42d005605fc57e89cb10bf06ac3e14825848e2b5c05683c1044a223c42f88251122235626c80d1124210044578787137a1d8a457cafb13b21b643f68940912306043d784d1060e273c29d81d1171a0e72412c05f1049223e18487b701a227341f089890ad6239405d807f07361b4419682a8911b02b43db888d030223343d784d102420c1c29d81a70f9d223600486510ad6099c18c486b8d36085242fc00900b2027c1d087ff05a1204e40985b2904f2604426481d86ea20723edc24511191f0e27c885f0f851ede184888f11d22d7c5a28a108f3311040c246b781961c8a345cab901010b9604c82428197079c30b40ad85ca08cc11480cb0159110e221809f133916de04e8b830d6d032e17282330e9e22ac3a984e30d161b7c561874d0b320fbc2db82450ea2032c3df88910d6e00ac0bf89cb08851ade01284310a022cea345c4e308b61a7433a8191115e1d243a683a707de2c34435450186120a22221c52d02fe1edc18484d6819710bc06583070a562bc41f182a310be08e426940ad959a091c3aa88ab0e9e035405689508203079c3cc40d18546217a064c26d0a5a282a056c3a707de165c06480ad1012040406884430d2111e64528441141200da209c213140e085a064c3750b2e0fbc1d38413015a202435b81bd0192098a12fc5c30b7e095c27d89228193202420486c706ea0e9c209845b03ce09fc30b861508f2097c348869901910b963a487db11aa209c3aa83490802247c566853f0466140434582e5013213641f08903047a095c1f9c59707e62b0a46ac7490fb6209c11983610eaa14fc2804361860e0d8434548d195a21e044ba873312220fbc0f38a1a904f1f6c11988d1087619bc45280e301ce03a4481824308820f8412a801d017e00dc41348d18fb614fc11988630eaa00ac44187490a031d3c48f874d0ea202b428048838a2e13c447a87ad1206253a43dc87b137902ee07c80bb129d21ee26c851690c7009404e83df07c60c8448182a307fe0904060881b104f209c18680070309209e184818100111f6e11986c99192178c4868ae10bc6232458085d4828b05a40b281c10289110e33f84428a8f09c430d42338e121d3c119873486f70f0c2a3423380c608cc20d8419083a10043a48acd06f62c2c41383c70bb207a412485ab00561d1c25887db11ce165426c870f04321b22413cb0b0bb20dd40f482490b3a16ac30a86370e8e1be41e18041040208644cb437b86ea07a4566859d0d8a185434186d9063e1a9401584d90e8e0dec3edc5e709620db441342338e121d3c51682328c37178c29185d286f70dec3aa437f8792003c25b89270876039c06e861886f70dec4d6423380c61cd41bf88ab04650dfe39a837f0b3a07a420085e30e920dd430a86870ce219f418f861b0df21d1c25883c911ce165410c859d06ea185431b8b348c372b04309437f923e0dfc3a442338b3a07a41bf8b6304650dfe1ba85050e990ace1bf82b30c350fc602183f10709139e27381170fb512a61bb84a8845b137411645ab893216aa209c57d08251b3607486cc87a712641e941278aee049a425c52513ae26e440385d1086a212a42cc5250bca174420d84250ba603a4425c69b092600ac0e484d715fa0c8c537411189360442174c5dd05d105be2d0816e845b169c11640ad8bba02b23fdc57b0ff5167e2bf859e9037027c52d46e583d21b92329cad10ca50e5e2bc83968017087c00547f78bba23b2209c2b5082506be24b81ae8d9b009455744cb89961b320b6c42102d914062bc850087a715f41e941278936049a3f8c0e9166118f61db863c8f3b10843ce47eb83d227b23f4c5e113811f862bb88dc863f0ea418f47b78a5a2c6a3d0cb2d0f75028605089cc8f2b0ddc555478386da28a23bdc57b128d1cfe09f897081fb105c07e471f869a2c1a386c5b910ed182e2dc88d08bd7) (ReplayFast.packedGroup 6 0xd842f384b310d6004c09783d707f618cc0ee813909f615640d481ab033e058c120809d15750f5e43584b30bce0f7c04e80b104fa2aec22981db149104be43584b30bce07ac04e8099016204bc01583690c7e115c319858d03ba05a40d488fc825f076c32885590d8219e427b40ad80c21ed40488361117604bc41780ad0a6a0f941eb87bc8a6b0da401485e707b629541a58a9a87af2b2409c42d38a9a1d7209ccb810ef502462588090815b0184056802b04ce07540f587b50bce0b4c3498535016224ac2c6845708a6085c1b583d702720aa450c4693825e0d8403080ad0056099c111821102461d1c23ec82f11762b3418886990fbe1d3c406847d05621a4a097c061015a1ed42f384b30b3e21ac048802b06d220b404f80b11256115443683f90c6604bc15481dd14e2157a416c3df07c618cc0ee882c8a6b07ac495821286c31ed403083610a0205e42788b4d0f52145c12982d50f0614d2435c5e709660e1a29ac36100562b3404e84b514da0f7c12b817909e20f9412084d10eaa091427d85348b3f08842cf44cd8f5a07ac0ea809914fe13340d58175119a00223d6c01f07f21eb242bc00f044a2bba269ca8111ea134a42ac50f0ea921464828afb16a6215c3c3415d89620574015855f0ac2072c41ec66d11d1070e4cf81c304f92096258815d005614642af44c588c613123ffc7490e461be41ba89a88a17107425a42e585ca05d20fbc50b03ed1fa61e380b08a771d54417853a8fc3165c2e1882111d51f6e3a3825b0f5e1bb23e1c92b04851ef6592829a8f6f21543a847af8d3a0c423c8c81b001118fe31f83c7089d1dee3a78749145e1d1a29ac70d0a6a1d3a386c59713b5077e0ef8199034608ea067c7230e92079c2cb874f019e1d1a383c1a9023d1bc63198892841b0dd43438645041a014437c469786ea185431b8b788cf306ac4ae4651804a00a40e5849f048608ec0b1809902e9070e0e1855e8c7f115405883de8bf71eec0bd8173112600222f8c3750e4d16de4a887688b5b079c4f5450f8e06035438345018c661eb2266c309139a18cc2f58b4c896b05b404e81d5170600220b6c025004e1402056c09d04d2110431989b280c302b4030842b00c605b427c85e30a1e2d2c2ea416d885605b42d6858513ae1754136826b0fae12d426645ad804e1ef413785b70a6d13e60138862896b0d2c1da43f3803a006c27c42e1839e135a030c06100c610041f982e08907244c3aa43f3923e01841f9863e882b017c111886b12a50fce48f80ad00c2018c216842908020884015813304220fcc3aa86af16450fce12b802b123e1d5457e84d90e9e15dc1f9437983b604cc0b343738db62c8a170c91f0eaa1c343a689130dd61b6c1f78b70825b07a439a406180c202b4096891f082a2bec17084010eaa0dcc33c85f086e710b42148401096a1d3c2cb874d07de0dcc391870f0012079c08a821b08b6126c12f88510dd50b8620a891f015a0b841df812d00c20de41ce85f105561d542fd86df0d521d3c391870f0ea204a42414415923e018417080ad077e04b43788ad1082a10043aa86af0d2e2b0c2d68790882b0efc32889e110c62a945bb88e3082a0482378c1e50ad60de233cc25b0dd61b6c2fd44cb95ea090225ac3090ad614644d043738b2e0c64015825702fe170c3ed89ca83cb099c182417d8ac2155c0e281de80e71d3439187470df21c3c0f38072825b1d54056806105c2132c1b9891f15f605f41df81e513c20e741cf822510c60af402c802b0012076c09684b482fb1d3420083ef0e9e05f43a844cb815a018417083bf123e0dcc57d8379080210a4216802b060a145c12b867886f3220c4f0837886e70efc11083730996167c4f0883c8d5f1b643f6825a8d2f2b042d943b596520f8a170c061123e0ed43a7874d0e8e0b843a845fb94ea1d421dac0ad076a10a4216874f0bf61d3233cc4d907e517ee3a3887b00550ed644183b489970dcc110886d074619e4109812f07c609a434d809f15ed0ed61b0837990c600aa1b9c2210b3e15aa192c10b02c50bbe1d983b50df505661ce839f139e0562160c2f105de0c941b9415f8a860d743a640618eaa057c0308b1882bf057c030806308022b5c05682c1077e1d4c3aa83790dda191c35484cb043217a446f44cb8e9e1a5c15583a100961c8c3bd8734855f0abc37642c1899601840af82470e8e2b5c1d9875305821d3a265c7870aa61e321bcc92d0e690b0639a8747122a0de20e9c77f0eb618443be415f82be01840e9415f8bd202b40308063085a10a456b82210c4600ac2fd8133042a017c00982110392070c0e88afd09ae057c0d483d90f85074e58c875480c302b403081d3077e1d343a787530e8e1fa43a841d380c2074c16084ca8a670f8c51383de85832b5c03085fb048e074c2f480ad11ce07942008755120a22ba0f2c39f13c200d446a41d380c22b442f4853315ae02b412385fb0c46074c2008755120a1bc41f789ef0db21fb43a785770b7d074e1ce839f0ca20b040328aa5005605ec09c823b03ca074a311c22111bd17ee45d86530d5e1bc42fd41e5834607922cfc267141914ee391874f0e1e167c3a844cb8eaa1c8c3a7870f0ea224942cf43298c461d4a174c72f09b61cc212dc25b0e9d0abe31d8b7884b71f843a8415984b60f8a030c159048e08a456b80ad00c2))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac0cf85010b06162453b80db005604940d487f4834f1d542cb85c10dd61d4c36d84e311d5067e25a819e82db05640c0803100c2140400d816d04ae0c44134809d16160f7c12083e5048a1ec40d384fb0212122452188d3064105b625a829b035204920acc06102b212ac01887ad0a020dc40b683270f762bfc01585eb0fe905b6280801b004a05b428580091036036c0248583078e115a0acc03100c21eb4280801b03aa00940b6850b0012206c0728049077a05620eac31103aa0c9e0048309005614a436a415980c200c43d68501003605644698b0b02f205b428580090fe2095c57f83e5048a1ec427d83218e1a1d520acc15906220a6c0d58a7e82b309a4285411d813e05643dd403180c204742538031064e2104190802700c604f413e4329803a2402193c061023a129c190851d0122122c1f182c916110c8608e803100c2129c193423991a61e2c22e88d0846f0a8c1ff81850186272a0cdc307047104760cd811d0052009c018806104fa04f40d68063095a08da11cc5270fa108de1ed83e3054608e44ea41ad86960d1c434419b80c200c408e8029004e09f40cd82bb013e1eec15189031335066e361830701a20f6a0accad3112d04760308329095a04740ac800700c2218c0928121003e0a8c432415980c20ca4256811d00c2218c015812512161fd208ec061065212ac1a784f3120a00c40ef84ad15ae04740cd809d013e08dc015869b001206b4249889305562aa41f289490e9a0564059419b80c200c4194834f03be0f8c1ef83210546240c186899b0516056c0cd434f80620d3c04f82390012273406887a8869f00c41f183df06420c2406883ff15fa03043c8432980620184193c4f9062302bc34d87d70919077e0e8853882b70734249403180c200c4253815b10460c420adc03103aa01842538327004e00a428e80631056122c16480090262041c47082430132129c0ef81ab02b50c9e03084a706230c44420802b063f02740f5431183aa0184253831f001202b4188828b05120f8c28f8099091a0ffc0e0832f064e156a056c3db07be027405680ae863f075414d88f500120264320431185460184253848f0916147c24f8185013a0c16481823e85a70b0c53942bb80c2002450881e585921e5a0dfc77d0ed62b04528872e83671df43fb876a8063018401881bf03aa034450881e5004e0b34361839d074606cc1e080670b12219a0f2c0610062075450881bf01a20a6c0d988631206285a0d9c2a300122aa4146832107fe06cc1158184837f1eec1ed83df037e0b34169834b165221a400441bf8f760f7c04c809d037e00ac2fd823b02ea0494554839d0b1208ca0dfc3df013202741ed87bb139a0c0c0048a7f00e705d40924031806200a4013806100e612ac161882b068a06fc0ea81e5000e1f3441b8a7283cb284415d41bf8062018403984ab01220f6a039c0310052009c03081eb0132239407c8073060a0a8c481823b030a041c03184ad0b12162c00a81e480e700c401381eb013203e447281d500c20b4c1ed8009068e02443e681bf0b1201cc00a8992860b034436142df92da1d7a169c029004e0b1c1ed41e5810a084403941bf827a21a413c8211069606fa018c06103aa218c01884ab03ca0344481829b047600ac119817b09d107960308031095607ac04c886303aa079401582330bf60afc004823b02ea28da018c86303d6026407c806105a6240c11d802b038e072c535803109190b4e43181eb013203e40ea806103ca0f6c01585fb047605d40928009051608cc0fb80318b12162c00a8b61006201ca14dc4b50fea00aa119c48f0916073c29c41f7895a04d424741e583aa018425a89cd0012067e49185290055066e29c820a82bb0b7c3c04159906205643b6871d0f121d8408a845d053a2c7a0acc15909fe117414d41598ebe0a7451887f28277123409d8107170a00aa097c48d019f13ec059c75108ba0ca2057c48f093e122a056c28b001102461a583470915018e246834f091d018603080910836018c364809100c2106c0318229109217942e8826b01fa02b41e187bf06ca0d2c22b83e3013e2ae405888570e9e1c3c391819b0ea502b6048806108361794031884901fa106c2e884fb0f7e14ac482877a812301840488233082e018a048c0610122105c1dd839f015a1ed42588362815b0244030841714860aac1dd88ef139e0fe41fd863307c602cc04e80ad02b202bc43584d30a7502be1f1809d10a2256c26640ad80c2024420b8a43139e0f8c04e83bb11de18cc05983fb07ca0aac4bd80f70f6a179c269845715a20da401580ad04ce08ec1228755105e22ec3db86df0d3a1aa4188875d05a615dc23d409180c21ed42f380910832107405780cf078612c41b68595109e070c097822700f20dec1ea8632825f12c40e1882502b9033e030809108021ed456680cf147220bc3aa87a30fb60c1428b825709b223d43f08245129d033e05780610f6a179c25980cf0ea902be030809108321ed42f380af078612c41b68595151a213a057c0610122106420e80ad08021ed41e58a39105e079413388bb025e1e1c3b787630f160c7c2d580af0cf904be4178ad10f4620bc566812f0f5e1bb42df819f0432088c0fb8a3a833f0844091847c825f1b9c3ae40ad8b3e00aa048c7b500c20d8404880ad0a7602b403087b50122) (ReplayFast.packedGroup 6 0x47641889051156227c3a8859915861b7c34e811d0c22277a0b9c03102b610bc030802b0a62002415f848a82b7040c018806102e605ec0ad802b0b0620120bfc10302f601840188173057600aa0bdc061006205cc001809f0f7600ac1f1830705fe08da0b9c26d14cd05b62cc88ad0e8d056e082802b00c200c4297848b059a01ac03181311056066c048815b100901ee2c9807a81f3026447280f900f9056e4188905002a17642c2858707b62bbc1f287510b3216bc08e86de820b00c40308009020a0c44533802a820b14bc164848a820700c403085e50836212405dc8050f7d02761948903138500de420802a806300c40308037094e01cc05d8007108200ac20e809d01d222945c189030652218205dc061006200dc25380730176144c4af810505562af404c8103083a10b40d3800906120afc267894909b21d543a687f70e91040e188818b005502ee0308031006e02ec012819e8177129c03983110176002401580bf815a205a05dc4a700e60c44002802b0346147c05681850bce20f42ac4073869a0d4424540478f1a12843b1403780e600c42008061006e011c24a84ad0956162c05d842d013a03a45278b8303d502ee030803100e600dc02384ab095a12540038401005604940bd817f05a2040c11d82cf154a105c0b9820d0ca5011e0238025013a03a45c185390275011e188802b024a05ec0bf82e5035100de0308073006205b40ea803702fe00ac04e81a700120c244c480d1099e011c24286d0806f07540b6803109e6011c3668061095612b400a8073006210ec015815b07322aa41cd809f006e162c05d84cb017e020c024415b82b60182106c57b0e450756030807300620754150817f8fea14a40bf84d707b2217c26541d58062107420b806102da12ac256849500e6100401581d5090e07ac2c58267042107ae469817396161d540b9894283ab05b403084f3008e056e03980310456056c40b8acb0485056e0ef815a834710ec55480ae82db05b4039803100c2068c0ea843b015e0c4418c8aa883ab068c0b68031013a03a40d3800906122624481823c834f039c0748478834705b4039803100c208cc0d180250cde02b418888171551068e03980310056067e04e80e9033b1e64121416d80c201cc018841d06220a840b6818b8a5205fc26b8817130d05b603080730062107418880af082e00ac056881700120afc0b68b6113a627120b6cad10062105c585840111a605b41af8b12830b07140e0848c82db1b7c36c869d0fda250c3c6878b0c221d8a056c1c703961232039c06100620d441a6848b095612b42148b03066200a40138073033604f413e816c80e70184018834d06a2122c1a484190052009c03986c30daa034419687a103ca0022039c4190052009c279804703ca00243d082a3120606144e540318062018403980ad094e179c28e83690122157c2ab81a50c66115422787e907b905ce4638aa082db0f2c08388e10486026441882451616241456888d30b621b643f686df0d3a09540c5817302da06740cf81d4833b16c437086b50dbe1a742a583f707ea0bec53e41739062069a0b6c7530e92058652b8746823b1a7433a8a7d053a1d5c30986fa815b01cc018811d015a0f6c19f8a54815b01cc030811d095a12ac24a8031015a058208ec061006201cc0bc811d000e02b40318091026204f41ed83e5106e05cc0b64179859a290a0b9c36505a504760308073006202b408e84f3008e07940048061095612b424a87bb02c30f944828b0b15a216bc36f869d14fa067414e81150e2104760188b0b00c201cc0568ad1004e018c04883db07c60f941fc809f001205d4164828d051e0584482811d0b5d058609b806b026e234c0918ad105520f0c42b87490ea21c8c22e81e704c2083208ec6df0d3a249453e40ad860e149c367863307b501ce018806100e6129c0b080ad000e2104015809d0a6502b6018806100e6058408e80090de205e40b9828910f20a2c3c180ac82e7129c0128173062208ea056c17900c201cc253803102c2047405683e502ea122c057848f0a3e0274568823d04d20504469886b0e921d4439183750fa611740f3898082f3018403984a70062058408e80ad07ca00243788ad10bce09140d185eb0ab2158428f836d00560a2404e828b03d6123c134814110d61f8c3db41618a261404082c17909e21342081c103020a058424941a7834e25ac0eac66b14f906a60818105091a05860ef823a82b325ac3aa407382c2001c018815915a201844828533013a04940858073092a12b42558121003e0dc452a8b0b07ca16bc36f869d033b272416f4073800e14cc04e802b02f60c4411d800706520c341ed83e307f60274039416180620564030811d02c205d65548a4282c305840ce8061095612b400a80310b0616242c58a77035205d4472868b016105d60f584cb02e906a60d481d503d5067603084ab00620ca41b88159095a160c2c4858b14aa29dc1f28633033a05b40d4824303ab2d843e041a984ce05d606d802a82c305640308233023a2aa400480ad05160afc1f28289004a0c440d480310c6605cc1fd83e504760184246817502c205b410b8211044629a20b0c1c50ca205841128012835304fc09a816c833f16f44a1416d9616234c56887530e920dd43918a5703ce1d7c199871082b300c4030815902da)) (q (ReplayFast.packedGroup 6 0x1324245431d8a260074277855b063a2472218c3ed156510be277836b0aad10ae02083b7022a086c0f388810fde1ae2214c3c10b29106e04b87648817117422d870510b21c0a1fdc6fd0e2618f43ab420b886610d4162820b005502ae0de80aa87f3168c2d483f58eaa025c3a541bd8b7e06f42e143df8056109450043dd8dbe269a1ecc731092e1cb21ebc1150d2d0f5622d861687972c842e983510ba90ef6014827c87470a7437d4399801e278a1c0c92705810dc6308872e86c71784271850286c3136c3af435f9032143419d848086ab169425f41a5834a07820ccc19902c50d3e1f682e2868f0f0c25885f68187030c1fe405980ba016452e40af8736039c0574345877e0d0616284ab073a01cc05780e707410cfe2d084a90b7d0cce37685c681ef113c22b80bd01ed0cc636c87ed12250c9e03d874a86430a1c41d431f88ba1d4218dc79b05a60e0a18cc411131d0c564ba809703d50c3618687348607095c11d8308859f0b3c1a0802906050c363a48375034d0c2636b8734860f21743b24305853a17b2181c51d15350bfe0c2883485f7108c1dd839e85db1fac39a42e58882282411e42e189ca2742169c2ef0eb60edc38042b392aa08541098423083e1a6a07cc4ad01f10a8e048830c851325dc1704269886e025c21d41eb86ee0dd43b241a98b6e1dba09dc34506a2115a07ec059154d0346489882116e1025e04b841b00c2179409d85d11692025c03d841b00c2216407e8b171092179406886cb0e6a174427d89190ea21d24391858103de117430b86b30f920bd41f141a78e461be40f782ec83371b7c34e8236827f13c43748558820709ac2ea40d18a62174204bc0970bb2018409d80cf005610c40d188aa819f176454385311156292c3e240b385661db2050c5810e45025e09f8061012e14942e88ab1034601ec14480b30d96181405083df073e033c2c7848c814301ec144813f00c2025c5588525034602cc36580a1095612341ef80cf854603444bb84d081670b9418386c3167e040a050c13f00c2025c29285d100f62ac405080b3059e160c24540b380f6069c030409780c204fc04b80b30336146c4c580ce8167025c03d8061027e02cc2ea85d104e6146c48281e4816706a42e580b30bc6241404b807b00c204fc5088a1503d60792128c8e500fd07ae01381eb042e294c29941eb89560afc07c8a7283cb24643a687510e6a117416941e383de117450d41ad85160b3a059c1a909f6178c05941a9812e04fc0cdc5d704e6009c03081a903d5025e03d8061051206b404b819b005506b60308289027e0626402802a812f0bec03082890b96025c0b6c4ab1055025e03d828905f609d42e585e300c204fc50881e502da0f941ed8097035a1f920b6c5e312921d4c3a4837502da1d4204bc4f300f60f7c1ed802b00120bfc04b802103c609440c441e380f6018425682688313078c0c442fb80c20a2409f88290bad0bb63a487510b021ecc22e86428337009c0cd42c98e9a0b243a94107820e0502172c93d15610b7e39781ef0e8109a62eb827304d22bc211bc2370ea1018e09880628513018409f807b05110b4e39181ef0e920b462c08a20851300942988a670ba209c42c1828885931fcc3a342378c221d1a029c40b00a5058650982ec827f10c4217802b085608dc09f893302c104fe03082c9137214b409f8583091905862158749080210bc218823708860184164861b0e6a16741ba874d0ea61c8c1f7858103de0584155898f08d219f20b0c0af09560582082c4ad02090b26030852d086210bc21581cd03920c444fb84d7095628ca11bc2370a460184525861a858f0fbc5b742bb8cce1cd211bc2370ea50ace2c08730846f1d4403d8061085614c415d84ab046e2904159874885771d1c48287350c221ee437086a485670dd446087350e1e1c8c2d3858106650aa609a8a6a846f12b411b420b895e082a150c77d12f21c5a14dc3e3068e0a2c299417786360c542224095939a0f6c1ef8303012a23d40bb428d88ca0aca0cdc42b00520b340d38a9f0335026e04d85328513175c0d3831084d3175c1348271026e00ac1a3849084d308dc13a42678d62152a11bc53106a908ae556873483cb0794015421791ee0c34299801d0cc1082e09a849083d7175c070853307c60756145848a835300942eb80e10a660f8c003828b0415069e29783808347146c3e2419f84e22a1a0c4c1890ad1066e18782c7035a00220c5c6a50e6905fe34e819082f7128c4e341738056127c486415b8ea204f627e874e827710bc402411d80e602441f141058a520d52081c527168d03e609b822113ea235a05fc4ff0ed6295c3af409f81220a2c057409d895a04dc1108a6b091e1f5c46b407b806201ec218826f063d01ee018807b0bc62324548407b80620184081807b04d603e405f8005013e05ec11e842f0056110c04e40f984d604f451a814f091a16442e940bf806201ec1358061017e05fc217802b152a164454340bf80f600c40308105085e00ac2988a4080f700c4030815b085e01ec015826d093901ee018815b085e018407c807b005609b405f40f980561efc298813a813309b4543407b820600c40ad842b02e601ac217840100c200ac298826d0886002424585d3051612340568135002a026403d811c81330c141f0407b8132239407c86bf00f5) (q (ReplayFast.packedGroup 6 0x3a4188403182d2059432b81c103c2069400f84d514de0582002c061006a00cc01884fb05520012018c061095a00d40198047012e1d5407c88e70062026c4358062800b12b40238097105612342458131057e0024002841d06fd00ce03084ad00ce0aa44058097006201842568035044a027c0158033006e13bc04b882300d100ce2568225078e0e1c20c8091023a0f6c47b8033089a01fa04fc035044a01842568097004e027c1e3886b01e61074119829b01be094204fc097006a027401884ef012e01a648f823906121d341b986eb10121d22033c03500c2025c01884fb00ce21ac54e8069013602761e0805d1369026e48f82390f8e0dcc3754069844a016c547406780c203e401a822500c212b404b8031006e0e1c3aa8063812e0c2458589050f8e1bac133822b05ea021c1f1844907c100de04b803109de17a42148036808f12d4401403795ae194c482803708ba1e2456080bf037d00de16f837111a611c4510837502ba1cf43bf877d045a1e7a01ac04700c2019c04e803513162a5c2168a9c806b018403380f9008e12b401a81db00d200d4009809b02ae011c0ed8097006207740c3809d021100d6009809d00c2019c07c8047095a059c0b18035000e018c01b842d012e00c42c68217073d00d6030811f0e0e007c04f83bb082e18ac01a8174813f086404b803106122304277891f0eaa2c8c29e87230db6164c3fd409d80c2019c07c8047095a04c409a80688137018403380f9008e12b40ed809b02ca04c4034c061012e00c40348823155200ac3fc8443091615ac47b83bb09f60bd448f8b230dc21ad42a5409b808e025c018806100ce03e418484ad09de054453584fb0a9e16541dd891f0eaa2c8c36c87ed0e4615ec2e0406780c212b404b803109de019c009809b044204dc0db88430926068408f409b86121c8c130830c80cf018404b803109de019c48f83c301f20a4418482a280cf13dc0238061095a025c01880670786179c1b6859501f2026c27d8a9d0f8e1074375844f0db60f945b8409b891a054c2af406796461b643a8845d0e920dd42bc82ba808f018404b803109de019c02380f90eaa24144b5818a808f019c023806101360eec20b862b006b05e401a409b920a018404b87530eaa0d1459186df0dc21a7444e81d30e8e0d74250896b0a8501a604d802b12e201cc034409b885a0012034c0910769001600280270135019e04b8b0a808f025c58580970062019c0308069025e13bc04e84ad09160afc0238905031601842568067012e04bc04e806909de00c424582bf12d6011a034c09700c2019c0978069013a00c446084ad09de13ec04f81f7026a061415f8013008e059c0b1821902162c2c15787c6813f0184256809f012e00c451c8539004e0c3a04ec061095a025c04e880b004e009429c412f800e12b4554834b03ee123c09b83ac80d3025c0338061120a12b401884ef158e04bc15582bf0ca606cc07c8ad71182234c03481e2825f2b5c482848f091604dc27d88c111a608e40f181bf00d3117412486f70e7a2cf4574882680cf018448284ad012e00c4277800900c604c43e6848d0a7207140ef802500ce2b5c09782c500d209e40f2412f812e2b5c03084ad026204ba033c061001204c4256830107761f9c315801300ce08840b3430180c212b40048131091a13ec04b803100d209e4585875503170c2446985c10dd61b6c0c5409f812e0c0404f41e3920a234c1e2878b0f021d1418a873307de078a1e2c8d3120a13e41e28adc89f32a1448743c58b621b643f684f9081205741e2873c89f31c9c3b5873916c613fc42244f7812e1d52238c7570ece1dac238876c86e30dc439742df85be0dc40f7873d0e8611c439b43718e621cac2388724808f234c3c58745062a1ccc0f7878d008e19ac55b42a384320c320eac3710e49027e04f81d505450d2e165848a813f0d2c29c8b67004a027a277c4ef012e2b4205dc0bb0ba9103e0f3870f081e1d42177c2ef109a0e8c1c144f381b629da278c6f9043f087c38744ef8ea216943a544e98866298a272c887134d11e623c874c87970f2c3be433d8df20cf43a5424187ce1e5412086110df50f2e38287950ee90eb61d68539004e228a1d6c8c507590b1e43b874d123e0b1a134c9b90a4a22a407482690796246c1a68868899b22ec266868688571ca43ac871508561bfa1ebc70f0e921cd40f483d689b718f437c41a7834e1cd2269c6f90e1e18f43a344cd8e761d042d4877489971a0c3ff44c98ed210443b944bf91820f561ea874e839f073c0e08558896b0efc2558351858a262c1a88442847f166c36d86850b660f441228087047d128e25185d2895f280c4ff88be895303a4134449d884a1272251c35104d11276213802a8927001c4a243bd930616ba191c02707790a562f782950c110c2e26884d706460c2a248c56d0ade0ddc3b8877712121d62243c76101aa1d720fec69d0cea185c3ee81fd07110906461876081c3090411d80e104f912163a487230dba1be2240c8070baa2a1c494447d8c92111223dc3770e9511e642686f885cb239417242918bb2265c585403f94ca20444d2403b86ee0edc4d28383053200fc01d829083330fa44c1850282e72a640128172823304640cc8b5c88cb0b2c22ac39d083e110e1d080af073910de1918a6f086d10ee49785be886f) (ReplayFast.packedGroup 6 0x13bc39a81e90b72108418a8097014622ec5c08b6d0c2a1b6408fc1370b6903fe2dc8421062a014403781d1005e179404b811f10b2145413a8ac501b6203c22983e501fd04260f485b908420c5431d86170402010420540ff96da1d4c25f84e3116901be2f285d480a3179407f805100de108405185d30ba2100424e8709012e203c39a82490b720c5430b86890dbe1d2c1f683cf0b6a0bd426c8b2f170101be2f280ff00de230207fc5d30ba209b424e406f807604b2028c0990e6a07a4028806e80ff136c3a3406f90b2179404b84210ba6174424e8a3d033e125425384ab0e4e1c94394872f05d21f543ec405180a221642f280970842174c2e88a3d092a129c25584ad120a1c4438d87130e2a16043ec405181321cd442c85e500fe014410d84210ba2292c0374051843601fc2c085e50ba228f424a84a700a101fe2f285d280df1db4545876a80a3025c42c80990e6a014448284ef06fa0c7c03440518eee2a2c3ba403b8bca09ac03f81030ba623cc1118427093a10940e5815e805f00ec08485e5005e09c4139849d031100be01d885909de00bc08483c3078e0eec1d288c101fe0144205806e80a3087402840ff89de16e418a80970e4e1c94394872f0faa0a7422e834e80df00ec42c84ef0b720eec18a83c3078e0e9404b86f50dfa1bfc1d18581069d014612b85b9062a069a01dc3bb0e920424028827104e600ac24e85e5023e00bc1dd83c3078e298c39a85b9062a025c277867b0e9e15f43a386f90e9600ec3a8405187762b1401787350b720c541e183c7074a025c03780ff08b60144339814d02861ca414e843082870e941dd83c7078600bc39a806f01fe014422d8ac50b720c5404b81ef02860524266414d8eb21c942d484c680a316e418a80970cfa0144200881f04561d1c56282b109320e4c0fa830681ff2b1439a85b9062a025c3ae87730e061cb455a85a9053a07bc17180ff117619f40a4c81f08020142037c06f0e9d03fe339814880df025c1dd83c7078616e418a802f0e6a03fc56283a5144a116c0a6806f03de0584407868682c300bc39a80970bca0e941dd83c7078616e418a80ff144a053402884010d4e1d1c1e984fb0ba101be22d87250dea0a74158839302c2197c35382db05ba0f4c03785410609058630f88a0829b116c1dd8ac507860e9433e86810c3e198c35581430e4a0a7415883d305b6150423641438cfa00bc39a85b907760c5404b81ef12761a1a07fcac50dde1e14398816108b607bc19a402f821209bc136802b0bca12742e8852109f60474277826b013216e41dd831507860f1c1d28097029a050c35386ad0d061d2436d81610e9e1ac43398ac5045613744d584c3098a1d1c07f816109ba2b141588393005e0c1c1e682f905ee16d42f9889b031e17d20b0c1b50ed9050e084826f04da00ac2f2849d0ba2148408e809907860eec0a1414d8286132c35641098b720eec18a83c3078e0e942f2810903ee053404c85d3042e175429b8401093a10940e5815f097201420afc7c314f105360fb810909de16e41dd831507860f1c1d280970e6a0534101815f0eba2ad417381fe82bf15f411684ef03d2057c3af86fb08c60fb4020861502c1057e2be822d07da057a116c4ef0eb207a4250877307161dd20fac3ed03e908ae3af87050bf21cba101c5e5040505360a6875283eb0a7426f8ab30d3e241a01dc3ed0ce61b6c1aa81f50076092c27085b4829b04240a6875082bf2e04515414d829a057c3a741ff97020a7452f85b482bf17943fe414d83ee15f423185e507760f1c1e1810909de08ac0a6814707760f1c0af414d8e6a07dc1e183c7002616e41dd8315074a179404b822d029a12cc1bc81fe829b1bcc0a6866715c908ae23185b9062a0e94460822a845b086419e422b8afa11dc362868300a210042ea42178bca23240ff4203950e07fe24e85d483ef0eec3a440998bca02ec04c849c83c7078c39a41e5895a202a0f1c5b9126e008a0efc3e906fa066425e8a1a83bb178c46484e91179076e00e836b06560c5a0ecc57f03ce20042d641c587da20720e0c587042506fe25385e3033e146c0d187fd0aae09cc1a1802a836f025c03d80051621016616582cd00b106ce30382e1022e11d20d2c513029604fc4bb41a186a2200a0c9c84b04d1062e1a484a8830f0ecc1184175858a105c1ce411f823e04220b4c1e7104d03a611180350782017c4a98061074225541a680e90871059e14e814882cb07b401e820282c717f4237846d021e0a520b0c6710709057e27883d681a321dc0684051871a01420aec0070641055e2be828c82a715e418c40538b02014a0a8c49709cd024e1d387f680d715e40c9400981260022022c0450011000e001806a829f09cc34d414d87da1c5209bc3ed0e9504be1db8746817f1bec38080bf12b104a64088478824f216c3a34051958a08d45b283910d76014437d411f93fe09cc1ef411d8bca0424137826d07bd04262f285d50ba614b424e40d382be1d1a05fc701080e1bfa059c02b0a4e20aa04fc05f0565026e24d81290c52191435386eb029a034c093835f03b101fe0a7826b0bca17542e98427084a127a034c1e7022a25ca033c0b301961cc2031c3c90956165201bc81503fd00d611183c112aa1e3c01b8853006900de1e0878f059a25540748414806b2aa41cd82788067)))) (q (q (ReplayFast.packedGroup 6 0x17a448e88f504a613441cc81830aa900c608284ad012e00bc29281e5091a04c407281a7033e08940d88753036a019c01881d191c61c1c268406791821cd42dc8315012e00bc4fd8949101e0ec409e86df03a2019c30b41bb837619da0e1c38f029219f433f879b0db61a4443e83630eb106d60d3819f095a149411281b10ea604140f280e5005e025c0578585036a25242dc8315012e27ec0e187650b3604f20e1c5b9062a025c4fd852509160aac0e881c301721d320e1c1c3071d07462b18581136d070e34081bb8cc60b220dac00f016600c45a188e309e906c62f180ae834f12b429285d9015d067e04b874b0a4a079439186f9095a1494082848d01ca048c24582ab005e1d343a48403075e0e52072c525118a212c2c280e48153231449f4031801e00c2006c0a9001906160d881d682eb0ee40ba41678aae1564246848b06d20db40c289dd0281007e00f875502ce193c36d859d049200bc4fd85b5112a13645c085d9110a14542e9825711b205ac2684167803e13da019c0730065022e1f785dd1129007e04580610b7218e436d8673049207a411482c702e21d4c25385e7021a165410c82010da60104387801f0df104361e183bb078e1d1c3a481670df1022e36d859d0492043423d81370e9616d4037808a831f09240f482010da6255a0b8c5db16a904360c7874e8117137c27584ed0c9e18e42ce824903d224e4086845f08d6022c0b881bb0c59063e2ce81e90aee116c23d8686803f12b41c3886b0bb20d4a00dc01f00360ff20c4c5450c5505fe1ab8405088905f615b833706760f3a0bdcb6116d6084a0b0c3c90269057e19883b082bb19fc0acc74912fa1ffa0a6c0d50991050e27188b10db21fb436f86750b7e170c0de8507019a1e4c334814306260a5c17e414382f60e2401685fc8273091c09c840701aa1dca09dc77900f621da09cc777080e1dfa09ac8cb074e0a3c22282eb131d04b61b1817f0dbd048639a88770492204a05bc05d05f501e64bf85be80ef078c3aa40758962179c1b6807700ea007c196817c80eb01dc09683c30962179c2ca807506f601e41a38287054d01d603b83c30962179c2ca812d04460db4017883702ba0a1c03083470ef2030c03a80790742115c09a802902762a6a03bc12d078612c42f3859506da1e0c325807908b2115c1a6813900ee0bfc54d802b0a2610741fe801b0cda05f203bc4b10bce0db41e18595025a192c03c845902721e0c22b834d00ea01dc111802f00c21de453780c307fa006c05b817d024219b409a82bd08462d0401581c317060a2456c413595f610040f5843d004a229454d875509f604d209cc01f065e05f209ac309097e0cca096c36d0bce12c41e18011068e0bcc14381db054d01460a1812d00a21d22096c9050e9a047c4b5812d026a04e427d814d0ea904e64b584f70ea604d409684ef0e961c8c3a885e105ae11dc1be83a7027105360578a411056161c1398a4f0bad05264c7867d0ce621c209ec8ad0ead04e620185810a06077c0cc86df03e607c433f82b9071d04d60288159012e1d4c455874d13f61d443a48747017221f44438898815f174c51e85d080a325ac3aa8139023e04f42ca85d9025a13ec24582cd131a12342778097005e039421a88c5015e1cfc09a801502920144041414993f624140a4815b0856074c12083ca81cb122c166839f0bae0394188413d825a13ec4c6811f09160d2c4b583bb0e3e16142e8865282730564017809713f622ac09e812d09f613bc4828149027205340ad81d309220bba0adc8ab0cea1b7c2d7414d8416262a09cc4ef027a056404b802f115624140a48751025a1d4c08f8011054204e416283bf0702262a0a4c9fb137504f64b5875509f604b44c682250ea21d4c2778097005e04f2034c7610eb21d7c388875706c21c941be845d0b0201a208fc11f12d613da08fc11f028700bc0ac411f8ea204b4256811f09de1d4c09ec74d02731c3c312874708ba229a096c15b0ea5047e3a98751095604f208ec34909ad042636f867509220e1204ac4ad020a144c411856b012a00aa07fc51309a102e6201840907e901fe585802f115501be2dc89370af61c8c07c870f006a159c1a2807e80cf025c3a585710ade15941fc82290ea600bc3a683a707ce100c1248a1f08d2264436f867d06ae19d4000838e80a3020405c86be807717442e9826d118900be0378051005e179401d851b0a6214bc101849d021200aa01dc051012e028c07f849d0b9e14b429181cb09de22ec5c0809900761b7c08f403b89de16e4210831500de1a7430b81e903ce1cd401d81d500cd03fe2dc8421062a028c037805109f600bc2f285d503a203fc084802b0a5604e2084c02709e503fe02881d1005e1794290881f005613bc45d8b8101b609cc137845311822db41f288fa80df0144037849d0a5a14c445d84ef0396148c2e784010842025c2dc80a3062a241404c811f0dbe1b6430b865903d2079c39a803b04861ca404383ed01f50266122824904761cd2037c42100a200bc2f285b900de074418a80ff01320474135826f09de00ac1b2852101ee239c3a9874f081e1c8a07fc05100de0744210802f0bca03fc096851b0a5e12ac015859501b6086422983e5108e241439a8b6d09de07a42dc8421062a17942da86df0c76185c08486d308ba239c38d412d81fe) (q (ReplayFast.packedGroup 6 0x5c12e861501f2043c45d874b0976101c1e783d102de06f4142808d081a119a053c0030e9a1d542ee80cb0e6a029c055c56706ee005c087874a814f032c3a6800301561b7c33a87550bba0fbc42680a7017203a442a834505dd02e63aa8acd01f2078a053c74d07de000c05586df0cea21343a980cb0e6a092436c86590eaa04ec05385dd0c62005c12e80f9021e04e4287874b01720fac074850701da16dc1d3888881971d3400180ab0db219643aa813b014e081c2ee83ef045201ec3a5875306ee101c1e880cb0b8616fc0de80cd0a0e098a065c74d000602ac03d874b0dbe19d43ca86f901d224da055c7550ea60fbc2ee80b2814f17741f786eb0db602cc3a9409b80821bea047c02d014e023a049c8c30e490176028888b0129000e00187470e9a0fbc3aa85dd000601743a580930dbe19d41d988750e9a1d542ee800300ba1d2c03d873500c206dc004801680bb01743aa85dd02760fbc1bb84070e8e0ecc46186710ce619d432c868f0dbe0f4422389ef0b66026c062819715f602aa04dc4770eaa177409d83ef06c622cc391840706ee15ec478816f0e8e19c4461405d8eaa17741f786eb0db6024c02e874a812704ec2d9807b16d901761f786ed0cea00de461874680071d34001805d006e14fc3aa80610e962bec09d874f08b617741bb8057134e1adc36f405788b60934391870f03ce086c08a8687013500de3aa80610e96101c57d85dd0ea600dc02b405d868a12ac23b82d70e9a1d542ee813b07de011c46980cb02be01ec3a487530e9607ac1d3836309c61b7c0cc809300ba00fa065c8d308ee1d542ee813b07de1d2406883a706ea01ec3a5811902a60aac4af8b81012a066401f86df00bb00f40dc82b880071d343aa85dd02760fbc25b814d00f61d2c1bb80cb11a601740a183c9044a003c47380090bd20d6404a80df0db200ac3f6865901ae2d0c4ca8441033a0b94001825480bb032c3a68755029a01ec3a58407096e177409d83ef02860f24112800f00ba1abc04a405d91a60ddc02e800704be060441c86eb05aa0c8c11f405d828a29ec38388e300b9032e0a6807b0e960ddc09d834515f60554376874f0e46116c0654155868a2bec3a68755029a01ec3a584070bba04ec12d825f0eaa04ec2ee840715f6096c2df84fb096e1d3c22d8155044a003c0e8814482ab0ddc1f786f902d21c8a0a6c74d0eaa177409d8735003e1bac0a68483080e1d2c1a28060829b1d343aa808b0dbe19d400f86eb0d1e19f425b85dd07de011c46988b90be22d3c0b0872682871d341f78131808e1212090c45b09c619c433b86750c2a1ee436f819103f216d2083c031020d03ae2f180ea823315e433e867f0ce61bb44388385052e0cfa087c0f900c104260ba8060820f025c292848d09160b0c15f830b020b071c08340f18bc6129c075c51b015d034e00f86bd01a5000e00788f9010203c400140e78eda06a41b1841a81bf0b0c1b382f081af035c06f808281c713ec2e940e184d6151c0ca80e701c6104a06ac103103e035206cc5d30316133a06ac9ff0ba2175405fc66510e609ea05cc5df087502761ae847d10b502565c085ae8113079c38540198cba196c0a8810f003202242f7406788b61da202ec7cf01c1015e06a8718809306a4208814d0eed011e3a680b90e9101164358074806f0fb41bb859709c60ef42d786d90fda1964437814307a100762e985d115fa2312009c9fb09220bbc18d400980621d5408284ad0012257c24587530a4e00ac009804708860eec1e08049003a10b450886d0802712b4004848b09f603e4018895f0ea62c2c09d81830ea9002601880f90eaa12b41558045055a002446980130296048c01b807b00ae1be43a4874b026e180a02bc7270dea1ca402083ab08220712009c2ad0eaa2c2c3a9801309f61234091803700f603940ae86de806f234c39a801f0c8a096439140138ea62c2c469813b02e500260228105095a0b2c16680470056004c004801d08460eec17d8a6101b204c453b85871531007607c80310ea62c2c256804700260ab409d8755020a012403d801d11822db40988119158200dc0f0832480930b4c58589fb01661b8c0848695008202fa00eca61055a04ec03d8b5711822db45a08ac10072204a004c105005603e401884ad0a26052c0988a6105f6002403d842d012a2d5c13b8abf01d60ffa004ca6105f6247c2898047055a04ec4fd8057073e161400e8009123a23d4498401d9682012400e836f0aae136456186df0cea11ec23c4057947a038c5a0803905ca23040904045855603e40188105095a089402b819f091a04c4033886b034e0d2c4b883c1013a01741cf80e301ba2d04041804502aa247418e8a6e834f1d5446989490e921d1c3a6829d08120fbc0a44067855604ec3aa8b0b0ea6019c46981a70dbe1b6434e86750cfe1fb403c85090a0e06cc3a4874706ea0ea446781b083671c9c2f8872507520e5c0d8c299053a128452b860f07ee06ca0d3c0e500f605c439a406780ce25c20cfc13b0eaa13ec289852716161d4c01580670307234c0b9c0790dd61b6c072807b003e1cd2072c1370167138c458407980f201ec3e34067878201742ca82fb0bd1015e11284ad001e0afc16180570a2612240b94057801e08941e484ad020a02cc5a188e70062123409880570c32020407880f305ca) (ReplayFast.packedGroup 6 0x25c3a5859b06ee1d340238ac5002614fc00b83a70bc2166c1bb83ef06c61b7c36c86e30cea19fc32c8695070a27c44b789af079e0f4443e844704ca009406386170a0a18840474025874e263c4b78934802f2b1439380e700ce0402009c749002e1d4c0088001008e000c04b874b0b361d341f780130d8e1d3a009cac50e9e0e9c2f180970e960ddc3a388e70e1e1c8c10d8012803300043a7401383ce055c22d827f022a1a1c30685750c2a0b8c15a86290cfa1a9c3dc86010ce20a7c029816507e20442000c0110e9a0fbc00080130261005e02380110e9a0fbc242401380060d14078807f012e1d2c2cd80130e99000600084ab07920684023874d0006000425583c901d61d4c2f08011020e025c3a5859b07de1d2404a86df0dc619d433f8695014204d2000c0170022000c04b874b0b361d341f78025008e252400c87530bc2000424a84ad0b0626e40718b81013a01a200cc5e30ff900064a4859b06ee025c1f78019027a26dc15581e7091614945c0809503320b4436f83370cea0002012c0170006025c3a5874d0782120405480f10b06299c0568753080202640538746802f000c04b874b0b361d341f7802d00620f040548029004a14c406781cd03920c440788aa30616005c3a94031805a004400180970e96166c1bb874d07de011c01885d90bc6172c2c1875309160aac00c4031805a252402382570022000c04b874b0b360ddc3a683ef006a12b401880331702068c05d87530e6a23042f089b7027a1b944c882d1033213044a64035805a25240238003012e1d2c2cd874d07de00d42538036806b00cc05781a3115213ec3a988311702178404e8746805b004400180970e96166c3a683ef09560f241a2810701d6011c5c08753016a178436f86e30cea19fc34a87490faa04d200cc949136e04f42c081c2802f014404a88db0bc2125402540118006004400b8019005a00d413585cd0e6a064c1118b8100c602bc24a84a7023e1d4c03f80d2806b006400b8223002200d42c1807302f500d60018011002e00d4111808c805b00d411185c90b9e023200cc011002e088c00180190a5e1f940bd40198022000c01687e50032201201bc07f00250066001802d00222a243a683ef0bb2178c00c86e30d2a00da025cb81024d00de2ec80170006178c3a9874d002200d402383ef10fe09cc0b68746805b175c0014019812e27ca00bc74d07de000c0088017003200b404b874b06c61d4a016c0970e96166c2d784d9037d0066078807e802f000c04b874b06ee1d341f781288023081c00180970e96166c1bb874d07de00440238019074a00dc04580170bb2178c02586df0dc21b6437186750cfe196434a838507a2111c3a4875302fe00b4062806d12ce015438184e3035d012e00b80030bc6176404b874b0b361d341f783b0802f012c11080190432000c04583a5012e019400b833c8097000c0088037012e1d2c2cd83770e9a0fbc055826b0e6a2db40f483d50dbe16d402588848157000c008808c811700641e4808b0e8d029e1f785e109ca21fa045c03700320e9400880470006025c3a5859b06ee1d341f788c30ce219d432c86df07a20d8c3a980170e6a012c11787210e9d012e2f180970e96166c2da84d91702207c28a80d8806f00443174019806e000c008807f008e025c3a5859b06ee1d341f780a30ea602ac053808b134e1b643268659079e0bd400c825704d6172c39a850511b2281445d40198b360ddc1f789a70db219641e883cf0dbe1aa434e82130422012c09180b907660e9c0338769106620344a5812d050600640be408b80fe166c3a7808b09c6116c0fc8a1a8173166c1bb83ef134e222436f86d90dc61a7433a867f0d52196434a838312de0fc44d783cf07a205fc0bb828100ce1da441980c502a204aa053c0ab0022000c053808c815700dc1108064814f000c051803700fe025c3a583770e9a0fbc12b826b0fca09c439a85050dca22ec0b580d5017e0472046c5d5149e128a01bc003002e178c0088097014600dc25885950432088c563833c806f000c39a81e9012e1d2c2cd83770e9a0fbc01b86710e121852045c753025a1d3a032c003012e1d2c3a687530e9e1c3c08a812c80270fbc3a981870e8d00460458003012e1d2c2cd83770e9a0fbc05180110b0a0efc25782ef11762e04338861503d21cd400b815a8023000c04b808d00220e74155847f0bc61e740dd80128023029c001808d00ca025c3a58433118a0e6c3f28547042204cc0e3849f0022026459985d90b06269c16086df0cea004a053c003011a025c3a5859b0e9a0fbc2c3858b151a083c25785d5170210cc462839b0a8e0b040ad8012811b0e7c21984350fca070453c408b8006088c1e0805f12aa254c10a8433029d005e2f180e10205000e0538003040e1d343aa85dd02760fbc00b873500f61d2c1bb8407011602ac253808d0ce21a3423c88c301d21d1c3a483c9017102363f686590b8602342df40ab8eaa1cd403d874b080e0ddc103874f015619c43468479118603a43a38749079212c405cc3a7023204d2055c4070fda19642e181bd081a0f440668262811b06f41e783d1019a0ce4131408b8eaa15dc3a7806f0ea9005e001874d07de1d5404586df0cea1774055884d014e14fc00f86eb0db2005c03787550aee182c0748702802f19640f4813b0eaa))) (q (ReplayFast.packedGroup 6 0x4604881ac80170024000802f0eaa000c2ec800d0b8a1d1c38784a70296045425281230022088c26d86f90ae6002a008c4a70a26122c217814b044e0f1c09f802101ea041426887cb086e0a2c31982cf082e1542004c009000200bc006813b00c21d2c1bb83ed002208841128afb0e461d1c003874f03ce1c82008c001005e1d5400185d9001a004425987470e9e16542dd81f68023000401787550b8a000a003c12f0df1000e0068001005e04ec00883c70026000c2f38017002a129c2ca82190446234c00c8167091a122c00384d9024607340e382cf01320a2c2d884d70dbe19b431d8647035608ec1818735118208243d24019800200bc00b80110006179c1e38015094e165411188d302761d5427d851300f22e0437586db003e29941938734800f12342458141000e0b3a00ac001001a004400980150006005c2f3853f078e00bc09d875500c22b343a583ed0032088c2ca801d0046006c540802906d2009447a80f5010a030422c402589a229342ae401b803a10f4015801b01ea146447a8afd031a1342011c82f170202543a386df053a0a9200dc08508a2115c00d80c115a90076079805b0105005e00080030a7e00340098011005e04ec3aa801700c21d2c011805f0039008e00b80610e96000400880b7000614fc0068013078e00bc09d8755073e107c20a801d95f600661f68377105e1d3c3a3845b053a015c0fe83dc802f000400880b70006179c0068013002a0f1c2538823153a165422a83110056123410c805905fe073c1cf844b09b201f401c82e505d9000e0008011078e0034017813b0ea6000c00b80b7005a00ac00e858b08ca0c44056809909c6009c00c883f03120c2a00ec0010022005c05b8003005a00ac00e800d002600541e3802f004a008c0b581c7039600c407e80810c560b943a5873506120fb437240318002004400b80b7000600b40158023038e004c08d812515b22db45c08018805b107c0bc4023804a0264000800d00061d4c017813b004e008c26c84d11701008e000802f0eaa04ec00680130ea6000c00e8027004a00645058735041a008a00cc001005e04ec2d886df0d3a00343a380190ea5009e294819b16250096000800d0022004c0018017003a1d4c00a83c7005e1d545a18323133e2aec13b827d154601ec0e480e50616066a00bc75300260004017801700ed00760088753002600041e3802f0eaa088c04f801703c5004e0008011001a00bc09d8755028e004c435874b0ea60ddc1f684e314ca1b7c37086d90d3a19d444e87ed003a121c14e84a10712291c0fe896d008600f40dc845f022e058c3d3863506b606142a4401d800200bc3aa80130e960044435875309c6299436f869d001a002411b40198c221d42008c0110caa1be400c80130e9600040178755007e0edc00687468033004c3a583ed001a006436f867512d21d1a00ccb810012004c3a583ed06ee0034000802f027616cc463802f0eaa1d1c3a783b70aee126422d88b703f21c82008c011001a01ec39a81e90492006436f869d0c76007437d86f30746129408a89610fba0a4c10284ed09d611843d3401d8032007436f401980f61cd40308001005e1d540b886a50ea613645c085e7094e006200ec07b0e6a18ec10f818e8033069407f40118e960ddc00684d2801f0a742528906801b00041e1802f0eaa004439a800f008a179c2588595003e19f403a8221001a0564009c06100120012006c001001e0424006874a801f00040078001005e00443aa85c50e6a04ec00f80770dd6004c0308acd009226b2009c75501f20024469805100f10046000801100261d4c00bc001005e1d542e2807b0e960fb41bb813b01661b643f686590e9210442bc89b100d601741e783d104ae13ec17a8087099e08f41f981aa802701ec1e1804506da179c009844f08ae03dc00d80b1017a036c4cc4013878601142f384b10b2a004c03d802f087a229406e832901860dea009c36d004e03dc47f8a59124d004603d874b0022003600085e7068a00bc0098afb078612c42ca8219008a0fb41bb82d702761d5421f8075028e1d3c39186f903ce116c02081d90c2a1a1c126824f0ce218dc30e864507122de4027829f02261824006804d0c4e03bc03840138bce188c03a40118002003e1e1834100071d4c3a78001005e154a000c011000227e400c400180021d3c3a68003012e1d2c00880010026007401285d90b360ddc1f7845b005a005c25b83bf0062079c0f683d90e6204b409089c702162d3c0898225001e02940a289e50f5500c600180970e96166c1bb874d07de221450d4025803a004400180970e961d3401280190062005e2cd837707de116c01986df06c61cc43b081e7002d00ce1bb86750c2e079c04940318032004c00e80250006025c3a5859b06ee1d341f7807f0f3a1004462845b0a0a1cd401d80c904da072c04a82430db2021c32c80fa805b004400180970e960ddc3a683ef0ea6116c2cd85e109c604b40448a1a804b00040518002803b000c00980010e9a0fbc04b874b06ee0074008802d004a1c8c2bf874e805b0774460401d8bc6025c3a5859b1176207c28a8401118a00ec00e85d303922db426c84d70b6a0bd44c140258006025c3a5859b06ee1d341f786170dbe077439a82490b6a178c26c8b810a2a007200bc3b30e41004e00080110006) (q (ReplayFast.packedGroup 3 0x165410c806f0da61cd403d874b08f604dc003c2d9071207ec2da4005800200bc3aa8003001a1d1c14e80090ea211742e28b8102760014435847b026e001c3e985110cee19d43a787b90dbe03e4239820d0b6a07e417140098012000401787550006176c006813b0ea6002c030882f0e960ddc00883c70e8e1c3c3a785bb08b604542bb87490fba1a6430a81e70e46088c04f4011800200bc3aa800d0012000c2ed875300161d1c37c80610e960ddc31e870e8017002c00480030bb20034000802f0eaa144c253814b09161654155813f074a0f1c1dd80110f9625dc03d874b03d60fb41fd8579082220740a4829d0135) (ReplayFast.packedGroup 2 0x1005e1d5409d800d00122e043a3875108ba0a74002870f001e129435087b90bfe1b8400180610e9e1d2c23d81370aee001a001c001005e1d54001800500121d44006874717021c3c00786a10bfe04343dc86e10d461804252829d08ba17142ec813b094e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1650216 : (runProg 6 (evenMask 217) (s1650216,get4 s1650216 0) p1650216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  intro h32 h60 h96 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4050 u32 32) u90 90) u96 96)
  have u42 := (R (R (R Z4091 u32 32) u96 96) u106 106)
  have u50 := (R (R (R Z4095 u32 32) u96 96) u114 114)
  have u62 := (R (R (R Z4100 u32 32) u96 96) u126 126)
  have good : Claims4 f s1650216 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u26 Z1292 26) u58 58),Z2382,Z3339⟩,⟨Z577,(R u1 Z1647 1),Z2619,Z3721⟩,⟨(R u1 Z811 1),Z1883,Z2811,Z4024⟩,⟨Z1048,(R u42 Z2126 42),(R u57 Z3015 57),Z4146⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u124 Z1410 124),Z2414,Z3445⟩,⟨(R Z627 u69 69),Z1720,(R u50 Z2659 50),Z3782⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u70 Z1940 70),Z2840,Z4063⟩,⟨(R u70 Z1095 70),(R (R Z2220 u105 105) u123 123),(R u57 Z3117 57),(R u70 Z1095 70)⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R (R Z1479 u89 89) u125 125),Z2437,Z3570⟩,⟨(R u70 Z677 70),Z1777,Z2719,Z3829⟩,⟨(R Z945 u67 67),(R u71 Z1991 71),Z2862,Z4085⟩,⟨(R u71 Z1142 71),(R u124 Z2259 124),Z3233,(R u71 Z1142 71)⟩⟩,⟨⟨Z513,Z1553,(R u57 (R u50 Z2497 50) 57),Z3654⟩,⟨(R u71 Z726 71),Z1828,(R u62 Z2762 62),Z3877⟩,⟨Z999,(R Z2034 u8 8),Z2911,Z4109⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R Z2327 u105 105) u125 125),(R u62 Z3278 62),(R (R Z1213 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1344,Z2388,Z3373⟩,⟨Z587,(R u65 Z1673 65),Z2639,Z3737⟩,⟨(R (R Z840 u89 89) u113 113),Z1895,Z2815,Z4031⟩,⟨(R Z1056 u69 69),(R (R u42 Z2142 42) u58 58),(R u124 (R u122 Z3092 122) 124),Z4158⟩⟩,⟨⟨(R u71 Z313 71),Z1428,Z2419,Z3509⟩,⟨(R u6 Z644 6),(R (R (R Z1745 u66 66) u106 106) u114 114),Z2680,Z3787⟩,⟨Z907,(R u70 Z1947 70),Z2845,Z4068⟩,⟨(R u70 Z1102 70),(R u42 Z2225 42),(R u57 Z3124 57),(R u70 Z1102 70)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R u62 (R u26 Z1488 26) 62),Z2464,Z3578⟩,⟨(R u7 Z694 7),Z1784,Z2729,Z3837⟩,⟨Z952,(R u71 Z1999 71),Z2885,(R (R Z4092 u32 32) u96 96)⟩,⟨(R u71 Z1150 71),(R u124 Z2269 124),Z3245,(R u71 Z1150 71)⟩⟩,⟨⟨(R Z522 u67 67),Z1572,(R u50 Z2547 50),Z3663⟩,⟨(R u71 Z732 71),Z1841,(R u62 Z2768 62),Z3881⟩,⟨Z1003,Z2045,(R u57 Z2922 57),Z4126⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u62 Z2332 62),(R (R Z3314 u96 96) u126 126),(R u57 (R u26 Z1223 26) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1370 u89 89) u123 123),Z2394,Z3384⟩,⟨(R Z602 u5 5),(R u42 Z1695 42),(R Z2645 u123 123),Z3760⟩,⟨(R u26 Z856 26),(R u6 Z1909 6),Z2829,Z4036⟩,⟨(R u6 Z1071 6),Z2193,(R u124 Z3096 124),(R u6 Z1071 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1450,Z2424,Z3524⟩,⟨(R u70 Z661 70),Z1754,(R u124 Z2690 124),Z3803⟩,⟨Z928,Z1958,Z2850,Z4073⟩,⟨(R u7 Z1118 7),Z2232,(R u62 (R Z3180 u58 58) 62),(R u7 Z1118 7)⟩⟩,⟨⟨Z484,(R (R (R Z1529 u90 90) u96 96) u126 126),Z2483,Z3593⟩,⟨(R u7 Z703 7),(R Z1795 u67 67),(R (R Z2748 u113 113) u125 125),Z3854⟩,⟨Z978,(R u71 Z2004 71),Z2899,(R (R Z4097 u32 32) u96 96)⟩,⟨(R u71 Z1156 71),Z2299,(R (R Z3258 u123 123) u125 125),(R u71 Z1156 71)⟩⟩,⟨⟨Z548,Z1578,(R (R u50 Z2565 50) u58 58),Z3707⟩,⟨Z766,Z1850,Z2783,Z3885⟩,⟨(R Z1027 u5 5),(R Z2060 u72 72),(R u57 Z2927 57),Z4132⟩,⟨(R u57 Z1231 57),(R u42 Z2342 42),Z3320,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1375,Z2410,Z3390⟩,⟨Z616,(R u42 Z1704 42),(R u50 Z2650 50),Z3775⟩,⟨Z872,(R u6 Z1921 6),Z2836,Z4042⟩,⟨(R u70 Z1086 70),Z2201,(R u62 (R u57 Z3110 57) 62),(R u70 Z1086 70)⟩⟩,⟨⟨Z421,Z1468,Z2432,Z3564⟩,⟨(R u70 Z670 70),(R Z1769 u3 3),(R Z2696 u114 114),Z3824⟩,⟨Z935,(R u7 Z1974 7),Z2856,Z4080⟩,⟨(R u7 Z1127 7),Z2254,Z3211,(R u7 Z1127 7)⟩⟩,⟨⟨Z504,Z1547,Z2487,Z3620⟩,⟨(R u71 Z717 71),Z1800,Z2753,Z3873⟩,⟨Z991,Z2022,Z2907,Z4104⟩,⟨(R (R Z1187 u8 8) u32 32),Z2317,Z3264,(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨Z570,(R Z1583 u96 96),Z2600,Z3713⟩,⟨(R (R Z789 u72 72) u96 96),Z1869,(R (R Z2805 u114 114) u126 126),(R (R Z4019 u32 32) u96 96)⟩,⟨Z1039,(R u57 (R u42 Z2072 42) 57),(R u57 Z3011 57),Z4139⟩,⟨(R u26 Z1274 26),Z2357,Z3331,(R u26 Z1274 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u26 Z1293 26) u58 58),Z2383,Z3341⟩,⟨Z578,(R u1 Z1653 1),Z2620,Z3722⟩,⟨(R u65 Z821 65),Z1886,Z2812,Z4026⟩,⟨(R Z1051 u69 69),(R (R u42 Z2138 42) u58 58),(R u124 (R u122 Z3089 122) 124),Z4153⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u124 Z1411 124),Z2415,Z3446⟩,⟨(R Z628 u69 69),(R (R Z1742 u66 66) u114 114),(R u50 Z2660 50),Z3783⟩,⟨Z898,(R u70 Z1941 70),Z2841,(R (R Z4064 u32 32) u96 96)⟩,⟨(R u70 Z1097 70),(R (R Z2222 u105 105) u123 123),(R u57 Z3118 57),(R u70 Z1097 70)⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R (R Z1480 u89 89) u125 125),Z2450,Z3572⟩,⟨(R u70 Z679 70),Z1778,Z2721,Z3830⟩,⟨(R Z947 u67 67),(R u71 Z1993 71),Z2880,Z4086⟩,⟨(R u71 Z1144 71),(R u124 Z2266 124),Z3234,(R u71 Z1144 71)⟩⟩,⟨⟨Z516,(R Z1555 u32 32),(R u57 Z2499 57),Z3656⟩,⟨(R u71 Z727 71),Z1833,(R u62 (R u50 Z2764 50) 62),Z3878⟩,⟨Z1000,(R Z2035 u8 8),(R u57 Z2919 57),Z4112⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R Z2328 u105 105) u125 125),(R u124 Z3295 124),(R (R Z1214 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨Z161,Z1345,Z2389,Z3375⟩,⟨Z590,(R u65 Z1679 65),(R (R Z2641 u113 113) u123 123),Z3756⟩,⟨Z845,(R Z1900 u69 69),Z2817,Z4033⟩,⟨Z1057,(R (R u42 Z2143 42) u58 58),(R u124 (R u122 Z3093 122) 124),Z4161⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1430,Z2420,Z3512⟩,⟨(R u6 Z647 6),Z1746,(R u124 Z2681 124),Z3789⟩,⟨Z911,(R u70 Z1949 70),Z2846,Z4069⟩,⟨(R u70 Z1103 70),(R u42 Z2227 42),(R u62 Z3172 62),(R u70 Z1103 70)⟩⟩,⟨⟨Z474,(R u62 Z1490 62),Z2470,Z3579⟩,⟨(R u7 Z695 7),Z1786,Z2736,Z3839⟩,⟨Z969,(R u71 Z2000 71),Z2890,(R (R Z4093 u32 32) u96 96)⟩,⟨(R u71 Z1152 71),Z2276,Z3246,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z526 u67 67),Z1573,(R u50 Z2548 50),Z3689⟩,⟨Z735,Z1846,(R u62 (R u50 Z2770 50) 62),Z3882⟩,⟨Z1004,Z2051,(R u57 Z2923 57),Z4127⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2333,Z3317,(R u57 (R u26 Z1225 26) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1371 u89 89) u123 123),Z2399,Z3385⟩,⟨Z607,(R u50 Z1696 50),(R (R Z2646 u113 113) u123 123),Z3761⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),Z2833,Z4038⟩,⟨(R u6 Z1073 6),Z2194,(R u124 Z3097 124),(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z399 65),Z1451,Z2425,Z3545⟩,⟨(R u70 Z664 70),Z1760,(R u124 Z2691 124),Z3805⟩,⟨Z929,(R u7 Z1967 7),Z2853,Z4076⟩,⟨(R u7 Z1120 7),(R u42 Z2234 42),(R u62 (R Z3181 u58 58) 62),(R u7 Z1120 7)⟩⟩,⟨⟨Z493,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2484,Z3596⟩,⟨(R u7 Z704 7),(R Z1797 u67 67),(R Z2750 u125 125),Z3861⟩,⟨Z982,Z2011,Z2902,(R (R Z4098 u32 32) u96 96)⟩,⟨Z1158,Z2304,(R (R Z3259 u123 123) u125 125),Z1158⟩⟩,⟨⟨Z553,Z1579,(R (R u50 Z2566 50) u58 58),Z3708⟩,⟨Z772,Z1851,(R (R Z2800 u114 114) u126 126),Z4015⟩,⟨Z1032,(R Z2061 u72 72),(R u57 Z2928 57),Z4134⟩,⟨(R u57 Z1232 57),(R u62 Z2343 62),Z3321,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u26 Z1377 26),Z2411,Z3427⟩,⟨Z619,(R u50 Z1705 50),(R u50 Z2651 50),Z3776⟩,⟨(R (R Z892 u66 66) u90 90),(R u6 Z1923 6),Z2837,Z4043⟩,⟨(R u70 Z1089 70),Z2214,(R u62 (R u57 Z3111 57) 62),(R u70 Z1089 70)⟩⟩,⟨⟨(R u42 Z425 42),(R (R Z1476 u89 89) u125 125),Z2433,Z3566⟩,⟨(R u70 Z673 70),Z1773,Z2700,Z3826⟩,⟨Z937,(R u7 Z1976 7),Z2857,Z4081⟩,⟨(R u7 Z1129 7),(R u124 Z2255 124),Z3219,(R u7 Z1129 7)⟩⟩,⟨⟨Z506,Z1549,(R u57 (R u50 Z2490 50) 57),Z3644⟩,⟨(R u71 Z720 71),Z1820,(R u50 Z2754 50),Z3874⟩,⟨Z992,Z2023,Z2908,Z4105⟩,⟨Z1196,(R (R Z2323 u105 105) u125 125),(R u62 Z3266 62),Z1196⟩⟩,⟨⟨Z574,(R Z1584 u96 96),Z2615,Z3716⟩,⟨(R u1 Z798 1),(R Z1874 u5 5),Z2806,Z4020⟩,⟨Z1041,(R u57 (R u42 Z2074 42) 57),(R u57 Z3012 57),Z4141⟩,⟨(R u26 Z1275 26),Z2359,Z3333,(R u26 Z1275 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u26 Z1294 26) u58 58),Z2384,Z3353⟩,⟨Z579,(R u1 Z1659 1),Z2626,Z3733⟩,⟨(R u65 Z824 65),Z1889,Z2813,Z4027⟩,⟨(R Z1053 u69 69),(R (R u42 Z2140 42) u58 58),(R u124 (R u122 Z3090 122) 124),Z4154⟩⟩,⟨⟨(R u71 Z311 71),(R u124 Z1421 124),Z2416,Z3469⟩,⟨Z633,(R (R (R Z1743 u66 66) u106 106) u114 114),(R u50 Z2663 50),Z3784⟩,⟨Z902,(R u70 Z1944 70),Z2843,Z4065⟩,⟨(R u70 Z1099 70),Z2223,(R u57 Z3122 57),(R u70 Z1099 70)⟩⟩,⟨⟨Z448,Z1481,Z2456,Z3574⟩,⟨(R u7 Z688 7),Z1780,Z2722,Z3833⟩,⟨(R Z950 u67 67),(R u71 Z1994 71),Z2881,Z4089⟩,⟨(R u71 Z1146 71),Z2267,Z3236,(R u71 Z1146 71)⟩⟩,⟨⟨Z519,(R Z1558 u32 32),(R u57 Z2502 57),Z3658⟩,⟨(R u71 Z729 71),Z1837,(R u50 Z2765 50),Z3879⟩,⟨Z1001,Z2042,(R u57 Z2920 57),Z4123⟩,⟨(R (R Z1215 u72 72) u96 96),Z2329,(R u124 Z3296 124),(R (R Z1215 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1346,Z2390,Z3380⟩,⟨Z599,(R (R Z1687 u105 105) u113 113),(R (R Z2642 u113 113) u123 123),Z3758⟩,⟨(R u26 Z847 26),(R Z1901 u69 69),Z2823,Z4034⟩,⟨(R u6 Z1063 6),Z2170,(R u124 (R u122 Z3094 122) 124),Z4164⟩⟩,⟨⟨(R u1 Z373 1),Z1433,Z2421,Z3517⟩,⟨(R u6 Z650 6),Z1749,(R u124 Z2682 124),Z3791⟩,⟨Z925,(R u70 Z1950 70),Z2847,Z4071⟩,⟨Z1105,Z2228,(R u62 Z3178 62),Z1105⟩⟩,⟨⟨Z477,(R u62 (R u26 Z1499 26) 62),Z2477,Z3589⟩,⟨(R u7 Z700 7),Z1789,Z2742,Z3840⟩,⟨Z973,(R u71 Z2002 71),Z2891,(R (R Z4094 u32 32) u96 96)⟩,⟨(R u71 Z1153 71),Z2278,Z3247,(R u71 Z1153 71)⟩⟩,⟨⟨Z528,Z1575,(R (R u50 Z2562 50) u58 58),Z3690⟩,⟨(R (R Z760 u8 8) u32 32),Z1848,(R u62 (R u50 Z2771 50) 62),Z3883⟩,⟨Z1013,Z2054,(R u57 Z2924 57),Z4128⟩,⟨(R u57 (R u26 Z1226 26) 57),(R u62 (R u42 Z2335 42) 62),Z3318,(R u57 (R u26 Z1226 26) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1372 u89 89) u123 123),Z2401,Z3386⟩,⟨Z610,(R u50 Z1699 50),Z2647,Z3762⟩,⟨(R u50 (R u26 Z860 26) 50),(R u6 Z1918 6),Z2834,Z4039⟩,⟨(R u6 Z1074 6),Z2195,(R u124 (R Z3103 u123 123) 124),(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z405 65),Z1453,Z2427,Z3546⟩,⟨(R u70 Z667 70),Z1763,Z2692,Z3806⟩,⟨Z931,(R u7 Z1968 7),Z2854,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u7 Z1124 7),(R u42 Z2236 42),(R u62 (R Z3183 u58 58) 62),(R u7 Z1124 7)⟩⟩,⟨⟨(R Z495 u3 3),(R (R (R Z1533 u90 90) u96 96) u126 126),Z2485,Z3610⟩,⟨(R u7 Z706 7),(R Z1798 u67 67),(R (R Z2751 u113 113) u125 125),Z3866⟩,⟨Z983,Z2016,Z2905,(R (R Z4101 u32 32) u96 96)⟩,⟨Z1176,Z2306,(R (R Z3260 u123 123) u125 125),Z1176⟩⟩,⟨⟨Z561,(R Z1581 u96 96),(R (R u50 Z2567 50) u58 58),Z3710⟩,⟨Z778,Z1852,(R (R Z2801 u114 114) u126 126),Z4017⟩,⟨Z1035,(R u57 (R u42 Z2067 42) 57),(R (R u57 Z2929 57) u58 58),Z4135⟩,⟨(R u57 Z1234 57),(R u62 (R u42 Z2346 42) 62),Z3327,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u26 Z1378 26),Z2412,Z3432⟩,⟨Z622,(R u50 (R u42 Z1707 42) 50),Z2653,Z3778⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u70 Z1935 70),Z2838,Z4044⟩,⟨(R u70 Z1091 70),(R (R Z2217 u105 105) u123 123),(R u62 (R u57 Z3112 57) 62),(R u70 Z1091 70)⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R (R Z1477 u89 89) u125 125),Z2434,Z3568⟩,⟨(R u70 Z674 70),Z1774,Z2712,Z3827⟩,⟨Z939,(R u7 Z1978 7),Z2858,Z4082⟩,⟨(R u7 Z1130 7),Z2256,Z3231,(R u7 Z1130 7)⟩⟩,⟨⟨Z507,Z1550,(R u57 (R u50 Z2493 50) 57),Z3651⟩,⟨(R u71 Z721 71),Z1823,(R u62 Z2755 62),Z3875⟩,⟨Z994,Z2028,Z2909,Z4107⟩,⟨Z1202,(R Z2324 u105 105),(R u62 Z3267 62),Z1202⟩⟩,⟨⟨Z575,(R Z1585 u96 96),Z2616,Z3718⟩,⟨(R u1 Z804 1),(R Z1875 u5 5),Z2807,Z4022⟩,⟨Z1043,(R u57 Z2076 57),(R u57 Z3013 57),Z4142⟩,⟨(R u26 Z1277 26),(R (R Z2380 u106 106) u126 126),Z3335,(R u26 Z1277 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1322,Z2385,Z3372⟩,⟨Z580,(R u65 Z1670 65),Z2630,Z3735⟩,⟨(R u65 Z830 65),Z1892,Z2814,Z4028⟩,⟨(R Z1054 u69 69),(R (R u42 Z2141 42) u58 58),(R u124 (R u122 Z3091 122) 124),Z4157⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1422 u90 90) u96 96),Z2418,Z3470⟩,⟨(R u6 Z638 6),(R (R (R Z1744 u66 66) u106 106) u114 114),(R u124 Z2678 124),Z3786⟩,⟨Z905,(R u70 Z1946 70),Z2844,Z4067⟩,⟨(R u70 Z1100 70),(R u42 Z2224 42),(R u57 Z3123 57),(R u70 Z1100 70)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R u26 Z1487 26),Z2458,Z3575⟩,⟨(R u7 Z691 7),Z1783,Z2725,Z3835⟩,⟨Z951,(R u71 Z1997 71),Z2883,(R (R Z4090 u32 32) u96 96)⟩,⟨(R u71 Z1148 71),(R u124 Z2268 124),Z3237,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z521 u67 67),Z1571,(R u57 Z2503 57),Z3661⟩,⟨(R u71 Z730 71),Z1839,(R u50 Z2766 50),Z3880⟩,⟨Z1002,Z2043,(R u57 Z2921 57),Z4124⟩,⟨(R u57 (R u26 Z1220 26) 57),(R u42 Z2330 42),(R u124 Z3307 124),(R u57 (R u26 Z1220 26) 57)⟩⟩⟩,⟨⟨⟨Z187,Z1354,Z2392,Z3382⟩,⟨(R Z601 u5 5),Z1693,(R (R Z2644 u113 113) u123 123),Z3759⟩,⟨(R u50 (R u26 Z854 26) 50),(R Z1904 u69 69),Z2824,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u6 Z1065 6),Z2191,(R u124 Z3095 124),(R u6 Z1065 6)⟩⟩,⟨⟨(R u1 Z382 1),Z1434,Z2422,Z3522⟩,⟨(R u6 Z653 6),Z1752,Z2683,Z3801⟩,⟨Z926,(R u70 Z1951 70),Z2849,Z4072⟩,⟨(R u7 Z1116 7),Z2230,(R u62 (R Z3179 u58 58) 62),(R u7 Z1116 7)⟩⟩,⟨⟨Z480,(R u62 (R u26 Z1500 26) 62),Z2482,Z3591⟩,⟨(R u7 Z701 7),(R Z1794 u67 67),(R (R Z2747 u113 113) u125 125),Z3841⟩,⟨Z975,(R u71 Z2003 71),Z2894,(R (R Z4096 u32 32) u96 96)⟩,⟨(R u71 Z1155 71),Z2297,Z3257,(R u71 Z1155 71)⟩⟩,⟨⟨Z529,Z1576,(R (R u50 Z2563 50) u58 58),Z3696⟩,⟨(R (R Z763 u8 8) u32 32),Z1849,Z2782,Z3884⟩,⟨Z1022,(R Z2059 u72 72),(R u57 Z2926 57),Z4131⟩,⟨(R u57 Z1229 57),(R u62 (R u42 Z2341 42) 62),Z3319,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z1374 u89 89) u123 123),Z2409,Z3388⟩,⟨Z613,(R u50 (R u42 Z1701 42) 50),(R u50 Z2648 50),Z3763⟩,⟨(R u50 (R u26 Z863 26) 50),(R u6 Z1920 6),Z2835,Z4040⟩,⟨(R u6 Z1077 6),Z2196,(R u62 (R u57 Z3106 57) 62),(R u6 Z1077 6)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1457,Z2430,Z3563⟩,⟨(R u70 Z668 70),(R Z1768 u3 3),(R u124 Z2693 124),Z3823⟩,⟨Z933,(R u7 Z1971 7),Z2855,Z4078⟩,⟨(R u7 Z1126 7),(R u42 Z2238 42),(R u62 (R Z3184 u58 58) 62),(R u7 Z1126 7)⟩⟩,⟨⟨Z501,Z1534,Z2486,Z3613⟩,⟨(R u71 Z714 71),Z1799,(R (R Z2752 u113 113) u125 125),Z3868⟩,⟨Z988,Z2019,Z2906,Z4103⟩,⟨(R (R Z1184 u8 8) u32 32),Z2311,(R (R Z3263 u123 123) u125 125),(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨Z567,(R Z1582 u96 96),Z2594,Z3712⟩,⟨(R (R Z786 u72 72) u96 96),Z1860,(R (R Z2804 u114 114) u126 126),Z4018⟩,⟨Z1037,(R u57 (R u42 Z2070 42) 57),(R u57 Z3010 57),Z4136⟩,⟨(R u57 Z1235 57),(R u62 (R u42 Z2348 42) 62),Z3328,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u26 Z1389 26),Z2413,Z3437⟩,⟨Z625,(R u50 (R u42 Z1710 42) 50),Z2654,Z3780⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u70 Z1938 70),Z2839,Z4047⟩,⟨(R u70 Z1093 70),(R (R Z2219 u105 105) u123 123),(R u57 Z3116 57),(R u70 Z1093 70)⟩⟩,⟨⟨(R u42 Z434 42),(R Z1478 u125 125),Z2435,Z3569⟩,⟨(R u70 Z676 70),Z1775,Z2713,Z3828⟩,⟨Z942,(R u71 Z1988 71),Z2859,Z4084⟩,⟨(R u71 Z1139 71),(R u124 Z2257 124),Z3232,(R u71 Z1139 71)⟩⟩,⟨⟨Z510,Z1552,(R u57 (R u50 Z2496 50) 57),Z3653⟩,⟨(R u71 Z723 71),Z1825,(R u62 (R u50 Z2758 50) 62),Z3876⟩,⟨Z998,(R Z2033 u8 8),Z2910,Z4108⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R Z2325 u105 105) u125 125),Z3272,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z576,(R u1 Z1644 1),Z2618,Z3719⟩,⟨(R u1 Z809 1),Z1880,Z2808,Z4023⟩,⟨Z1045,(R u57 Z2078 57),(R u57 Z3014 57),Z4143⟩,⟨(R (R u26 Z1291 26) u58 58),(R (R Z2381 u106 106) u126 126),Z3337,(R (R u26 Z1291 26) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650216 ok1650216)
