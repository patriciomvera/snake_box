import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s1472989 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (lf 132503030849705) (lf 14966972619) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 1572928) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 6510288981) (lf 141303419347153)) (node (node (lf 93469629776035) (lf 138553095848026) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228421268288241712) (lf 8265136760400524181660) (lf 139104060407996)) (node (lf 129205167055019) (lf 44535120453701) (lf 130307766132901) (lf 3244315))) (node (node (node (lf 385055) (lf 3424613) (lf 385055) (lf 385055)) (lf 417811) (lf 132505178595529) (lf 139104127639757)) (node (node (lf 6241624093) (lf 125355600674856) (lf 6241624093) (lf 6241624093)) (lf 68723839311925) (lf 104576584816600607743361050) (lf 1007699)) (node (lf 125906229436579) (lf 9445602264933327044768) (lf 778271) (lf 70926889525345)) (node (lf 7315365933) (lf 1663051) (lf 1612349146718060582) (lf 3211569))) (node (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 679955) (lf 7584211051)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 106115557138605) (lf 53332555816989) (lf 1908921)) (node (lf 385063) (lf 46734412161093) (lf 141302345490641) (lf 3187075)) (node (lf 7449485359) (lf 5167996997) (lf 15638241449) (lf 3178813))) (node (node (node (lf 188435) (lf 3391869) (lf 188435) (lf 188435)) (lf 106115288703145) (lf 121510330671253) (lf 131957436039342)) (node (node (lf 53330676293663) (lf 119860189937736) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 123709890977997) (lf 8255135803)) (node (lf 8560081976655523119240) (lf 954875284611965122) (lf 6778806307) (lf 3195149)) (node (lf 16040583343) (lf 14832738501) (lf 131407546245291) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (lf 132504104607917) (lf 16040845519) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 1835104) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 123709622493385) (lf 132506789224625)) (node (node (lf 55528894275619) (lf 138553498501216) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421857) (lf 1826911) (lf 1720445434587889726)) (node (lf 1053944579064430763) (lf 119311039013061) (lf 129757943210148) (lf 3178789))) (node (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (lf 33538661834773) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 14832345243) (lf 102266661453876) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 121510733373595) (lf 679987)) (node (lf 125906229502117) (lf 5033730115) (lf 122610177917086) (lf 17249050865)) (node (lf 15906218155) (lf 12175328513094859710530) (lf 7047258185) (lf 3473717))) (node (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 3422871575) (lf 51132995624981) (lf 7584210991)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 68725718605901) (lf 17248755897)) (node (lf 11678310562) (lf 11953868503918762827842) (lf 141302345474257) (lf 3260675)) (node (lf 4228243495) (lf 6241787981) (lf 15638012073) (lf 3408193))) (node (node (node (lf 1294487) (lf 3506557) (lf 1294487) (lf 1294487)) (lf 105565532881064) (lf 120960574849172) (lf 111225898279995991999184944)) (node (node (lf 123705863954589) (lf 131954818023496) (lf 123705863954589) (lf 123705863954589)) (lf 4228341791) (lf 139103053766869) (lf 114852675792889672658419804)) (node (lf 1400875) (lf 1026937276964864197) (lf 7181459523) (lf 3326221)) (node (lf 62125695688745) (lf 1695823) (lf 130857723322538) (lf 3178833)))) (node (node (node (node (lf 1376393) (lf 3318163) (lf 1376393) (lf 1376393)) (lf 1080969475564880044) (lf 62127843418185) (lf 110016382146554406048989228)) (node (node (lf 1946378261) (lf 2064508) (lf 1946378261) (lf 1946378261)) (lf 68723839311931) (lf 123159866671304) (lf 9445818464107209818288)) (node (node (lf 55528894341157) (lf 131957099724906) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 794719) (lf 1720442135247568958)) (node (lf 3288703019) (lf 128107668971721) (lf 7449944135) (lf 3408169))) (node (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (lf 93091568025196665124454420) (lf 1080987069898670284) (lf 139104127590573)) (node (node (lf 12684861589) (lf 119858847760436) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 122060556427418) (lf 8389566517)) (node (lf 1026919682631049378) (lf 6644392003) (lf 53332555735073) (lf 141304224686273)) (node (lf 12684992677) (lf 129207314784459) (lf 7047028777) (lf 3424567))) (node (node (node (lf 117108525670547) (lf 3473779) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674166186006) (lf 102762974726248130400632900) (lf 7449960527)) (node (node (lf 14966595743) (lf 116561118134336) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 53332555767837) (lf 8389615723)) (node (lf 89462576903014139050622984) (lf 125907571876035) (lf 8302034753247350751392) (lf 3482023)) (node (lf 11879702695) (lf 7315628109) (lf 59930565173291) (lf 3178821))) (node (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550665770) (lf 6376022039) (lf 141303419363565)) (node (node (lf 123156108132508) (lf 125358553464916) (lf 123156108132508) (lf 123156108132508)) (lf 106115691405471) (lf 123709890928845) (lf 114852565098911132447113276)) (node (lf 10994736874783114616866) (lf 598087) (lf 59930162520101) (lf 3260687)) (node (lf 62126769446957) (lf 6375989323) (lf 1941613) (lf 3391829)))) (node (node (node (node (lf 1417373) (lf 3490145) (lf 1417373) (lf 1417373)) (lf 3959857203) (lf 12396716465226540220488) (lf 132507057873069)) (node (node (lf 4093911069) (lf 109962437656616) (lf 4093911069) (lf 4093911069)) (lf 68723570860077) (lf 51133398278171) (lf 958563)) (node (lf 99517145063587) (lf 7121298999747529801888) (lf 778331) (lf 8658067521)) (node (lf 4094042157) (lf 8560226109437932765320) (lf 6644359207) (lf 3244331))) (node (node (node (lf 1812127763) (lf 3457387) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 5704933443) (lf 9298240007368015970476)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 1810525) (lf 2105577)) (node (lf 3154452519) (lf 111063963566275) (lf 141302345490653) (lf 17248821441)) (node (lf 1433647) (lf 981897982156300482) (lf 16175145189) (lf 3359035))) (node (node (node (lf 116558702747794) (lf 3449251) (lf 116558702747794) (lf 116558702747794)) (lf 4362543157) (lf 102762974726246480931749908) (lf 132507192090831)) (node (node (lf 14966579351) (lf 128655746220096) (lf 14966579351) (lf 14966579351)) (lf 4362592315) (lf 68725718556701) (lf 1007707)) (node (lf 128104447402149) (lf 117111747322053) (lf 9445746396616225063072) (lf 3178761)) (node (lf 12819226795) (lf 15906480331) (lf 109411845445267746617638954) (lf 3408201))) (node (node (node (lf 102814874558611) (lf 3539327) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 1540279456575832086) (lf 141303419363537)) (node (node (lf 6644129827) (lf 123159932829786) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 139103322218653) (lf 139104127525053)) (node (lf 129204227498147) (lf 13423403202) (lf 107598678058756990325784612) (lf 3277077)) (node (lf 97318524526761) (lf 100949364644900102929465414) (lf 68726792478821) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3539287) (lf 548883) (lf 548883)) (lf 132504104607919) (lf 16040714443) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 1638472) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 5973385289) (lf 132507057660081)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 96718788228421268288241696) (lf 9298167940976811344028) (lf 1153060608667254972)) (node (lf 129205167022243) (lf 48933166948361) (lf 128108474179749) (lf 3277083))) (node (node (node (lf 647199) (lf 3457381) (lf 647199) (lf 647199)) (lf 3959840787) (lf 132506252353743) (lf 139104127639725)) (node (node (lf 10805813403) (lf 128654135607336) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 104576584825607806998102042) (lf 1007667)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 123710025195727) (lf 70926889525313)) (node (lf 11879686315) (lf 58829979623499) (lf 1612349146315407398) (lf 3375413))) (node (node (node (lf 84672462880915) (lf 3408241) (lf 84672462880915) (lf 84672462880915)) (lf 3825623063) (lf 6107586627) (lf 7584211051)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 51133398294605) (lf 1777849)) (node (lf 96218610196643) (lf 55530505183301) (lf 123710025113761) (lf 3195139)) (node (lf 3154468903) (lf 6241755211) (lf 16175145161) (lf 3277117))) (node (node (node (lf 253975) (lf 3416479) (lf 253975) (lf 253975)) (lf 12953526453) (lf 120960776315076) (lf 131407344681134)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 4362592287) (lf 139103322218715) (lf 2072701)) (node (lf 8560118005452542083208) (lf 1026932878649893058) (lf 876643) (lf 3244301)) (node (lf 8781505959783715651750) (lf 15906480325) (lf 130307900137643) (lf 3244363)))) (node (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (lf 132504104607913) (lf 8781650092566125297862) (lf 68727060930605)) (node (node (lf 981886983952629915) (lf 1867876) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 15101272277) (lf 9445818464107210014928)) (node (node (lf 29140078370853) (lf 128658162139236) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744829) (lf 6510338139) (lf 1720445434587758654)) (node (lf 1053944578930204834) (lf 128107132035269) (lf 1062977070777794724) (lf 3227941))) (node (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (lf 93091568025198314593337380) (lf 132506252353737) (lf 139104396091597)) (node (node (lf 10805813397) (lf 105565196386356) (lf 10805813397) (lf 10805813397)) (lf 95507501207548606221221916) (lf 122610245001371) (lf 13651140117477859147826)) (node (lf 810742502202319010) (lf 6644342851) (lf 1843297) (lf 17249050849)) (node (lf 11879686309) (lf 113813212455107) (lf 7047258153) (lf 3522869))) (node (node (node (lf 1243022086335799314) (lf 3359091) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 4228177943) (lf 46734814781461) (lf 7584211023)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 68725718605853) (lf 15638143161)) (node (lf 1384489) (lf 11953940561512800755778) (lf 123709890896033) (lf 3326211)) (node (lf 7449468967) (lf 7315529805) (lf 1080992018976014504) (lf 3440961))) (node (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 990910679573102740) (lf 111225898279995991998988336)) (node (node (lf 123708011454623) (lf 138551887888456) (lf 123708011454623) (lf 123708011454623)) (lf 516143) (lf 121510733455517) (lf 114852675792889672658419772)) (node (lf 58827831877675) (lf 1630279) (lf 7181459491) (lf 3162383)) (node (lf 62126769446959) (lf 6376005711) (lf 1071986469458493610) (lf 3211601)))) (node (node (node (node (lf 1638537) (lf 3375457) (lf 1638537) (lf 1638537)) (lf 1080969475564880040) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 4093878299) (lf 98967321215016) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 10773132750418941878306) (lf 138554169589866) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557171377) (lf 6510338079) (lf 2105473)) (node (lf 3020251173) (lf 119311039013001) (lf 7449944103) (lf 3522857))) (node (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 1080987069898653896) (lf 9298240007368016167116)) (node (node (lf 14832345237) (lf 123157382692916) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 999920078253801626) (lf 7852564565)) (node (lf 1026919682631073957) (lf 13356277955) (lf 106390194929471084095537232) (lf 141304224555201)) (node (lf 15906218149) (lf 120410416439491) (lf 62129454227529) (lf 3473719))) (node (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103722518) (lf 102762089264516544363790356) (lf 7449960495)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 68725987057741) (lf 8389615707)) (node (lf 89464347826477860678582308) (lf 117111747289283) (lf 9445746397716005191840) (lf 3514795)) (node (lf 12819243183) (lf 14027432139) (lf 61030076801067) (lf 3227973))) (node (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665754) (lf 5570617367) (lf 132507192107217)) (node (node (lf 2617548835) (lf 128657088397396) (lf 2617548835) (lf 2617548835)) (lf 105565935583406) (lf 139103322218709) (lf 114852675792886373586534460)) (node (lf 102816082665643) (lf 581699) (lf 107598678076773038304280644) (lf 3293455)) (node (lf 62126769446953) (lf 6375989319) (lf 62129722712165) (lf 3424597)))) (node (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 12396716473473078771788) (lf 139104127639781)) (node (node (lf 6241394717) (lf 116559507521576) (lf 6241394717) (lf 6241394717)) (lf 68723570860061) (lf 51133398212635) (lf 958547)) (node (lf 125905424130211) (lf 9445602264933595545776) (lf 6376087631) (lf 8657969249)) (node (lf 7315267629) (lf 8560262138234951729288) (lf 1612349146718289990) (lf 3260715))) (node (node (node (lf 3422773267) (lf 3309933) (lf 3422773267) (lf 3422773267)) (lf 103366442524820) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 53332555817045) (lf 2105561)) (node (lf 3154452519) (lf 1613893) (lf 123710025212065) (lf 141303419248833)) (node (lf 3288719403) (lf 1053955576194228418) (lf 132506789388489) (lf 3391803))) (node (node (node (lf 116560313360530) (lf 3187075) (lf 116560313360530) (lf 116560313360530)) (lf 3825639465) (lf 102762974726248130400518164) (lf 132507192090799)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (lf 4362592315) (lf 105180088500219139439820828) (lf 1007675)) (node (lf 101716168335497) (lf 125907840344261) (lf 827491) (lf 3211529)) (node (lf 16040452267) (lf 14027432133) (lf 109412288176133265261412394) (lf 3424585))) (node (node (node (lf 120407060603027) (lf 1376296) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 1540282755513368598) (lf 141303419347177)) (node (node (lf 11208532131) (lf 125358956118106) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 139103053717709) (lf 140754468831452)) (node (lf 129205167038635) (lf 13826064583) (lf 107598678076771388835266596) (lf 3326229)) (node (lf 106114751783085) (lf 14027448523) (lf 59930565189709) (lf 3408215))))) (node (node (node (node (node (lf 141841429446674) (lf 3359067) (lf 141841429446674) (lf 141841429446674)) (lf 106114751766697) (lf 14966972615) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 1736788) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 6510288969) (lf 141303419314385)) (node (node (lf 29139809902627) (lf 128657893703776) (lf 29139809902627) (lf 29139809902627)) (lf 96718788228421268019740704) (lf 9298154428528259072156) (lf 8657952863)) (node (lf 837765199746654370) (lf 99135754527527676485877828) (lf 130307497435301) (lf 3178785))) (node (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (lf 1482805) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 10537361557) (lf 131952670539816) (lf 10537361557) (lf 10537361557)) (lf 68723839311901) (lf 122610379350219) (lf 811091)) (node (lf 125905692598437) (lf 1597507) (lf 123710025195679) (lf 70926889394241)) (node (lf 11611234469) (lf 58829979607107) (lf 1908841) (lf 3391797))) (node (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (lf 3825524759) (lf 6107586579) (lf 925807)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (lf 139101174472885) (lf 68725718605909) (lf 17248887001)) (node (lf 11275657378) (lf 55531042054213) (lf 141302345490593) (lf 3219847)) (node (lf 4228243499) (lf 7315497035) (lf 16175145129) (lf 3350935))) (node (node (node (lf 10604437650) (lf 3441021) (lf 10604437650) (lf 10604437650)) (lf 12416622761) (lf 120960776315028) (lf 1974385)) (node (node (lf 1297071879269629980) (lf 125357748158536) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 516155) (lf 123709890977949) (lf 70926889492573)) (node (lf 8560118009301034123400) (lf 1026937276696404162) (lf 811075) (lf 3260685)) (node (lf 1450033) (lf 15906611405) (lf 131407411765419) (lf 3342667)))) (node (node (node (node (lf 13020446866) (lf 3277149) (lf 13020446866) (lf 13020446866)) (lf 864788446912544936) (lf 1712209) (lf 68726792429645)) (node (node (lf 1286173) (lf 1917034) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 14564368585) (lf 9445818464107210014896)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389089) (lf 6510338139) (lf 14093889000143992897598)) (node (lf 1053944579064422562) (lf 114912455598217) (lf 127558718357668) (lf 3309861))) (node (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (lf 93091568025198314593337364) (lf 1008921229322191048) (lf 139104396091565)) (node (node (lf 12684894365) (lf 109963242962996) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899919622172) (lf 122060556427466) (lf 8389566565)) (node (lf 1026915284316102818) (lf 5033746499) (lf 53332690051153) (lf 17249050817)) (node (lf 12685025453) (lf 120410416455883) (lf 7584161865) (lf 3359031))) (node (node (node (lf 1243039678521843730) (lf 3391859) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 1396149973103820838) (lf 48933972254741) (lf 7584210991)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 53332555767885) (lf 140753059381432)) (node (lf 26940786663461) (lf 112713432342723) (lf 123709622460577) (lf 3416479)) (node (lf 7449600047) (lf 6241755205) (lf 1925227) (lf 3522881))) (node (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399027) (lf 5973368855) (lf 111225898279995991730552880)) (node (node (lf 123708011454621) (lf 119860995244116) (lf 123708011454621) (lf 123708011454621)) (lf 516127) (lf 139103053766861) (lf 114852675792889672658288700)) (node (lf 58827831861283) (lf 5302198343) (lf 1876069) (lf 3211535)) (node (lf 35737416605737) (lf 7449747535) (lf 129758144315562) (lf 3342673)))) (node (node (node (node (lf 368669) (lf 3408225) (lf 368669) (lf 368669)) (lf 1080969475564863656) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 6241361947) (lf 102265856147496) (lf 6241361947) (lf 6241361947)) (lf 33539064504349) (lf 52233044189259) (lf 9445818463007429755056)) (node (node (lf 10773348923201055662114) (lf 138554572243056) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557171361) (lf 6510338127) (lf 8658067569)) (node (lf 7315234859) (lf 8560262142083443769540) (lf 7449894983) (lf 3162411))) (node (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 696403) (lf 9298240007368016167084)) (node (node (lf 14832607389) (lf 125356405981236) (lf 14832607389) (lf 14832607389)) (lf 139101174472891) (lf 120960977551514) (lf 7852564533)) (node (lf 1368103) (lf 13624713411) (lf 106390194929471084095537184) (lf 17248952545)) (node (lf 15906349229) (lf 129207314800843) (lf 62129454227497) (lf 3506487))) (node (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 1396149972701069334) (lf 102762974726248130400632852) (lf 909391)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 68725987057693) (lf 8389615675)) (node (lf 89464347790445215167578120) (lf 125907840311491) (lf 9445746397716005126304) (lf 3547567)) (node (lf 16040468655) (lf 13758980293) (lf 109412288176133265261609034) (lf 3342661))) (node (node (node (lf 87421711769747) (lf 3473791) (lf 87421711769747) (lf 87421711769747)) (lf 94905178115550791936065562) (lf 1540282755513466950) (lf 132507192074449)) (node (node (lf 2885984291) (lf 131955623329876) (lf 2885984291) (lf 2885984291)) (lf 105565935583390) (lf 123709890928797) (lf 141304224653533)) (node (lf 129204361732267) (lf 647239) (lf 107598678076773038304280612) (lf 3178773)) (node (lf 11215908654132681343016) (lf 7449731143) (lf 68727060930667) (lf 3473749)))) (node (node (node (node (lf 1679533) (lf 3375461) (lf 1679533) (lf 1679533)) (lf 483379) (lf 132505178595533) (lf 130307900350669)) (node (node (lf 4093878293) (lf 119858042454056) (lf 4093878293) (lf 4093878293)) (lf 35738221977645) (lf 104576584825608357357961290) (lf 958515)) (node (lf 99517413499043) (lf 9445602264933595545760) (lf 6376087583) (lf 8657969217)) (node (lf 4094009381) (lf 8560262142083443769480) (lf 1612349146718289958) (lf 3309867))) (node (node (node (lf 5570256915) (lf 3342701) (lf 5570256915) (lf 5570256915)) (lf 101167217803412) (lf 745555) (lf 9298240007367613317292)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 53332555817037) (lf 2105529)) (node (lf 335911) (lf 46734143692867) (lf 123710025179345) (lf 1157563658807279808)) (node (lf 3288719399) (lf 1053962173398221003) (lf 132506789388457) (lf 3440955))) (node (node (node (lf 116560313417877) (lf 3219847) (lf 116560313417877) (lf 116560313417877)) (lf 4362543145) (lf 121510599237829) (lf 131957436268750)) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592287) (lf 105181121531399715726917660) (lf 8255266907)) (node (lf 101716705222793) (lf 125908377215173) (lf 7181475939) (lf 3227913)) (node (lf 12819226791) (lf 14832771277) (lf 109412288176132714901618730) (lf 3490121))) (node (node (node (lf 120409073885339) (lf 1474612) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 1540282755110715414) (lf 132507057856721)) (node (node (lf 11476967587) (lf 128657491050586) (lf 11476967587) (lf 11476967587)) (lf 35738356260913) (lf 139103053717661) (lf 140754468831420)) (node (lf 102816082649251) (lf 13826056386) (lf 107598678076773038304034852) (lf 3162395)) (node (lf 132503030849709) (lf 14966989007) (lf 59930565189677) (lf 3424599))))) (node (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (lf 132503030833321) (lf 16040714439) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 1785946) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 53332287332425) (lf 141303419314353)) (node (node (lf 55528088969251) (lf 131956428636256) (lf 55528088969251) (lf 55528088969251)) (lf 106115691421881) (lf 9298167940976408625308) (lf 1720445434587889758)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 129757943210180) (lf 3277089))) (node (node (node (lf 148439304618014) (lf 3539301) (lf 148439304618014) (lf 148439304618014)) (lf 33538661834789) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 122610379350171) (lf 811059)) (node (lf 125906229469349) (lf 4765294659) (lf 123160269275294) (lf 70926084087873)) (node (lf 12684992683) (lf 12175256455500821782594) (lf 7584161893) (lf 3424565))) (node (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 4228276247) (lf 1744981) (lf 7584211023)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 139101174472877) (lf 51133398294557) (lf 17248886969)) (node (lf 11678318759) (lf 55531042086981) (lf 123709890961617) (lf 3227907)) (node (lf 7449468971) (lf 5436448837) (lf 132506789159081) (lf 3375425))) (node (node (node (lf 1237138) (lf 3473789) (lf 1237138) (lf 1237138)) (lf 12953526441) (lf 118761551593620) (lf 111225898279995991999184976)) (node (node (lf 106113677910173) (lf 128656283091016) (lf 106113677910173) (lf 106113677910173)) (lf 4228341807) (lf 121510733455565) (lf 68726792364093)) (node (lf 8560118009301034107016) (lf 1026937276964839618) (lf 811043) (lf 3293453)) (node (lf 35737416622121) (lf 8707854109071898132676) (lf 130857723322570) (lf 3490127)))) (node (node (node (node (lf 17717329929) (lf 3342685) (lf 17717329929) (lf 17717329929)) (lf 1080961229026328744) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 2214830107) (lf 1966192) (lf 2214830107) (lf 2214830107)) (lf 35738222026797) (lf 15101272265) (lf 8892402629997261095088)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744825) (lf 6510338127) (lf 1720445433782452286)) (node (lf 1417261) (lf 128107668906181) (lf 129757741613220) (lf 3375401))) (node (node (node (lf 13825851550) (lf 3457383) (lf 13825851550) (lf 13825851550)) (lf 93091568007182266614972436) (lf 1080978823360118984) (lf 139104127590605)) (node (node (lf 14832378013) (lf 116560312827956) (lf 14832378013) (lf 14832378013)) (lf 106115557187765) (lf 999920078253801626) (lf 8389566549)) (node (lf 1026919682362613922) (lf 6644359235) (lf 70925010329693) (lf 141304224686305)) (node (lf 15906250925) (lf 120410282221763) (lf 7584161833) (lf 3408183))) (node (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973103820822) (lf 51132995510293) (lf 909419)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 68725987057749) (lf 1024123)) (node (lf 57727112241189) (lf 117111478853827) (lf 9445746397716005191888) (lf 3449251)) (node (lf 11879702699) (lf 7315497029) (lf 59930565173323) (lf 3547567))) (node (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399019) (lf 5973270551) (lf 132507192107241)) (node (node (lf 105563922088092) (lf 123159530176596) (lf 105563922088092) (lf 105563922088092)) (lf 106115691405487) (lf 139103053766813) (lf 114852675792889672121417788)) (node (lf 10994520702001000833058) (lf 5302198343) (lf 59930162520133) (lf 3244303)) (node (lf 62125695672361) (lf 5302214727) (lf 130857655943338) (lf 3375445)))) (node (node (node (node (lf 147339658756124) (lf 3440993) (lf 147339658756124) (lf 147339658756124)) (lf 434227) (lf 12396644407632502292552) (lf 132507057873101)) (node (node (lf 2214830101) (lf 105564391079976) (lf 2214830101) (lf 2214830101)) (lf 68723570860085) (lf 52233044189211) (lf 1007733)) (node (lf 95119098552483) (lf 106115288670369) (lf 6510338079) (lf 8658067553)) (node (lf 3288703013) (lf 7969930299079227113608) (lf 7449894951) (lf 3195179))) (node (node (node (lf 3422724115) (lf 3441003) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 6107603027) (lf 8855504637150434525356)) (node (node (lf 8117414157133615939732) (lf 128654940913716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 122060489179290) (lf 7852433461)) (node (lf 2751782947) (lf 13624729795) (lf 106390194929471084095471648) (lf 17248952513)) (node (lf 8707709976289488486564) (lf 129207314768067) (lf 57731139051561) (lf 3522871))) (node (node (node (lf 98966516703378) (lf 3252619) (lf 98966516703378) (lf 98966516703378)) (lf 1515577) (lf 102762974708232082422267924) (lf 909359)) (node (node (lf 12819095703) (lf 125357211287616) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 68725718556749) (lf 1007723)) (node (lf 89464347826474012186542088) (lf 125908377182403) (lf 9445746397715736690848) (lf 3383707)) (node (lf 11745452199) (lf 14832738507) (lf 109412288176133265261609002) (lf 3375433))) (node (node (node (lf 120407194837147) (lf 3506559) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124557991190806554) (lf 1540282755513466902) (lf 132507192074417)) (node (node (lf 3422871587) (lf 138552693194836) (lf 3422871587) (lf 3422871587)) (lf 105565935485086) (lf 139103322218701) (lf 141304224653501)) (node (lf 102815948431523) (lf 113812943986883) (lf 107598382910851810972958756) (lf 3227925)) (node (lf 11216124835161333678124) (lf 7449862223) (lf 62129722712109) (lf 3490133)))) (node (node (node (node (lf 13691617436) (lf 3391845) (lf 13691617436) (lf 13691617436)) (lf 417827) (lf 123709085573321) (lf 130307900350637)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 35738221977629) (lf 104576584825608357357961242) (lf 1007715)) (node (lf 125905692565667) (lf 9445602264933595480224) (lf 778319) (lf 8657838145)) (node (lf 7315234853) (lf 8560262142083443753096) (lf 1612345847780524070) (lf 3178801))) (node (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 680003) (lf 1957999)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 68725987057755) (lf 1908953)) (node (lf 319523) (lf 55531042021443) (lf 123710025179297) (lf 3162371)) (node (lf 4228259887) (lf 5436448843) (lf 15638241481) (lf 3522875))) (node (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 35737953542185) (lf 119311307415701) (lf 131957436268718)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 532543) (lf 123709890978005) (lf 8255266875)) (node (lf 8560118009301034123428) (lf 125908377247941) (lf 6778806339) (lf 3178765)) (node (lf 16040452263) (lf 15906513101) (lf 131407546245323) (lf 3162443))) (node (node (node (lf 102815008776339) (lf 1523770) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 1777753) (lf 132507057856689)) (node (node (lf 11476983971) (lf 131956025983066) (lf 11476983971) (lf 11476983971)) (lf 35738222010417) (lf 9298167940976811344076) (lf 140754468700348)) (node (lf 129204361715875) (lf 1646665) (lf 130307766132933) (lf 3195163)) (node (lf 106114751783081) (lf 16040730831) (lf 68726792478797) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p1472989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b42fa866695a7120451c4ad1847a08e40588058959f232414888d8959b0f7c2164acb8e4a2a520b6c55b02d92b2612e821d05b20932426c84d0d552b1e2dc888a958b046c2c44ab1827a2ac42cd4ac3868a220a51dc487086e28ea560c0a7003d2afe35b86b511e12af605384b48ed7216c3b54abb866a0eea55cc59b13be15ca55bc0b1137928fe3558a3f08e92ad610c822a95672a6c23a4ab192ca0932557c5a7068a0e144ce8450955b1b442fc86e895571b3c5174aa98d9e1ba2553c5a70ae524ae437892a8fe721643f9482190b22082550caa110e92a963678603138a29bc37447db90b21f6a551c7b1049d1ede3e787b69543258c2cd4a9f8dae1c2254ec4750b362a6e4b187fe9533169c4e28a470e15293e2428a4e952f291c3834a9585421ac43764a9390ea19b4423c849108d2a461b8841507092a3e1dc85ec951b0b6c3844a8b8be62a12544c64506e22a1e4f08706950b15742ba4a838d4e0932540c24f12c209323b7c76f004d206640d881894ff1b442fa86e894fb002404289a494f729d429a4a7985161bb253bc6d5052e1bb24d7c6d5135d29d63fc881294e71a8c1264a71948e1682537c98710bd29b6333886d90da29ae437884094d319842f34a6793da1bb2532c9ed0e0d298e430881494c3190452fc5630b35297610b822a94b3011452c4a5b80a608fa52cc33b08cd279e35a810f13011eb64f387ac946f1b5c51b4a57829a19a252ac5f10ae5294e09e859c94a3121c527c4150a651d3609e86ab0b3a1d344264a4d8e3a0b7c4f28a4b849a292643987b190b21ec2523c873148b21644164a438d66043c11587a91305290643b875308a128fe3fd88631099254621a8371068a11d44a88450947b07cc3344a3b868a114251cc43508a128de321870693d31c7c4f44a35886a1152519c4e30dfd26961dd84b68f9b0b6c4d247558eaa1f32518c64f0b3528be28887068e9f1d3c4104a2d882a199a515c64f0b3928a621f8740944f17e43754a2586d60e64248474390ba1d0a49dc93b004d288e10b824e8ebf1d7c00b4a21868a15ca49bc2d705011d063a0893690470dc423a416d868a15cc411845082d705ac0b6849f093a01b403783a5074624ca3efc85b0fbd287e19a83d506cd287637f86fd09fa26f23abc6cf0dda217c3ab886d1249272e21489ca8fef0b243fb4a1b87be0f6c2c34a19943213dc31786fa943326ac37d86fd09f21fda50bc969077128561f2801f09f218ea509c3e106c128461f08366941b282431786311419283e504862d0c5628364a5801f14170b2437f4a098df61bf4163894a940f16a42d58898929713bc4a54a0588060fec3494a0383be0592500c6d913c927fe34a89fd83aa1a2a4fdc1b3003d27e62f8858693ef0b944e149f58362007a4f9c2df0e1127c640e86450eae21b438849ef8dd227b64cc885e93d717c433549e98a2227924f3c86f1039279616f870a93c714444e189e1931e11d23fec8590ff91fe643787f893bf261c40e49d9859a0b2c4ec49dd86e2166a1f6c3eb07d9276e230823e93b318ac00f49d7855e08e24eac29704e51fc63f888631029274e32a870693a3189c00f49cf858a1bfa3c9c7550f2527364cc881c933f267c4c149cb8c4e1a524dec62b137927263a787a6938f1d3c3f949c58c8a156c2cd457d8ab6167a2bbc5770d3215f24e1c5110e15270638389991025253e0ee802e8f83253c43643ed87da1c1a156c7c105591e9643187a4937f2664384481f90c6207a4dec62d003d26ee32287089373193c2d149b786b2118a3bec7ad10de1f1a22dc85b0ef90fde38583f70e11114e229869b08b51dfe42e877e936b11d41fa870693670aec14149b186be007a4d7c2910dd926b635587a310de212a4d5c631003d21864318860935326643d149a7925e1e8a3a6c74d10552696286870a9347137c25847ab8eaa1eaa4d0c267041605923fbc2c7003d1d4e3a987f6933f115c411c82310921fd24cec7d91337218c3f847a98ea21ea24ccc86f10d9265e25f86ec932b09c43dcc7570f711f763a987dc9327186c37e499186ea11d41fb859a931f1ff442c8872931b1e0c3cdc83f0f35262e10c82970455262610b825b027a08bc2cf87a3130f21bc414498587c2007a4c1c6b3068a15e24c0c55b0ae925fe160801e92d30f5c4b4416f837605ba4bec7df10b61f424bdc58d0b120f8c314801e92f316342c483e306c125de0c185ee92eb15742f985d692e715742fc85d492e30784017496f8d620a8438c86ea92db0f640d4801e92d70f6425a496987b21bea4b3c083005d2586031806112c125963d98963909220ba4b0c13f0282247648e800492bf011422a495d8506256e06d84b092b30214258495785e20a0a4aac401005d1d463a8882292a704f412649518ff2253e3ab87ee929b163c2c385c1025524c600281111261252e276801e92930afc4944947857e0af400f49458bd217bc4a1c1b512830f6400f493f83ba040249ec3b1003d24ee3b68745802e1d143b049398c82167249bc73f000924d61db85ec92670014498c0170e7e216c3af492f90de1eb2496c76b10b61fa2495c8290b3524a63118621003d249e1578282924b0b9438449238c06248615086ea923f0ddc1d98338923b009c3a1885d0ed9246e3b680268e9f1d3c4324919866a179a48bc0a5003d) (ReplayFast.packedGroup 6 0xcc197806d176d2ee65dc8563087a2d9c43987fd08ea0dac1b88bcd119e23641ae85bf0c36161a5e6cbcd091a0d742df801107352f365d988e6977310f410c8447147e201c3b887e70ff6205443887a3101611dc38587071772040c3278bcd0c8a24445d988da979b18945e5c5b90b112e7e5cf888a97930ba4173893a973f2e2c4438b9f10f92f1e10e8b9a973f10f410c86db173d2f1636d8b669787201c4388b06978301bc4994bbf90e62ef62ad877297771ddc3b14bb9818e0b9c38383f50eca1dac3bc87871772127c29a806d01c92ee610c84c1097a1d7c1498231006601325dbc04d0e821dd25dac88d17672e8c27e84fb12521fdc37e4ba7900a2e9c24f4bb1903211d43e8c7d10a652ebe5d08884975b07cc3be4bab869600143ea47d1865e1154228804707020f1c3e84ba98432201a5d3c4770ab6030c403807104361d1c3c04ba5817a00e4047807097471bec37f82c912511f461a587d10ace1d025d0c48111112e7e2ad8b9d96ce2e6e4038870973325a419c83e307c21bea5cbc0e5172b1d2c3c34b938432266c3d28807045e2ad42af85610092011c14987410ebe2e46266834708a12e3e21b84bb0a6614d41f687650f0e03940478097093e11543f9880893530b6c42e89a90e152176146885c971b1b6c36c88c29717144428c88f8971308741264b8787fa10141ce4b85830627425c1c413081e24ea5c0c055058608ea5bfc0d101e12df60ed81df02012dee59e85e696f300b420085ef10ae06125bbc6d50da223225bac40508020ce256ac88f15aa220a5b9c0d900d12dc65b3887e9457158c5154b6b96ce2daa5b7c0d5010d2db62ad85f90ae52dae4f288bc96d315742b94b5b96b624442fc890c96cf0b943854b65881219845b1c0290a4d2d861a7839696bf097443d4b5b8bea180c485485396b2214c5ad86e896bb119c059846292a3139c4a84b5b8dd60a5c45984bf11612d6636986d511852d5e10781af034617a25a8c33506a62862491c00712452aae36a8a770dd2180c45a4aa58036021a513c47304a128662f388570c79215607e8854938b043c4c54951894a13ac42b801e9247014c437c23d047606c40964863876e0ec4252836308c5214e42988c30da61ba242ec21904be043c115485b85b209741804859876e0ce242bc5e7035217ba42ac1a502551df610e82d904ba04f4126877d0601214e46284bf11850436086898090a31c54552416d8d6605b2427c73314312136241895090971c8c491483f8e2e2aaa40dc5a7138920463688a268f8b073c5a840178f8a005a002c7c500091dee3e2877a804f20440134765907e1d923a5c83f0e951d2641f87488e8f215c3a3478b90ae1e2a3bbc8570eed1d7642b875c8fc321743f0479790ba1e5a3cac85b0f291dce42c8772900f218c426480590c6201a3ddc8630f751dc643787708f9f21bc40247bf8f9e1efa1fcc81b07f1202e40d880a9003206c40046ab90aa1aaa3f3c8530d551dce42786aa8ee3212c355476990a21aaa1fcc7e707f1009e3b980268ecb1dc401340178ed2005a3b1c763002d1d2e3b28016800b1d2c00247498e9200123a3c747000905ae36f816a955f1acc5574aa58b4e2a92521c5b714852ae62ad8ab882db16a40b649518d662542507c731141d248e3568922966f1ac459b4ad58e422b52513c6ad144d27de36d89f69373158c4dc4ae78b4e2b9a53bc6b114ed279e2d589e693171ac44c549258db624924b7c6cf12dd25ce368897296271cb45894b5584c6275a0b7c19102dd2aee1ea8aba96a7046409181868e7f156c2b28567000a045439f885b0f112d460d18210969f0ed42564b4d802605940b380fb02912d2e15a8a32969321b43844b478c2a1bf25a2c40907fa1a4a59ac68d07fe1a52424c3810ccd20e64248838906b178c25a47a790b21e9a3b6c51911d91d8643188348ca3028c18e46018d9e2cdc32880270eda21743b08b350c0217fc00b4b4382e6078a5a0c35b0b152cfe06a8282967b185c30c801e967705ec140476b8ed6009a59cc1a9030d297e1b88a5e966f135415486ec966b1bac37482a9054e134c00b4b3385da145c3854b31813e08b23b3c01710221d9a597c6d1165b17d43754b2b897e23b2594c54d0d292c9e34683df0d252c960688320964721843fd4b2186360c740d783e5163f02bc00f4b1d81da0c7a58dc6cf0dd52c662ad88f08e871d0c00247d390ae1f4a58bc18105012c56145828096270ad437e4b11881a0dac1ce40ff81fe0a02587c18705012c36436866896171b4c25f86e8961306941404b078c9e1c1a496c92d004d2c160c18280960710240174b0185160c6a57fc2af06392bf607f814895ef0dac57b4afb819a028c0784af981d6020c06e4af7881a0e5a57ac01302cd2bce1f0836894d7199c414ca6b10512bc639d842b0d252bbe33486eb15db21844214aeb86b6161a4e8c2890502029c4a246358c522742319c633003a18d2574c6d112e92b9e2ad8ae58c8a1672571c5b514792b8610e82e504e52b7e00d80190c6d2b7627486ff05eb12c425681b5014e25a400f42f385ea00a4179409990ca205c26a86ed013214d2550c2ed0a421c2a539c6a30d4e20be5508708905b1684416882f10b2212443987b314e61c2256dc4fd09f6007a56cc4f709f2007a56bc01b003a0b3a56ac4150c82)) (q (ReplayFast.packedGroup 6 0xa5c53b86eb09a6265428a870b10e621c43d387bb045a09cc01a8bba8a2b14545fac219052e2cdc432885f0f4e1ee45fa45158a2a145c10c829714ee1bac26989950e8a1d9c48d883b185a1c2443988710f4e1eec6108272985b086414b8653038e193413886110f7a1e9c4e24995843226525ddcbbb009930ae2e8817098530d742314c27956a0a4c612c1051265308e1ab846298430864149822d0e9600d43c180729833053c36782e5183222222e9c21910ca217c3d387730f7209cc13880f90ba605c400a810b00e6011c1184c1f84320a5c60d83f710e621c43d388610f762fdc1498a7704e6135c60a8c1d88b61d7a60dc219052e1d943b58783183629dc37584d709b21d7c4cac293032a26543d14c1b8432219442f87a70f7230541394c19899e29dc42f89991385305e0248230982b08645fb822d008e01ca609c43b008e1152608c9630ed1290e2ad8a42936b147c4da4c0f8a3e27844e94b978a2a2e5a0a7c14f10f9303632288b898171bfc37e8631129530262888bfa829f053c4444add8c9e24120a7c14f1121064621c843b0e85053e56e81910db6053a603c44d12522822602c273180701ac25841cb8382072c0a94b9787da14ca0a7c14f0f37096c43d41ed911a190c447414f829e07b4504844d141e223c3218929111907b60a7851110f607b45cb887b0f3621cc600479b90421e9c55a828b051a1e6c37f4b978dfa0a2c55a87a3133230020f6c10f172e07b42888c00931b01cc4c6817098032e4c3854bff91ae16e45c1c64511b507b60878b9703da0ba45c14b97941211345068a0f12522434321890a83db124c0f6414f8a22053a5c9c2db110111362778a0a829f21ec10c870710e621c443c88210f4e1d54149814f05d22fe46008ab5045e0a2c37f86fd0be21e6c5ff8b970aea15dc352844d17253006174870710e6086443887bb0f62300437f828b04e6030c1274c01821e086438384b90ef52e0e43c875517f22202149c29302162ad20a7c2e5029d07b643988710f7621e43aa81ed1101053e249887b0e0e21cc43887bb0f4e2fdc10c814f05162ad41168273021e011c039878304321d2c266877a829f124c43d870710e621c43dd88790eaa07b43d38bf70432208437f86fd097213bc3cd814f045e2e0c5cb8bff941a222a5cbc5b5141e223a5c1c5f110ee20644398821170615dc2268347172e14d20a7c8730f4e2fdc3d8810f1706053c5c44b8390ea211c2f889bd141a2434334866703d22e0a3cdc5f109de252c49489bd0c62236446d88d70aba043c2da857483db1e9c5fb821905b60a341808ab5045a09cc13881e703da041402380730f031e043c1879b02e21d1c21c85690ee52ff60bc85e897f710d423b4bf9851a03841814bf784320a54024822c97eb08b4048827297e7175c1e285dc8eff1dfc3cb817104ea00d40394bf1821e15da56ec19115ba224205dc8790eaa21c43dd88730f4e086416d828d01752b7656e888485eb1bfc17a86fa97df00d45e64bed92521bf256ec26b157b13a437f86fb036a2b7455e861b0c5e007c05380b1096a11a45f5c40115752f965f28272957b13a437f86fb036a2b7455e80b1003e25a425a804116dd2af60da84e908ca11a424683e306c6007c19a8abc97d304f45264be7868a22b25f2c7bf10f12f8e26884cd0e89112e11786a5089615e25f0c43908761d02222c4450e8d2f7e37e86ff09fa24a25eec50d110d296640f87a50af229641174bdb8ad22f662218806976316342c381b30255286e50d842c973f07cc18049c18c36270456d86fa96cf04f45154a179222105447349c18c621bf40d881a70b1e17a42f683570806285a3efc3a9065f1f7c3af41918db62e2c5cf856d03220cbc47b8901121222ec25d821916ce1dee240843510e621dc3f987fd17621dca1d1c64513822942197c56d17161b6c1978bd717b222dc45788b3116210d424084bb16ce21cc43888770fe61ff4402881908aa114423a8477093a127c2998033064e0e8c03683810696012c3bd87d497b3221c10c8bd717161b6c21e8bc311192f5e30d86fb0dfa161c1f087d1816a1402197c5b90b7e2f543e888af116622c419788b9115a10d425d847514ea293a5eacbd511de120c4714bd58902121446f47d18b7e16e43e888ed11c223fc5e8c43515112e3e4c787068fa316fc2dc843d0fa2241c54488e28fa310f410c85bf0b7215b45c787d108e92e3e40088770e160b6c5c747d1887a0dc446f88e909761914383887310ee1fcc3b988190fa12e3e40087f910ee204c385870705d20b9c3228b8f11e906465cf819111212ed65b382e504b604f45da4191832221f25daca4917110cbe2df8371115906ee1b88a9c832322245c5832f08fe12140c888e106ba16fc2c6858716ba18bc4fd41918432111c36d843d176a2f4416d828d138621cc43888790f4e1dcc3dd875504e209cc07c806d00de2f543668257060208b40dd8191009a1de43cd856302e12f562dc85bf11d222645e9c1f304be0c025e8c219178a21cc3d8889705ca2f3a5dacbc317690cbe5c5832e979f096c4a9432f8db60cbc44340bb845a09cc181808f006a02ec5e6c073009a1ddc3c0432f865e21ea5e1c56317852ee64388706865f10f410c844717720b6c12f828d138621cc43887a70ffa1dcc3dd8ab5045a11d423b8273020a) (ReplayFast.packedGroup 6 0x9614982970db608640128027052603243d180c4819329dc2628bb4818b0a4c53b84d909ae0a5c262821917ca1b6c06280c904e62a8c3de40258db6008c012851b183d0a4e14b86db043214ac60d8497004f219442f87a70f7226644c5829304e209cc1738709020a031401344978db6125c4ca4c1b8db6146c1fb89ed132901be14b86db0432223c172870b10e621c443087bb14ee1bac4e4827104e618242fa825b0f4e086414b822d1316041404a874b0ece1de43ce817100423084262806e8a3b217c265c9991415125e28e851b052e1b6c10c8a771392125c26484cb04e61d143df891b10f20b9a5f2c2970db6086460f8c2117ca0b9a5dac2970db608643dc899904e60b9c1fb80c518352e7e3df886a80df01bc036804c826f04dc43d477f8ea61f9a0c8c435113504de36d821910a62ed409b877f122a237416d828d04be06423bfc50904d61cac4478b9f091e1dfc27186fb0dfe2b5c0da82cf014e02b4259855507f610ba5cfc88f0e5614241358c510eff1b6c10c85210a3e146446982db051a097c5cf87cb0f921f1c3d387bb13322ad4116829304e60b9c384810501221dfa628c4e30aa61bec37f80ad189b06d41674137826e22425f7c38706660d8a2e9c4df08c904de447813717de21cc41085d3111630562da8a8a97df249432185d38e723054446413784b61ce410c8c4d10e61ec436d85210a3e14645f782e5049e2e242388061027204dc3b785d30ee5313639c851917de190c4924c3f97da13e437f4c338aa615641fe842e9517043c5454c318e7230525dac6db1769282e3228706909f1ce442784f9141530565d184f9182906460c88b9e985709bc3844c178ea21da2326c10f02ad0b9e36d82e70c9a1c224d5c62f13552fbe5f78a0d11f930565d18bed058e2b625fcc563100d2fd620b87ed802e1fb25f7c9930592213a5edc5f30ae506463e587c90f8e1e9c3dd899905262ad4139819104e12e7e1468b9e97a712141b88b938b361a9423a4a939392295c3af84d30c121ba252bc4d505361bb24e4c2991353182c375498d95ce180c52b898090a7005443e47e195261c223e7c6070cd11e5e19a83d506c51d966228468811f023c1c245d38ad21d1a28bc4e908c903e607c8c2a83cf1e9c1164015802a22220c8c3f70e12041406281c7004f246c3218c3e802b21ec0f382970db6086400a82e5185e22142678a7710be1ee44cc82730e160fdc38480c50432217c3dc8271038e09cc43287a7004e1d9448d879d0f06174c21d819100e6041460b45158b12163c2df83608663272411642e9899e221205dc7870a6900560f382970db6086422380150176143428b8b9305d22fd428a886510be1e9c3dc822d17de09ca174c25f110102ee22386db172630bc05d870a829f10fc23a40158a22005204bc1ef0c1619a200ac1e7012e00544388861186500560a786db0e0e192c38582e705d228dc0f3809705f60a5c10c885310ca217c43487a70f721f3c40c8c31110e30e43cb87e1066200543c343318a6e104c21e8773093a0cc41d448538db609ac53b8b3710a6134c3058bc8829f053c39b888e812f079c5e2887110c21b6c249844705ca096c28a408f8ff21f5a00ac0150432025c047823104ea04140b841e790f6053c5ed81e711211f3621a84748f031054322866683cf1b6c10c872d0e52079c3c0888105b60a3412f81f306021f2c3e487c70f4e1eec4cc822d156a0a4c139870b0e120fdc0488105018a1434326877f8c861dfc48d47818db6086447a88ff11b61f34286843709760b6c146887113521eec402890d04e205ac24e816912220e8430d85ec83cf124c4c6887310e221e43dd875503ce2f4c44041e78f4e1b6c10c88f511b60b6c146825f17f20c041168ab504e609c414981e7006a04143c08c14931b124c36d8219111e300428b888105b60a3412f81f30e120c0432686430f961f243d387bb052608b455a827304e200d404881051319300636d8c0097b731344488447029e1cb43948c5510e621c443c87a70eaa2f6c6288bd385b60a345e94bdb8f761b6c10c88ff11b60b6c146825f06060c041168ab504e609c414980e303ce00d4082804d0eea1e543a08bdb02e1315636d8c5505b62f743854c5598a2053a3e6c6db11fe1f3446d4c5385b61c2a626c891189a053c3968493088e1b6c4e180bb81762202626cc4d029d31463968880989f12346144c4d85b622043968890988f311c2564c4b8c26161a624c58f172b21542f644c18982312205ec5350a6602f40728413172902ee36d825f01753126036849e988f035425a478781ca1d943c34c45814a010402b4c438f761f2214ac21905292cc630d8700852b0a545984be397c6246a620c3d10e8930fe3cb8170987b05a42f44c3b85321bac0ca827098730ba4173891a829f053c43e410d8c1e043261bc70b05ce0ba437686e90a662e5c14c83cb127530d61e9842c979b15ac3a04b2b899e2caa0a7c889179a053c36782e5185e221a619ca77186312fc4434c2f897e143453b8c2d93da1c2a061c0c3007201ca60cc55b0b5615e25e6cbcd1111265610c829714ee1bac1e88995101a025404f8273045a1e9c3de480d89b61d2c4064bcd9832053c172887b0d9e096c2498219052e2fd428a886510be1e9c3dc8999045a09cc38580350a2e2f3228acbf50432))) (q (q (ReplayFast.packedGroup 6 0x26d268fc6af10e621c43f9886108a227e6374833b13f1347636a82910dd5346e02c823e9a330edc2564d1783360c0268ac085050d344e2fc85748fdb1fb420c4d058c0634142b94d1192c621d441f41bb886a06ea510c6b30b662882687c5ad1459343604284b49a17291c3844d09899e121c683c3450d5a05b42b986a11a0b1d4443386e89a0708746084d01887a2e6c6514cff8d421c1a67ec39d17ea0e7a67dc61d06aa179c203833899f3082c3464cf785760a0267ac5f30ba9289e3548a2699e72d9c4644cf18166284c621c00900b1216e16c821d10b6310c1384cef830617b249fc23d047202c449f4ced847233ae15b82b9003d33a611e82390b12163405883e3127f06d400f45df8bbe06cc49f89d099cf1ba4376860905361d7a672c283051202d40d3801e9727261c3fc8b9299c709940084ce1892200441cc4a218be62882222c3e5016a007a221c4430889337e66e84f915b226f415e86fc99bb1bfc37d82bf1379336e49482cd0dfd33662348585047d0436356810c99af1cdc66b831d01ce007a66bc73704120c6a0e0c70907ee02fc0e0891a99ab10ec10f874699a7005c41e86108113014c02a808898bf317c25847f189021adc0248ccf0fe228d263dc2170d6a31ea668c21704b20932266c413099a32d2667c0e309a214d2666c0b100ad332e44988b9115622a4459877d83e61c9c3be432783e224ea0a7c327029d33261f18362998f1b6428c8706998b1cb45d94cc387aa0ee2108c1ad042133060538086997f0b2c56d4cbd8c06260265dc1a5030932e6055831e927302a404443eb87d624e265bc23b047e099409642e38a420b8c3874cb58a2214ca0e4c347067e0722659c0ef0aa9072e09d81cb0b3932c6084821b045d32be2478c7e995b17143664cab8a3228da339c6730aa932a628f89d288ef10f428c8476994f18fc2f44ca585c624ea651c6d90a321c2a650c4cf1471327e21a8806993b12b4060c4090bcd02fe05f80c10e15326e35881f305422bba64cc6d50dd5325e0758550992b03dc079822a8877088421d8806992700cc4994c91857608fa58ac1871629323e3688bf8991b1abc26286d30dd9322e21b84c508a90a7614e822b032e0c02644c1e105ed321e15082df042e096443988790f4e1ec43aa822b049a05346124c858e321b3c2628519185a31c2612c2a10e320c0216ec21704b20b74031824e8217042c6124c838c862a7a640c6ed051631f25dac13d176931fe39b85c30d990cc635883310dd526a615389a898fb143436c870b093e0b5c035828298f7156c51f4c7989ae1ba2428c24f134e08b2183c23d060e08fa3e1c329074d0aae3a587c3055516d62da88508e9b19042b1874c8793075410743c7878e0f2451c406f8a3e01ba63bc1ff03c531d616f824c951b1b6c5464c7390c21ba42b7c99b100e15bc2284c718d9e2a523c4cbe10f12044a2afc55f0ac21d02637c6cf0c8a2bba636c5550d8a1542635c1f310b531a61b88a6094eb10d44118a7514a1319e3908a4f102e20543fe886108ea1a843744c65868e0cfc4994c638ee2217a630c5631539317e20084b4950b04445424c5d8c3e187400f4c5b8036006431d49218d62248262cca9b0b3d315e2e1839e98ab0dcc1ba891c98a30b2c166801e930b1bf437d82cb059a26124fac6fd0df6162405a89f4983f0af415f8c1e98431edc3554c1f95b6007c1f186fa98372af427486ff0df60af415f83e3003d305e215839c97eb0ccc1be4be5885615625dac82b0b392b961418289034e0b52545c283034e0a22543c5a70ab6279c09e881d130e2b924dfc29117592656141828703b22ce24c6c1270b1124c62da855d0c8615cc431cae3103e210a428c6b50aba305c54548498dd61ba415282a307922fd23d0c5d309be31142588863096914b606880ee86930f041a443f38d660d1421b83ed982e15ca1c0c61f0c3a08e411e83438162007a0fac3d7003d07260848930837f1ab4153860f0dd506f62b0821b100d032e38a86cf0c061ab42ad85a70c8a06f43848707019606fc0e4859b157221444158a45079a207c430884513021bac33380a1033a1d7c1f6876a83931c5432286cf037a1c240df87070b4e156c30186ad03922114421882110c226042b986e90dd60f34050819d0701072636787150c8a06f438383f303921c240df80cb0b4e156c30186ad0cce1dac3f481f50ae61d4443386e9079214b420b41f587e60f1c2888416837b19142d3855b0e2a1b3c30186ad10e621c443a8821148a218442389810ae62b9c4c686e90dd619a40ce80f3079a06f405087450ece1e843c681f512de044a0e4c6450b4e156c38a86cf0c061ab40e4870710e621d44108847109215ca0e4c1c90c8a169c2ad87150d9e180c3568845108621044108861133226042b986e90dd61c240ce8343014206fc1c0c7451329072632285a70ab61c5436786030d5a199c3348411070215cc40e87511332219c38486e90dd606fc4ca80a103321d120dfc6450b4e1c5430181c9037e2b9c4148668932b0fcc49cc0cb1235192e2328467016a26c228dc5631271125e2c0858307cd0db628d89d285cf1dc43d1822e852710dc24f413784121a42012c02510f5032607a819302e101be325836d150d009609b885300de223c1728024818b26fc42f402584b60092013c0951019) (ReplayFast.packedGroup 6 0x22d26efc6590cb600ba4cbc49316b2265a155c1a1055524e6143828101a624e269bc281050605ec689c07d003d335627584e7003d2cfe21e850b10452bb62ae8d12925f06c4098482f98a21bf40d9823e904f2b6c31c467385be236a338c6990d2e19142d6882e87eb1ac401242fd8aa6155c1ee842e855b06d40d9824084a3133c55641cb8ce219ca0ccc6af0e2e34da032caed0ccd00fe01f806482a7036c59f40c784b604f42d5855b0d6a043c2bc881d104e261c49787930f5634cc2cf824d04a2072c0a9822b045e0fd4063819905fa02743b582ac89e313c427a801e8d471a8c66a4ddd8a12148c484871b1a75376e24288229bb31c3c5238d329a77191469d8ae69baf139c25a4dd58e3a374e16f870e9ba31b3c36c89009b931b3c48a47cf99b61f3c30d86f91252188c05480b31b920a1c0c18cb69b93372443f4dcf8bda179c0ed81848f9f372437e82bb10fd07c60f887ce9b9b09945684dcb83b206126e4ccdb1b8e1b844434dc789da13bc6288bec99b7336c37d4dc18e5a301a6dfc873102e1444367883f0e2e133c3578b331952195c29980990dda2aa448d83c703421d126aac267153622e43228dbf115a172436687130e721cb46e088b311761b3c06588b51b8a22bc2408d549b8b0d7461485870b1a2d741f289fa9b7f2a6c45c83710c8a16b46df859b04ce2a6c45c86451056258c40f88751b821b342e088b5019622ec67f88b3186222dc51088af09e6370e23186fb0dfe0f8c3fb4cff92c621d441888010c8a121438d851119fe208a6e0c7390e5a22cc41f88ba9b7f099c54d88b90d3e1a942ad88b50b821b343898739116612146dec511151132b609e85b10b3d2a6e1338737195911ee54d847a9b770ec400f84e500ee12c2340c5530d0215426dcc5f5116d36de2628aa89b6b01f41434db38c9e22da6d8c0db1b0936be15181f1060136b606b80429b5717c4206868a8fdb133c288884d090210d4367887310e221dc3f987fd10c2206451c8a3508ea2aa43768cb5068e02741ba860f0fd9298e349868d081a17c453185329a6b34d46d4c15d002130d61fd8c349b4f0b9410e82549b4b03ac0174da3885e153a532c6cf14ca2aa26d0c6cf1552367e4f689e49b3b196c6cdc0cb1171366634681a30419365e2a180ed167a1a426cac5f102d9364e54689ed1a39364640388710e21363e3688a651559363601887409b17148438580c708f936261b8864f1571361e1db83b100fa021400f85df00193616291802e9b0734746c0c9ed18a535fe3278d2a9afb10ac63f8267002234d26bdc011073935e624787190e2a22ac45c85c318fe2bc4133820300222e1c01746e5868a120c21a855b10461b943fd4d77868a120c21a855b06e216a437287fb1056208c382859a8dcb207c4cd85730dca11426bac3710bf22ae26b9c5c30856123c63f854f04ce004462b839d066628426b8c34506e216a455c4d6f886a120c0b64d6d843a22a26b5c3d7077535a6240850b0a65359e63186e8950f232c4638a871129332e45588a90522332a6b2c0190a0d358e2d485a711d135862ad8d60954f156c5534d618b3616ac2d388a496572cac47784c511f1357e1fd83d30861357650f84b7095a02a41f0850694c330445304d0781620b52682c435090228fc355837506e61edc540408f890210d42d38371068a10540478822997b077c0174ba78d6a2e9a543c603150d30be2d48d048e9b16bc3a64a938daa2a4a5f8c5a917e124c62f98930982b1c5c6174015844a00525f1c71b17c52a162d38cbc8cbf17f4542465d8d6a3052281c65d005a197a27fc4ff0036140a5d3c43d174d296635a8a5899ab1a9c66a4c738d6631ca682c55b1a0d2a4e3908a928adf1acc2b747a98d6a1ea267dc6ad1a09326e3918c9a98df1c5463749318e3a24c2012c225004930ee36a8c3a985f1b546174bc38dae2f0a1d5c3ab19f5356e3568b6c98d71c8c6354cf58aba33d2629c6db18a526a635889a8997b1ab465e4a578daa295a4e4c6d513912a1635a8a84837b1ad40de44c18dc213025bcc40916f128c62b18a309a871b546a1410d8b560432556c6ad155932c62d68c68944315745104c8b8c9e2a7a638c6af1915304e35a8cb086db1b641b64bf78e3231c2570c6b71825217635b8bf686931ad442e43298db62b820cac329069103e60ca80f8997703f465d4d59856a1bfa6abc00702422b426aac4cf086a347a52ec25914b9354e16f813d19a135462888371070a2e4c3eb4c878d62321a6a7c5b90e6e1a526a6c85505012f8e2888a368c9319245f14d4b8d9e27a26a4c7171551351e2ca883e9a8b1b5414b833098d70a446354d438d620a5c3754d0985be33425f8c55b1a111ea612d810f17e21ea455a4d4181fa04b269fc2bb0e0134f610b82508ac3158407985749a77291c3874d3994ce1c2269bc4cf1551298e5318aa89647144421a84cf08ea2c8c5544d3598ae2fd41ce4d338ab61672698c133020130262408c089a5f1ab42fc855d102215d41458103047134b635a88529a57097416f855b0b5604f42ce883312c61edc43a8c750d461c225a4c64316922b8a694c6bf08c5349e38f84bf140227b45544a018e3e14345004d258c2a1bea5a8c35716a1348e00380869a431abc152834189b21bb2193c6af09ae0d0422841eb83d60c9a4dac7f91332)) (q (ReplayFast.packedGroup 6 0xf6c3484d31803600741684387870e0ccc1b245778aee3a3c0178e8d1d2639e46984e938b063a22698ce8d0aee34c4747802f1c0609ec3808abb095a142403e826b05de074c0ec81e100160b5c19d8e931c361c4c7488e1f9c3e245438e88dc9c37388c72085a51d2a171474c890f1226245445d870b0be61ad470d4e9b904215ca74ccb5b1bc21c2c4398871104221842b986eb1d2f235c15088b49d2b3904063870b1d0621cc4108e4e9d27002c35c8e911bda172c1ac801f023a06da748c5c30d220f6c1b14e8d8aee3a3c01781d9129e3a342c181009c2b38544474e8f81b6034c2584e8d9cf200a46988e8d071e001c7018e6d08c93a36014800b000e0d8c00d80871c053a2e24585269cff1ad42bc4e7196b639fc4874aed8d5a2bb2698c577001639c469885831d1200bc04180db095e2aec1d8818306c217a42dd86609d130774743c17d020134c6738857700160b5c19d85a506ce287c1b2801d19de12b406d802f129e05f417785c90b8624c469f8d30926314247098e851c3e243c48988a7122a24c446e4e1f8e2a387a742ce411c463a0c3858873104215cc5ad8e7f922617cc48a4e679c463a0c2bc8e7f103a399c4894e839142242c6458e81948e2d9a73fc579103a26640658c8b122139d647988d111e223d444d86431a5539c673a85bf1ce139f636786db119939ee38587090c8a38da73cc1e103b217a2738c00b06ce287c00d8e709cef1cec3484e139c26243c35988f69ceb002c1b0801b07aa39c67388e7381b6034c2574e71800e021c25a4d2d9ce223344878d2d117539c66f088531cdf231c06588ca9cdb02940434e6b8b4a16e42e08e331c4a39a43588853117e232446288cb06e233fc5184e69916622e44568cff1cbd399e4cc8c8a9ccb393c38b89029cc71c5c4594e61952e244a4eac21913a91ea648888cb121a245445285f9052e1ea272fc8b7196222b272ec43511e9396e2b188f29cb304f444f4e5790a621fa729c435118115de2bb8e1d805a00ac17c4e178ae61ba42dece1711e115de016857718be09fc70e85830b7a388270ecc5f04f61c042bb800b05ae0cec2d285c306c60f5467784ad0a12148c70e81031c8222447298e559c4620845228e4d0d5a15e270ec5c5005a3872729c8730e161c4438b8adc9ca320845228e4d1c9f388c6f08e489c9b242c4728e4b86e228c2724c5791ab622dc08788a29c831b3c36b89129c7f193c4854577805a317c13f85771c6b160c6eec5c11c4115de6ee8c5f04f61c0403e827f04d6001c16b833b0b4a390428484010a4633bc724838f0b920d64232801f1c6a040c08e80c71c7e2d6c3678715141621cc41085771216228409e8a969c9316942e58e331c8e37b61328dec9c6723ac71989149c8f388c5ad86cf1c861c545058873104229146f08573121632c44724e4584ca08e2721cb5b12222434715864f0d5a2ae2720cddd18be09ec03e827f0016001c25683ad06c6007c1c785c908ca38d408e8056818f243c45388bb042e031a71fc911122a229448689070c9e04f438b8dd89c7b38dc71c8e3b8a22242271cc0cb1c3138de28889069c6b00b40db821316aa015a6eec02d001637742df85830b820d841ea8e1c9c67244c4848cff196138c64888e2b0c9e3182717ca9712212b5656a888c9c5b0dc44414e2b86e223a270ec4b504fe38826eec00b067616941b38a1f06ca00741ed83870b92377470e4e29922a244c48788f7121217cc3598573139b27345f14e238ab6158c4854ddd8a46142467782d7096a09fc7138103026634fc7118915121e229c09e8ddc9c472d6c71286cf0e1621cc4108a450aee388a713c02d1c41389638a8717120d388e4858b67114138860a381009c3f1c6446d4e1d99de140c2054e1b939a15ca70cc5111205385e26789029c2b1c8c39088d49c271ab435788f09c2301f405882869c1f0f942f34e0d803e0ec45bd4e0b8bd2185c59e8db599d636d2704c1dd05ed1f761b88435070a1f743f34e07803600741694a618ac62982702c2cb0c5a1bf2701cc5f157612d2700c4e918161bec30d89ab014e02c45e0cc5f096a2aec234422384461dc2036c06d1781326e2fa8c9a90c719742f98862973f0a5c6a18b9f04e537fe37f82c9135537f62338b5d00ad37ee21785589bf3074c34849718812036c4b84df78d261a2c0d7820c8f171e2c3b14df5876e373a6f9c01f06be118a6f8c1ab041d125e11e823b10de125c49e4dbb825224fc2c74c938a4a36ea620c435147d2c7e1f2872d163e0c7c057801f184b06a41404b1f87ca06bc00f80a9050525fe133831b063a081458f44a1898a1282343c6870cf606da49ec2c312fd1f2e25884ad00fa24f20e0c7190d9e0b7c2cb85651925066e15087190d9e1f2c4328873184a0c0c4b78a950336070404d8c40997f1ec43b9856515012cee15e8b3a8a5b1564296854e992b1b7c36e88c293b328744ec86fd197e1bea649c2a10d62096410b870910e621c443c87a70f6221843aa824d049e2a54490829d045a325404f83d1192537be16282390dfa273c0d983e50c6d2a5e3278a97145537b608c82389bd71bfc4ec86fa935b0d2435a855b135937a6008839682ff05fc01746858d0a154a159c2b30562007a6f3c2bd15b5337e3978cde9bcb0dc428c88e09a2f068468b4de382ee0a026f0c6ad0d62) (q (ReplayFast.packedGroup 6 0x22fc01288ac9e1f230401288ae9e0f28e43f787f3133221947838c8b11913c364758f0912293c2e46f88f51e130dc43384f0794ee3c1645c8a7f116d3bde2418a3886bb02cc05a823e861f15dc2c1830b061e137c1ae846109d20bcc1838e6a9cbf397c45c4ef5922623ac6588914861f15dc2c1830b07c21452186c30d061e155a778c10100191c0e10e874c8aef15dc1858ef1094a1c0c06d82f89de315dc1858ef51dee118466a834f1e0a00ac01480d701a63bc45fe8efc9e0b39e417c477d851a1df2781c297052222aa77ec0430019248e46389af11ad15de185857709be3b244914df983c237e2491c30b0aee3354274846109be0f8425c82d706761694781834f0b8617247128efd05e6098c49e8923048204740064efd9d823bf2781c30b1deb0f843cb8ef506c53c0677f89090e3e237277fc7190e2e235277ecb7710a6232446388cd0bf22d3a09bc737026d34b67128d2c98d71ab4445477d919a242446e89150efa229a3e4ce7116ee3854374897110ca1f244108573118e235c4868c6b114125c6738897093e300ac0698abb096d15de1858a1f142200242bb89f109c612dc764c0db1d9127c618583e106d20cec77e850916ee384c25c82d70b4a170c7118eff122a27c45ed4eff9c4639c45bb8e1305ae2d3c38a88cb121a397410e83ec9dfb0c2c77bca1f14223bd60048ecb8aee12da5a7ce230dd2219442f8821133215cc71f870892e3207c43086e917b515de05480d3010d0c2e2bb830b169e3b2c73c897106ae3a3c77f8ef892e33b2c2df8ef706163b744b84eef99d608fa765cef51d1e2d3c77b8ecb1d420c2c2bb8eef1df93bfe750800c9dfb1e5c4b84efb914a236c64388b89df325640064ef78aee0c2c5a789591a32003277ac30b143e12b44b8c9710bcd3bc62e18660969f3a3c1858e790aee3bc473c8b4e9de7036c778cb79005d2d3e5a7802e9d5f3b7475783609ddf0d3c0064eed895a12c43cb8e6d071e1192765ce7906150c2639c83089d5f00746e7470383c2179a185c5770e060c2c7578701057a0afc00f83d506aa3ae2757c5770e06160c1858eaf1d960b5c2d285b90b8216fc720802f1db2148c2848e251cf63acc719887310822914775cad51db53ba65238c8a9db3256476684ac9d5f00b40ec81d31576343425a800d04f601f41aa8ed89d4300bc2008d0c86170bcc75086fb06161c02750cecb1d5e3a82773c48b1cd53a865bb82f31d961c0c2c182d70b4a0be40168abb0b7217042df84b51cda0c1c7504ee592262d9c4534ee38dda133c4798b2d11e93a867708ee315632ac438a88cd122623dc4538ea111752ac648888cb114a22e471582190ac6193c12d8ab09d4308647504ee39dc22ddc7514ee19dc223dc35b88ba9dc31ac435788ae9d473a8c10b80251192394c44a874d11953a8e45c88a9116e22bc7518892973f08645cf4cf399e6225276fc8cd004a22ea76ec3d5066a0d8276dc907120a3ac444f4ed9836e007a76bc04f00853b565238a309da7233c65888da9d9700ac55d8e729cab322c46c47038aee1c0c7478ecb1c06021413d807d0e023b342568e5505de3614767c50906761694293800d08120ff41a78353003e1ae409b8e330b96391c75ec1231c8939563818ecb0aee380c0428ecd095a142413d870100fa09fc74782d706760bdc0e9800d069e0d4c00f81b7020639042d28ecf1122395438c88731d793b4632787109d9f1c2c4398e5511213b3619a800c9d971c0c7478eaf85f23abc765848b08ca39b47014ecb9d1e3b2617c8ec7805a149a762c8531d8337847604d898bf23622761ca490e212ae61b88ab89d83243c35a88ba9d7f014c0064ebd8e223aee32788d89d5f00b455d84ac9d33193c4894b5b96b6388c74c888b0d5a15cc75d881d119e3abc46c4ebb96b6388c3568573103a1d444c388671d3a34745678cb1117d3a665ad89111196243446d8aed0d5a3a62756c38b07b610b2381ca1f0e063ab4380827b09693ad621a8a9c9d6726643fc870b0d42222436b8ddb11cd3ab67568a1f1ce60b5c19d85a51c823acc75a8509005e148c7128e169d7312d475bc08500193ad650f84ac9d6715dc3818ead1c82384c1358a1f1ce63a5416b833b0b4a170c2e28369005e00742568523081204b428486b90d2208345aa80c71ca221cc3858e9f8e2e3a7c4774eb1827a146a756c70304d6287c16b81e105de074c25a84ad04f61c0474a833b0b4a3ab42e185c912613ab670985091d5a387c2d285cb1c46390470d870b1c8a21cc08188211caa2f6a757c98719613ab635c86908e071c0c50f8e7305f13aae48789130aba38a2754c37118813a7e38b88e30dca240a381ce95143e00b401484b5095a2a941c78e9f05e6149c399870306130c242ac4ea78db61b5c4644e9f8052287c2bb84b51cda2a941c784ad0a12078474a82d7067616947098e9f16ee0bcc2e48e850e2638942ac830901da021c0048367003a32dc3d488cd121e244c47b8915114e22ec10e8d79886a16d23d4c7150f5235e2736c0411cd93a9648a88dd0e4e24225bbcb77119a1b7c4894ea3843a3a8621a874c9d3f00a42e18aa49c4b389448a871b1211385e7118e130e1621cc438882110c22f6c5ad8e1697b7243c4898bdb12293a765ad86ea9d331d3c68e4aa586ca0da40048aa49d2b0e2c1ed83689d1b) (ReplayFast.packedGroup 6 0x2a1e54388a89f1f239c75888989d4b210c334499d97aa22fc46688c5118226744654e159c2a3a923bec77d11b93e3648a84cf120d3e2e26788909b0336044d74f898d9e1bb27c3c9af13da2a327c2c64515193e0e36786ed1e0622a45fb88bc959304f45644acb8dda3c0c46288a9159622f2548c91512122a444754f819e063d7c4544f7f96ee3bd47bec6ed0dd22b3c2fa88cb135e236a7bdc6db18a62e0c3834e859dca291c7424f79917e0b6c4674f779226241465088f29eeb1c2c32789f09ee717d43344f69978a3da44644f719196009445c4f6f9192009445b4db99b7222e27b6c8cd118a133c4604f6b9e921c1a7b4ca37119528be5178a8d119a3d9e41f88c4993b0ed464e4f5182ea325e0fd81b682ff05fc64b40c1876a0302794cf291cd90a5614a880c9d5f3b741b08eaf0bce17b47a6801b000e3d4401586609ecb3bc42928f2909613bc61da85230959325e2f48cbd1de1285e2928c96870b239c50b837107093d8e4ee88e284eb1d3443d41c584ea09cc0e281709ec301dc00f499d882a0dc4650899d07093d7e15088bc8ca3029c3284f5d91de376c46f4cb9816232e27adcf4d005d044e3c581129eb305047abc06118a93d5616c88d09ea714947a14f51810e05fc20484b29e9f23c479ccf3911ed3cc67a683b11e6a17a40ba8f309e9b179c0ed85ec9e9724944634f498c8a2f144654f4782ea3d1c0064d9d9176367445a4f478286040208bc11702013ca601486611e513cae25683b508ca3bb479580290cc13d16040800c8c07180c6a14f438966154406680869e83048c11c4f3f8196236a79ec1ff06353cee6a188b29e73032c47a430b8ae616f206ac30b1c0603542324d858a4a361279bc2df11793cd60bf85e89e6705e42f64f2980ee0204794801e945f235473e8a2e9e63007c797c05100193cb625680d509693cae258891700823ca65fe800c9adb085c6b64f27920a27c44e140d581aa39b2792ca470e213c8e17288cc96db0b945b64f19871e0e2c2a74e85919a244c327892496db231c5b688c8985b231c16d88d6969f1e5c1b183e109592ac646682db11b927c646482db11b1248e2748a108d0f2bec18f453789be2842185c4ad1dda00ac55d42f392461bb45568ace84ff0cec2d282d706160f841798537066a0ccc58189f10d0e160c1a883570b7217042818ab100322d3c01782f716260ac42838e410a4612dc205827f081a06dc0f28c2d1c373c644474c2d83da1c24523870910ea211c33688e914be24425a7c4b905ae0bbc78d828b04f633ac15e84b71dc2390470f8509112230b43764ab185ae252c00f8e4100fa02cc27284b71dde38942848ee10e1621cc3f98a451db63b945d78ca111091a1e1798537160627c419983350016002418583e109720cec74284df09d611842748cd5069e1a1c2198ab1005e0bdc15885031d9e102a558ce411c4a39c416b85a50b962ac40918ec1169e38ca558c2ef04d60b5c7778f1b1c3609ec28484b68d0f0bcc29b830b1d0a335423084df160627c400585c515620bdc1588687025e3c7e131823a8d0f0c2c7428cd505e614dc58189f1066a0ccc26f8ab105ee0ac427484eb00160024767868695631ae45584e8585e614dc58189f106660cd418583e106760da474a85c30b92169474280190a0612e416b8e931c26141c78f8e1f05de00bc790c52308153c7e7208e711c462d3c4b8882b1dc93a4e15e86b90df93a1616b894b003e384c03e84e5096e38942848e848a6f0bcc18583e11e3a14dc78f85831d26145278fc53706160f8478e82f306ce3a4e2bb8cd48a6f0c2c1f08f1d05e612e416b85a51e3e160c2e085bf0a2a137c23084e919aa27c47778e411c4a3a4c17b82b10a6e12a4734828702ee39ec006887310ee010c3d88a451032017c76d8217049e096c44c88a50a22293a29bc5a505ae170427486c10d72335417b82b109be389472085bf086612e41bc8e331cd21ac47908509094e0a1c0bb81a3001a0c8c02180df00be39ec759887310be204c3d88a451db6085c29b8255142e04f453f88a49e43140c7834e9385e60c2c1f08f1f0b06145426f8e929e3f0c2c1f08f1d05e612e419d85a506ce0d8c26f846109d2172478f8ceb0d8208ea78fce251ce209ac16b8ec11c822d3c0634f1d8b72170c1b14f1b83b2074c0db4f178bea236a343c4b704fe09ec0db86890d0d2c0e19a85ed1cf2246413f84b701b62c0a786c5730ea2207c43388430cd2245455689109e1305ec2f646878d0e06dc6fc86771e0f102c0174ef38a22241276fc2f713e3036c4f84e93805a00a4749852714fa0032558c02d1d5a37e22bbce7902f617a42f6830f876a1982183c0d7005d0bce18583e105ae15dc2c1830f1cf22ac42dc85c10b7e145426f846109d23894179830710fe214c76586b11e193b2e45c8f0911592ac60058ef315613b2625285e708121982665cccb11752ac600483b71d950c3e2bb858306160f8425c82d70676169478380db061e0d441ab8ea70b721704764852309ca138c017801f03b2074c0db8f171dbe3b845584f198e2a224278bc93d05e528363968a0c94a3294478acf15120e1c7446a4f158e361c7c46d4a518e1621dc40c8885111e29444298f138d6e21f2528c8c514a222fa788c4e5003d3c1e185830f00120cd47654edf9dc23b7c7878f070906))))) (q (q (q (ReplayFast.packedGroup 6 0x17b274dc85f13323a460f687069a2712b425883d51a253a0e16f88d8961b28dc3218b0c9c2b05dc0804dbd870a21ca5bfc2170e992c2647389111b7a24120acc15903c52bfe4d4893a95c73e3447a46d183060a221c3c49704fe0e1c36883e108c23354379cceb16123bba368c6bf070e1194029800d0676125c1c38d3f0da22b8c13f84650de62d3c284879719de385402a8b7f06c600746238527005a102457f4e4791ae0b7c7414aff8b8a1ae43608e9115fe083270ace411c4616947388e2503da1c1c74d88908de7014c02a86f295c70e1c24585d300a6015413f84970da21bcc3cb8363169e311c1ed8523001a00bc0be8281055e3a8a379c35919d6007c6f1800c8da3160c1af86c119d90e1e1c38a110b7e284a1c3c49704fe391c6868d3f067616947cc836706ca3a541c38e13003600742e185c91f3e00346778fa105160abc7118e711c26385436885730ea2207c43388430de6229c48a891311ba19045714fa1850203f468d46f390221bcc752c889099e23ca368ce151c4639c4709890f121a228446b890b0b7a1b4432081f312e23a927cfcd0d1a7e3e6c0068cef1c4639042818f21005e05f4140828b055e085470f81ed03c604d42ce8d9d1056218474e474f9ab61d3c4084f9d913623446bf88f29f37020c29284ae9f33125c13f8e471a1a160c3608ad09f2f07b47208f0b0e121abc4398a451de9146e522851a9f2321cc5228a2a9dcf236447388a306e209747734e879d0e00ba7c7c2af1a353d4e677800c9e87179c7a686609c8f0f5450f8ceb0b060a041418eef010a245c0bb8ecc892f100424b89230fb5218e6168e828f53214c7b78f71118e225445488bd0c86218a24bc4970802391c3d44b63805a2d8a723c5c30f2e391c78e4f2b8e2e222250bcf01142e3b6e517864f1e4d1ea624b84010f521e5c1b18e4787c23b6a71cce331c8638e47234edb8d7e1f2274dc88b10e61ab474d47c99e5a11923d4c5c90f52100469684970f9211845438cd49b3b243c48a88a711ba332e3228d2a950f1b043be81b104751f261c7849708ca1f247ca4a179d0a21cc4108a4519e622346ad8e668f93125c1ac838f08ca015400f80530f521004795800d16ca2ff23d4c4970916174c20085370f52170c3e447a9892e122c2e984010a6e1ea43e4c7971e591ea624b848b0ba6100429b827f067616941c585c906b23b6c5438739142e3c642ac85090a4603b4017801f00ae07ec00381451cfa1f2466585030f51332e3e48d6d02ea078c31f8d9d1f26243c4538f230ab6043c12d871114b221c2543c401092e122c2e985371f2a10042e48edb1cfa387c24b8359091614dc795850916d63d4443987b119962a1a76dc49706b2122c2e9827f00aa007c76d8263127a1ce418d81ab04713b6e24b848b0ba60154200853707163a8e35c852c892f125c20083650b92170c700ce1b0f933d447758a868f531ea4448449788020d942e485c306ce28442d284970676287c3e482631c4a3804796823a9ccf0b947414e019cfa384c1458a691ce23a140f686eb1a63219442f8a451332249467947c9803a34c47128e131f22040c09680fd0bda388c7428e670f920b947b6449788020d942e485c3071e0d9c00d8a1f1d2a284413f8e010b92098c39c8f191e5a12d424b800716dd38065088a1f06ce007400d8d31042a3e4409680fd01f6001c2f68f531e86140c29181e3005d10062008ea30d723802751c4010b7e284c3edc6b90df50e163ed8a451db60e145188e2b148a0dc47c744018b8216e42c18ea30802118426f8e250efa3d967988f5094df29bc53f4f519ada233448a88a711763c8c09e8645124a096c5254f3190fe3bae1fa887c9dcf0b7c4164c9b9c4a3baa3bec6c104791006751835f0b7e17042dc858308021df464d8ee71f2a119264dcc9b08fe122c43f8e2510a61a5c34d8f31121223ac6de89149e63214c34d869707ea22b445c8dbd1165326e2328e1b19353ca652988929937327479484b10a12326c43f888f10a61a5c34d8f5112123cc44754f5190fe214c34d8697111e1ac445688b31e6312145444c9b993a3ca42588509008a10bc39c8f650ab203b400f802f1e623d4431f828b112235b4367870710e61e9c43e86b107ea08b412d88948efb1004751835f0b8216e42d28e1f0efa2ddc7428c9b07ea3c0c45c8893175a22aa7cacf2d1c062aec0158e6c9dcf16fc7734c9b912a232c45488bd1192191464d4eaf8d6221f23bece1f1d5e122c3be4eaf9c3e35b464e84651e5212c42848eaf122a229c46e813d04ba39f45264eaf8d9e2dac43987b110fe332e1fa8893159222aa3becccb10fe0fd43be44019d460d7c2c1840104c624f411c44019d4616e42008a69188e3e52534cf4d193a29a2200c5830b7216fc751835f0b8216947578abb005610041fd8f9708be1b2c11e4f979c3e119402a80ef0aa23bae71981ed1dd628ba7cace031cda1afc2324eaf876a10bc35f86b90d82119411c80551e520b4429684b1034e2d942f44ea38b7e16e42c1851514263abc7514f938e2a223a775c87310ea29144238eea9d472ddc2df8edd142617042dc85830b4a3e4c7ca8ee1095a142475188911f2e1c5472e4f979122221438a88e9090638c27cac5bf1dba160c1318f2d04793e4e5bb85c10b72387c6988f911dc23a8a7c8cf2d047d) (ReplayFast.packedGroup 6 0x2d6a0acc24702b238941c24b0f9da623621c2c38502b2015c19a8c47048e05fc13f8ec7066a12d403e850900160cec2d28b0f1b7a384c75e85c906d22f6c00e8b149d7b142419a84b500fa2c3c6de833b0b4a24c26dec5c106152c3e19d85a506ae0d3c1a9801f1c72172c6758ebc869b3d6c005812f0b960d3477c438582b2015c19a8c47048e05fc13f8dbd1d8e1424005833b0b4a0c2c2e485c106d238e400e82af161d0c2e720833b0b4a3a444398871104229144308ee5070a39c47098e2306162aa21c2c5a506760d445ea83849b7b056402b8335096a01f4623817f001600241ab835305663b3a0acc2471c360562580c2af04c63dd20acc057066a311c291802f02fe09fc72084b500fa091c284833b0b4a2c040ac8dbd0b9217047388e131c463a444398e9f904229142b98e4c9b7b0cd46238523005e12d403e833b0b4a325c498c9311c8e36740658672992f002c1aa8503028a007c0b981e303f306b41404159867616941ab834f06a6007c2e581f90a0605641458ceb1b792c06284833b0b4a1ce474f8f5b1c26325c13381ff16022f6a64bce9f192d3dd614081cf0635325e7ad800b0012325c1578f8f050206940964c979eb6384c284800b025e3d6c19d85a50b962f6c1a6828b192d3d6e2c183551df30acc64bcc97003d3a7e1a98e8d02e6007a123c057066a091c2e185b900123a7c35f8057066a05fc12385b901a93ad642988cc95632ddc5588e5110e63a2a74fc36900362dbc25a4e4991921d3c4634ddd9d82395a325c65116dd091e12387290df5091e1238ddd1e0217142dc80570016170c3258369003a04b45aa8ddd048e0cec2d28e1304d6142474f80c69bbb16e42e1864b06d2007402b8335188e091c72485c50a4e00b435c8ddc9c93091c2e185b900ae0cd40bf864b0b8a002c1b4801d025a0cec2d28b551c8209ac28480c717aa384c7118e5110e61c1c71f8e49104a1d4c3278f768c97015c19a84b500fa0d4c00f8c4702fe091c13f833b0c963c0413585c50b8616e428485a50a4e399467586b90502068c6894e659c82031c728887316871c1c3278ae28c97007c39b82b304121b0418d42478e6a1bec02b82470c952ac648988eb1562193c7928a5e8c970cd429285c30b72192c552caa50969192e24587c8848f015c19a85250a4600bc7a6827f0b8a170c2dc850900160cec2d284b500fa3ad45a1864b06d2007409682471c26388c3728d89922623ac73288f68dcb1c6446b88d10dca233a123c54304d6390439a850904062d54348863f1c26388c0638e5110e61c4477c888b1c92362440e87f9048e3c6624188829df3384c711888b1c9220743b884351b1336244794e9b91ca3aa4478464b8e6a192c1a98e9a9d6b015c2928523005e0cd425a807d04fe3d342dc85c50b861424005833b0b4a2d0c2a18eb506d200740968ef901dd091e1238bfa9df3390439a820316aa1a4431f870710e639444484eb586a6007c0b98e9b81de3a36159828096870cd425a807d0a4a148c01787350b722d0c74a86bf0ab12d0e39a85c50016122c1a98559003e0514344867516851a1634285509ccb193c7324e8b9eea1c1a732c37109063ad2730c8af021e226a51bc70b15c628dc3394c9782e6325a6c4c8f71b12237a71ac435104505660b98159036d3776017820d1a25192e0e7864a9a270ff4204869095c7279446c464b82e6076c746801e8a3b29144ee417f988e32747ad4057892e05fc38986fb00ae25642568d1307aa3c74712851d1e323b6455d879702ee00b471a451d892e0f5478e827f1c3e00341588b0480af05fc38986fb1c36125c19d838702fe1c4c37d864b17d6343400684b500fa311c2d285b90b86171478e8365003a04cc02b826b02fa00bc29180c71cca20744c384cb8e2e09f64828e59145505fe24b838702fe132c28e8959095a12c476c8d13157609f40d8802d1bba2d3c50f838f15c514763ed851c9c5323944868e4d19fe240a713c8e7120a24440f68cff13b92b8e66684648a3b125c265817f17d612d41c3828b1df209f4284833b0b4a2b8c28e8dbd9d822f6e7208e2303da1c1c43988711042218474e8bda8a3b3904284828b0b4a160c08081351c5e36f46f186b1111a14745964de39c8239826deca97116d35d67208e2f03da282c7c88ee695c705fc24b838709963be45f584b504fa01f46238d0d0b72170c2e28f1d06ca007409980579c4e015c7458464899705fc24b838704fe1c042658ed91bc6344a265cbeb096a01f46238509067616947208d751df20a040bb817d003e00bc2918dbd1d8239c471c8e230b920d647148e9b0dd216f45718e49099620726dec01f1c820cec2d285c10b7e0d7c5ea81ed1b7a1c1a77ccbeb1d7135d6284826b067616942dc85c30b8a0d9406386bf08ca01147608ef9116a22b445b8db31ae93be67208ec11ca23be44398b0711453be67118e5110e61c1c71f864f021e239c1b8898882ff125c77c8f9912b212b425887cb010606c41da817f00193e6677c849704fe3e6432582bf057a007c1ea8eb88c973be413f84971f323ae4325827f092e0e1c1ea84ab143e1e5c159838f08ca02c4572464b84fe125c1c385bf1d463b741ea84ab05120acc0bd86bf15ca02c43254ef9892e09fc5828ef904fe125c5828eb909560a0a7ccccef09561b42751c4b504fa)) (q (ReplayFast.packedGroup 6 0xa0c14381d9030d084e0d882d4831b098c437412f805e020c25b405784260c2c097838700ae0f840c6836906ce17245048a1f096e138c277800914a20904043802b1e861a12120c05704263a4c4a5421384260e1c02b83e1031a0da42e48a091c260d9c004838f1d2a287c09784b90b4a357425b84e5010e00ac0668f430aae3a9c38987391d0a07b469882f284270e1c02b83e1031a0da42e48a091c260d9c74a8a1f17de04bc25c827f067616946ae84b709ca020c00f8f090a06102c017817304261ce4580834c8427140c7388e411c46387c4b881ed1056210c2ce813503c6079478686691219063602b8b6f09c60e1c552840106a204bc2778335096e0f84504830b0b82002404380290426002c015894b0b0612e45288f43031a06dc6288e6903da090472b86b70a2223ba5b7c05707c204bc1c38aa508020cd41a88a090b82002425c827f0b4a12dc0548087003e141c01580cd1e862dbc39c82fd0d960c740d6832096df3a9c70f8e8516de3df47cb86af17b70b944604b6f83da219442f8a4513322c3c5468cf296b71afc35c82fc954b16e42c18387025e015c1f0827f0b7e145476e8009066612dc0548083003e3c245658aa5057a1ae46054aa58152140c25c85a50a0e3b8455282b31df200bc205840d0a961df444781e511221c545ad81ed0cd92d6e4218861162b29fc4464acb99d6346a552cee10972224470f8e411232297e432885f148a26645878a1783da27ca48cc6ed0dd23c1433b82a11e2d1a1e09e889a8cef22dc5fb88d88a37108c7904497824608f21c3c12f00ae0e1c26f867714a213a427584b90676169428d849700120cd41a784b7010e00ac7a18e231c8238cc7218cfb1c51146e02b83e1070e137c33b8a5109d2335423084b904fe0cec2d286f31d82297c7118e4112e221c471e8e90870f015c26f867714a213a466a84eb025e0f8425c827f0b4a160c2e085bf06ae10cc24b8387133a140c7208a8b010a12a404183791c6639a4343840b0d62003477c81731d0e0a0409a828b1aea1bb40f68e3710ca146c77346878a060de47834677825e015c1f085b91e3a00242e185c50f2e137c2748cd508c213ac25c827f0676169425b86771c821a1c043802b00523ab43318137142d1a1e13586871e021bcc72380c71ca239944328511155a2412343c73704120acc34346778b72170c3cb812f096e015c1f085c51e3a137c2748cd508c212e413f8919126a3d34784863f0cb219dc0d381a5005e03343be823f15492ac62ad89dc954b3c047608eb50d9e2b2c4f68a2e94bf33544cecf0909522a2a123c5f911ad04be02b83e1133a2824097827f14a2297c1b483670b92091a52fc12f00ae0f844ce8a0914a209fc2c185c1048e1452528ce2506163c52123c00b0e26129427184e50a4614ec6c28e1f003e3d0c2818246941316e42e18368933b015c26f84e919aa04bc38984a504fe3c047128b630412344c7568527026e0344331831f1263069c2f647db9e2622123d4c8f511721adc7b84285914a04f4717426d85660a12120c5bf17aa1694120826d1106297c4188819149e222223dca5f06e211ea136c8e7120a29d44794241922239747158c60825f04bc02b84a707c209fc120894b09c613a45b1826d06d217247648a8b06161a1634286b913091a163d48539957e22bc35988b486171cb4504426d80ae0904271894b04da002c5b184e9025e14241f084b90b0617042df8ec903da0c2c753818d0e0e21cc5228a0d042606dc6288ea70b4a07b4528888d14be3de2185c0570482252c253827f1515090609780570a120f84120853916c61a141b383690b923b24185477d863e1b1c18c46858a72015c66a826d069e09040978509097216945b286851c4638cc71381ed1b1e38a2136c057094e09fc136468580ae129448c85eb02f6125a29cc241025e015c252850909720cec2d284df1b0a384c7a68e231c823a444b88870848304bc02b84a50a120f842e085bf04822d942f3853906160d8229cc057094e09fc1ab8cd504db2a2c24b42418b7e17040978057094a14241f084b904fe169426f84e50a46149429c853b06c2007c7a1802f001639042818e9110e621c452288611dea09041238f7f1f2e1abc7aa8cf2848f07ec18f8145034e078a120c5c1192d04be02b85b907c2170c1b484df09d233542308f1d00161714253850904fe0cec2d28b6304822a2c0c68a87156204bc7608853041206dc75a828b1c91090602b85b907c2170c1b484df09d2335423085c51e3a24d40bd81a50efa377206ac8bf11322b24467405780ae0cd43ed80d509590566245868481ab05641238057066a05fc13f8241005a00a406a8526842b016443740d581aa090419a80090676085474a8aa50b9226742d284b504da24c2552c02915492ba67118e9e842b090419a800b00120d441aa8214933b267470f4215805a10bc2e0899d0a0612d45b78019031608540a281e2933b09b425a438584c608e2136c73916de192c05186cb0ab103561208029005a149c1ab848b01a909065bb8509067616946c28e2504820e147558e13061617245ea8e2303da3a447218bdb133a389c70b887104da09bc3b08ae91d350e162e0830b9c4a0c2a120cd85066a00241ab834f1c4a2ddc19d85a5096a311c79680d516de330436286cb0ca238e471982410206) (ReplayFast.packedGroup 6 0x16942e18b7709ba16e42e282511c46028432784711e0228bc28e88728143238c7be8717014111c632785a50b8616e42e284dd04a2388c3568b7713e22b3c38b889f1ec620cc4b187b710ea04f4172821d1b4e11c43884acf8c9e3b141318ead10562ac24f8c9dd12c621d47b34251918e240c38b8e66833b16e42e18f0117e2384c2d2825110be2664616819d11ce3de4645419d9ab62324567890513e20672616c90b185a322a6adc3450bf2356c3a8886703322222727c5111099137626e84df0916153c231867d00ad115e4cd845714712fc670988f711a2230447988f11fe22fc226ec5b90b8a170c2d284dc97e317e438c8d9296db0d14727415989be268c245815917e2119226ece131c462ddc64f8ff71a063c8c4ee882b12c6207c5b68bdb086a0d147fd876888af137422b4c9f9c462ddc7098ff71a0627747fe882b119a327c47b4d039132239c46f88bf086a340c5b34ffd93ba20ac41989630f6e21d438487111ff210d46bb88071ff708744634ff991821a1c10e825508e311c43b44ff79fe23fcc749864f086a0dc47f588a29feb388c68589dc9fe7193c4734ff18c9e23ca7f7c8cd11d6229c7ed88dc9fdb18bc27686fa89bb027c26e4feb843a21466088cac808f018402388509fd3236c56488a49fcf236456488a29d6b00ac00483b3010e12da560cb31096206c456043cd879a3ad27f2c55b11693306203840319813f8e20084b09927100464984ac887310e42f44fe1876a215a7efc37512c30dcc4b042d1928a069c1684c9f843a327a776ce5d1fad383e1d88e0e88a73bb42294b9f8daa2e7a7eec3e509593f6e1b88fd9959225946564bf1819a39b23dcc8c10d0e2e2214cc6d50531114e2588e6d08d110e665d858e84472cf41c7419d8ab61b5426786ed10ca20840ce885f0f721fcc243834513062fc422884530c1e1aa421c827304e2024407a8222987b0a4436a88610f76347413885f118793e7e36f8f9e9faf08744034fd580c631527e9c8e51c6a23c27e8c8df115a10d47cf4fcf917e394c4114ea59562237a128cb7705e63db42de8ea50bf23474468825111a932667818c9882ff0edc0bf4971803225c27e6c8d5135e23127e5c0bd17f53f260bd8fb9126a00327e3c4e90dfe1bec15d8c5107c60f647e2cf2d08d13f0e49484ef1f83252437f4fbf886a2ee27dec46508c63eee6228e029abf357c21883ff0bcd3ee60bd8d149f6f252c37a820506352bf60eb8afc97731b6c5dc8ba98db62ea27dac6db05b60a3410c8ca6906b01f441a8db484c309841628f4112953ece022882e9b8f371c66d4fb185de00ba7d7ccd508c53eb6065890689bb005c40784dc9f0b245446e8f8511993eae05580ad04753ea627084250a9d2f8655b86fa84471d7c5f082230e813e9e30b8cee9f4b04b407e8f0c9f471cbc5194f1d9e3a00bc00681811a293c4e33e8f131379112e10b86d70ab6043c12d8b67089620aa7d0c1d905053e7e10c87709f330eb47cc83e69b2f080c32d8d969f3319bc2054f9782e60a025e0c4e9143a349437d89bd156e029c5e04de98a7e37a27c8c2b305de0c7a225c81f0f4a112c4034f8f91ce2c1e36b8b069eff231410c88b29efb144447140a191ce193c38380a11da93dde4548c5311553dc61598d369eb7082c130873b127a0c6a75ec4291d793bce30c8ef29e6b0f8c31d4f21856e3d0278ec38f1e3a00ba6fac00b1be93c7632d8f349e2f10043e54f13815a1552677c3b119dd3c46059801e9b5b247c6d6802e9e1b36d41d885ec9e0f0edc1c78685025d3be603e84b69b6b36d400f4eb388523aca779c2b7040e05ec09181b69dcf314437f4ed399de2c141d882b2865f1b3c432819b05c20cba767c65506ea166a3f4ccd50f9510666758d36879714d429980bf0ed61fa420c8347079615ca763cc510e012f264e98bc90e153af630b80571d650a8e30782a3163504ee09d86571a653ad61e885729087007c07688429d67185c1d88d4189c20f9a1a0c2a906810e1e244838694ab169419d8a5500ad32960d28d40865f3484652419d868e18342b940a18dae1c1c438876110c221cc4108d8f15da356c4088973079a067405083ef065e1f0a756c81f10c234ba755c0cd1d3f028c0774dbb803a36ea749c64f1191399602984689c933924094894b166139260d8861b024231441d88dce9c7b252c3804e39924a232a717c5250961385e41c88749bbb0edc5288d19096e02a462e426f90c21d841378b2c870316041c04dbd99f633543b2497180aa25c2653c7bd10e609c43848169194d2fce791895285330a5c10c827084df0a6414d826f17e62f222bfc57f00ad35d66b28dc90d9e23743228dd49acb1c2c38386450ce534c61588c249a2721cc4388a4510c23bd458789211cbd33ee66a84b099830ce40064c9791be133c4714c6186e223aa4cec1b10aee26745984bef857a252a5b7c9991d66322c7794b179a7e04a44a54aa599d60a0a528c3b70672179c2038f42943f33bc0c18101076a17a40ef8660941327bc384497199aa11a21d7c4b1095a01f41d7801e923f02144ac8a8b050612dc66a8401016a0f5c283484388020e423cfc91f00190e462aa83910aa51a1632d81810bd1160e73c8b1688031384788438f876a19642f3438789be118a0fbc76b0f3e07da1a6c64f153909fe00e8d648483))) (q (q (ReplayFast.packedGroup 6 0x1374431ce190db6087409e876584ba293226ec13d15921ecc4b18ae688a7235c44b8b8305ca144409e8dd88717232c47a890d0db61acc2ad84dc870f1ca4702894b1bd509160c88899055a228a0acc853115101be03788908143028443f871507e9028645487151dd501be0ac80a1048a01ba156c5630199091643e888f0e2a17041fa887e819b30444ee406f82b2028412285c900de34b426f8387071631b44d180cd08a509463b284b0848b01bc0508ec102b2091448a890f11d6156c1b8881b105633fc40f890914aa1f5a122c06f02b216941228251121a239470c8353120620fc67f88730ffa2f4a128c159072d091626f87d708a61e5c62340eb934e0d22037c0eb0b92028476081590b4a124c128852b055a35b42d2888f1cde1b3c06588f111ca0d4c21a82e509061c541b88f4b10e601bc122484391ea24346b788e88fb3245448788eb08e2106a287c0cb07ea22d224bc1dd029111c63228914872f032c44743538c8a2432187c73906350ab648a890f11ee23ac322841a84df0f9431e425184a2243c28788f681d7056470080a181d602842bf87d70b8216fc0ac85a504de0ab41318c9a855b02842bf80eb0d7e36ec7d740a1872e09942e480eb02b216941568b770c66015c3eb8e251c46124c7148e271c6607b423880a0855b09942e48159061e1e5c5a78057095a0d4c31e846105590c3e2e4826502b225c43ec8497001a04646f686bf08c6139c66a893d127e3d1c799830f05a1125e7328053092e33523ecc8591d6a0dea1cbc0eb02b2172c24685a5072e18cc02b89710fae118c71284e719aa1f64131893d0d7208e40d5831b0646033c07847d990c607b46ce80cb0c910e5e0ac85cb072e015c1ac863d03661b0449f439782b2172c24687d708c6119c00884e719aa014c36087d9047224fc0d38d5f14a217b41cb83b506f91f660d9811d14a200323ebc4df0e07122c231444f889e2302324c911114a3a0471c4605927a3eac18e40eb912219245bb80eb0b8216fc0ac85a503da1f5c38a86050e06239c2b18d028e071c0c43f43fb8b7e1b0435c86bf1b76100425683d38a9e0fec1e9842e8e0707b43eb87d90e0622323ecc5f511191f5e465891111ea158c35785bc8e071c542b18cb11056258c430876110ea2cb461585d68c9303ac0ac826e8c0b1abc5ed8f0a84df15fc3608ddd1b760e042c781211b9e0ed41d8826f003e00a4006804f00f611e6034804288af3df464b8a6484df198421c419d97aa232c72e88e9120e0b9428e40eb9c26067407588f7086a243c0ac8915119a14ac2d284931cfa191420d88eb0b92229c13787031225106e21a834509062ac455c882b0c0e181422b426f82b2172c3248e1f1b3903ae70981590b4a106c5bb8e231cde03ac48688f1121638fc38a843508f217244728e4d09060dc4415806f14c209bc53944798b4a399a075c41b02b2169407585c901963ce447483451c8503ae0ac8e6f0836388c5bb819d1c26172c3eb848f0e72098c7d48843127a0064543823903560c6c1918e1d01d6016473680091349106e20d888a848b1ff45228cbf08f209142d0441b8fb217242ad819d0a56384c0ac85a50d9e39bc4f88e1f019623d472e88e91c560d142418c0f1dda08743fd882b10e20fb43ee8ab11b16183420d8657125927c60ac87d90b92067470985a50196156c47a8e5d11d2120c51789bf87621384256406580ca1ba23ecc19d02b2172c3248e6f0d9e156c70987d781961372324c48f0e72098c7d48843127a08e40d281b3035617a42f6831b064607841da8da48a1f242424084350ab62454475834506e210540478a91155e143c28987d90fae207c4c389830ae62ac40cf8648833b067444845bd914a3bb45da44dd914a3bb446d87af1591113e47a889b137e23420cec159033a39ba128ce2517aa0944472890d11e2240c2de8e1914e9094679c80cb1f1a23a471b884c833b38947098251033a27c2128ce251c260bec0ce890d11e2240c2de8e190c8a12045e28a650eae21cc43b860b05361ff440c8fca833b389479c80cb120e38dc26e4159912216e4445819d02b23cac2e1888310fe06740ac85c510f6156c1b88251111106762dc8e13033a2b1c2e182f3910635dc442419d8b72222c43f85b90b8a067417985c31cfa384c227855b159e237c06a84351fae1eba567c87b06e2156c7ec8880889f113c43f4a2f84c624f44cf444f8ab6170c75e85c50b4a28bc567889911be3f44456881d10be1e8c10c8297021e29dc118844f1cfd2b3e2ad85c50b4a221421a887d10f608640878771103a260a517c263127a220c5178483110928be2ad8371145e064421a8bdb195a20cc4b187b710ea3fe45e24a2f8ab6267c7f5889a933f0d1411d8239008a040c4cf49f18b7a278e46b8e191b010bce79582f28cf7233c64b8f7d1b0114761b889e285e7170c563851d1cfa0bca28ec8c1117e23147b68e4e85e716e470985c30cca0bcc47188df1efa13763f68bc485e7156c2dc8e130b8a0bcc44f88ef06e210d47f542f385e621c44fb42f38ab616e470985c51fae06441b8825193ee291c656419d84a21c4c2e285a51d0a094433d80570e6a1cdc36287130b72170c2d2819d08c612e45bb84dd0d5a0bcc42f89991db51376472837112163b54616425184a22242238c9dd1d5a20aa128c88d0926) (ReplayFast.packedGroup 6 0xe5c0438e1300de1cd4594888516ee35cc131888b1ada21fc36a8f1916592dde43f888b1c26021c5948b93110a1b5439a806f16ee2f4639a842b0aae153c057840101de00ac0148d35176b1a5434986190cc52dde78c8b7697271b547098087110a1cd4037847f091e2dda594cb2910fd0bce39a86cd091e0bcc4454b298daa2e4a497c20b02ca059c07d892f02620c8c0d98b289727222c03780870e6a1b34247847f1c262ddc442454d841605940b380fb0292077c0ee86930a9a0c825bbc21d165b156c4418435092330442484acf84b22202013cc3b004e09ca563c55b111525ce478897311e5021e0438a9193c62242543c9091f5a240a4f8ce3b1f7d278e1cb888a939b1dcc0cd41e783ce066a043c0871111269e21a8c530fbb2ea443842d38f763012043c0871e02384c16988cd11ee243c71d88dd0ab639f421a8bc718a50ba610e877285a70ba404386651c263c0456389e3150d021e043842705a6095c13389cd1212240c46288b3113e39644e282e5134e2e22248c4350ab61da43a883450b522ac43ee85730c7e36aa169c06f010e109c25884ad0e6e27c41058afb140a0c8c19080a701a60b4c4a781b102bd109e39b806f04c61b3425884ad0922257c11d893d07620f6421383ad0d161a540ea866292bf01040528058810f021c44446a98d52257c11d40878cca021c39b84b90e26384c5638acf15212b5e45d8ab911552b1e56388c094e710d43b9427f8e2e2242043c087097219947808e1304fe230446688c714e6231213fce131e0239f456b8909120609fc4774ad79e022b3e7098ac71e0222444f1c9e30fda27da563c8f711a22ae62888d80955f240c44f88d51afe241213fcfcd0ab610d413f4a91919a2a1e4638a73917a1fb46a5427f843a318a043ce1304fe021c1318267139a295648188ef1166227c48285ab0895021e037808704160f5e0c68a730a0d06361f28a54810f27c4037827f0586141c1f283d707ba12dc345869503aa198c0158e6d010e001c0c6427f80de09fc105826714c229ce05a80af0645298659e850714ab0f7434a427f84fe27c644489cd90fe27347098ec50e2e3c8c6b6890f114e38ec45d855b1cfa096c68249cd91ee230438b8ec484ff01bc13f82630d9a3574248801105862cf428382231bea109c1be839885870b0c059823a908316c4450408f91ee230447787170ead01be037808f157a13a436284650962118c052805712523e52259c8af116a35bc45640eb914a232c48688b911b603ac7f44453916a17cc45b438b89da252c62881b30df9023e037808f07161cac2718a330df626ac20dc0a709610e2e037808f069328342dc8f150b8216fc2d283490f522f54322838b112a22fc46288bd06e2144420a81f317262104336438b97aa214c1c583918d361b6c54483710a2219c416d88d48717237c35b88ac86931ae40cfcc0b1fda3142047c06f033e023c39584e314661bec78981b504c22b5c1678637014e02b42598555076a0e4421742619466138c3fb8969095905661918e1d019e253a047c19f00de16940ac85c90b8a35b41308bd5011e231c47288f112061b6c172871b13e1023e371849314e63c540474261919623d448686db0ab61acc52a4159833e01bc1c585c3069219740ac8dc108a5023e2ad826117aa19144e6841b011e29841a284151aa1023e04788ac94e7098433286e309260c2c3968c070be239a40f689cd14e61c6c20dc41b11c529ce2ad8a61068a2ae2530c8bf1efa3efa4e6c8df11de33fc752465d8cca231c45a8903157e1c6c012415984c22984753865d0e36056232ecf7f113e22cc6bc890482b319940ac88531ede225446289cd0cb9298633288ef0e363c3a52ac8e9120e121c71b8e2b18812936444871f11011dfe3bf8450945f098472b4349833e01bc1c585c3119623d448688b9114a397436d86b30ab608643b8881d0f46279c1a485f10616236a1c5c06f0b961ca41c58fa309c63c4c37d438b80de172c394819f0b4a0bd4507892b09720e2a495c8c7116a235c4818abf0e3e00521c5cbd504c20e2c3c4892b11c61c7c467492b8ab60d1451c884d06e21fbc382892a8f1323bc38f88d08717098442988c1117e393c46242618d6a1acc457419f80de16944d18a2f071617240a58387044a1e24130819e945f01bc1c385a5119623d4486838b0d66156c2e48a2f11d1268e39584e314661bec62883d91fb9067e7148f15033d09863968261139d1e2652682251b8e1c4c3958bd5033e231c4728e1911e21b6c5e8419f8c8a067c45f89a31189067e322855b17aa1b6c49288730ffa2914752859b0b3a067c7be8fdf17f5067e3598821068a260c2b9819f01e608743c48772949b0e1c46588f5121a23a4359855b145f0e1c10e86db11ea3bb472e87fb0906033471a81ed1c6e1cac6e349f1886a1472047c511011d268e67f8ab0871701bc1c385a50b960e2c4d189a513e2114e78a845293e31cac2478a331f5231424d2c30b0e5a098c16289cf129606cc11c49a39c463a9c46588f5121a07b435985bc89bb231c44a88c5119222f428881f30be62c321c5c06f070e371c6e087130e560e2c229c453118e225466588bc88a724b42d2845309ba268c44d86b31141268e6658862925b240c44f8ccb11a913762d2845309ba22840c886db0c8a2a342ad8bc689bb)) (q (ReplayFast.packedGroup 6 0xba60238ea702b2388c0f68713124a21cc442888b0d6610d417444dd87b218da20dc1290b11098644585a712c234ca0adc6df15190566043815909c6268c51986fb036a098420d82ce82b3021c17a808700de13b42778159135627d20acc087129613b425c804702b20e2c6288e45134a056a1c9c1ed0c91056e78a8e75175e0e4c26e86b302b5137646b88a110c624321c9cf15118e232c2d384dc82b739d40f68435124a21cc3f98fb308a90566023808700de056c0ac87a3111e197438d8a2e82b3252c18581af036613b43fb82671f6e05640af415b8a72388c75380471e2a35b443f888505ca10d440388711cf5011e043806f0e52011c56a805f8e52349430a86fd1296069c49a8923070e14e46b684e310ba06b459a837d03620a2c2778a0f00ba21fc17285ed0952017c526885280bf1a5449a839304ae1b0c1cd815b020200340218a4d00be1b6c5518ca687271b341c98166808f021c394804709c628cc37d841b1379217627684ef129626f437e81ad03911e8e29c8a5483931a5459a842c808f021c1c38d6d1d4e1ca4037887f05ca2b5450783870e522174277894b137a1bf40d681b103921a3459a866303be057c12b87a3008e1e223d1c7a31109217639482f48f4714e471184ef129626f4103868d0c7e1c2436fca7310e5072629c88530a5e0b940e4452f91661c7c45541c98a72214c3c4888104b2011e21a8539110a21f44408e23051a011c444888d11161b7c7cf8d050fde1e8c297885d156a07245694ad59fda18944fa496592ca1682213c71711dd07a60f485b10b5a22920f4c8e90b5e2262047c84715a9021e043806f03d2023c13184270e721b342478ca9127a13842568edd07b2161a654c239047604a44af8fe2884f22440378087084e22147128a04945311045144c39824233a252bc9c9099e12042888a571f9528163678c031111141e2cc8254884f01bc04381e9011e098c21382c30c6a141c1f085868f7f086421a8a771a3e219473d8ca90fe61dcc61c8ae10aca159c3a1475791122814446408f9dc207a4043808f11221efc43f887d110a1b3c249888f0e2a10d43ab47bf80de1efc665c613052a0e3c2c3848f08562fd45418d7a8f7f21fc44286cf1ada21f421a806f0e720b944468563191e1aac3d787bf13aa01ac665848f1abd332e3668a9b04ae2eb64a9887a8fd7193c6478871153d023e448808700de1fac3678e25011e230460188c4811f021c3f58e250d9e3b840378493011e10d4601890711661d5e32282e50e1221c43dd886110e60a5c3ab84d909ae2eb2601c481086a133c2888d1f1e9220fa047ce251dc223bc45788f5052e27dc322808f10e212e43dd8c030651304643d888d0e9a223a3f5c1e9010e01bc3f5844f8c26161c14a8a8310fe3b842274a838e6e2a6c10583890d291fae6b68ee10fd6231472988c90e2e28162888bc28fd701bc04381e91dc2105c227cf2b10a5105e39b820b04ce0f5c25684b1140a2bec55d83230b0e029c31a41e983d2224214acccb172907a60438c11052a354470f86cf00de07a445e88cb0c8a0b7c38488730f6229145f8889505a716bc09e825d1506294a0f4c06f010e304414a8d51089e387c367852b05a6236c4688b83086a0874492887310ea1ec45228773108e15942b38bf1112e16bc09e8da70b42018c030846f06e20dd462a87431a3e07a43f584d7082e19b2169c06f010e304414a8d51089e387c3678d7917e2087417282d30c7e191461e87af1fd10b4e14882d2889f387c3578bf1089d35e670f8d79086a35fe70f86cf03da2a346c988730be208744c68c969aa301bc5968d2d10fe26fe44089bf17e3049c1328ce8937f2234441887b0ac63f6a14ac9bf1c3e1b3c7708c11010e35b45f882951ca622f445482df1a050a5636784931e060a5446d88d111562e0c21a82e5124a1d5c439887109b2135c43087bb175b26a46a1875f08b61e541cb42959e0635b4367852b00de124c14a84351aa222e43228bad151a364c7c3889310e617c4304860b097213643b985891a321d7c2b285670236363400642d3951a3e1c43884b905a535466b684930a560a5421a86cf05b6340e12c819b0f621dcc0e08cd0852b3c0c4578f5511ea19143ab82590336364c1e887a70c160a525f8cd6d0d9e3b846818e53117a22a446482df04b22fc2681cd6d137e387c7708d5111a22e0c46c84351a0624926a8cee11aa135e647a88f31fe217d46c94d778aaa3a7c25749bf9dc230444df8086972b184c2c385891dba2e524dfc06f165a26fc6a888809abf12c425b84011dba18a42c34d519ab635424dfc613199626fc2c3858906c2215449a4d5b959e21f26a8cd6d0d9e21fc44282d9086a34d643e888d17e32fc40cd4c1198222242696c6130b0e162476e81290242373a681cc8f10e1332e30985870b123b74092811b1b9d326e76e8586992f1ec43b985631fcd30b6090897898573d3465d85ec9823021c03786cf1e02221460888c51eda14442408e531a3e2daa605c481181530467808c051109302e26784351a3e27da603cf01180b1abc55c4bf18ac61dca5c9cee11e02221455cc8891102133c55c4b778ac62232248c483086a156c2484b2d8e6a123c5e886cc810f021c4484b29861a107c0174087810e222a1cbc7b1043a0ca43b98271018603e40a08da6810f) (q (ReplayFast.packedGroup 6 0xd045068dc1141e1fdc55f8ea70a0613741f183df110a0c2421a85730fce1da44038d251002258c41c887113aa239c01788e50b6a25d43888ae7113205a416b813518ed0c26291848f0ab20c2418a86cd0b9233c425a837d0012192a1a0c34117712f9638e88ce9773221436d8435110a1adc10c880710e22ee25e4c2690d992ee6172888f0c8a1c421a0c72b09c61bfc11286fb036a0b3c056808d0516086456a8615157e3a9c1a08b93086a1f9c403880110e227544678ff305b61c425c9c48f17c90d0655f821911a223c47f882db0e2221cc3d38773087e11045db40278432011c02f85230a4a14241128ee1004e22141a084350db61f9c403880110e22754475873b08e23c8c388473b8b862b321a0c5250a4614241a0873b1f25253e21a8a3f0e2a38aa39dc6d5044a009c4428ee10432253c2e1873a929f1b5410c8acd0e750d0611285250a46142401388851dc20d044a786d5004a172478c8b92929f1ce401282670d9a14fc2478013005e07fc190894f02c92e4e10c8435147e2ee471543418daa089401388851dc208641a084350fce20044ea8b930b72170c4724b93959a10d478c87e7100e28fc400887106e23f4c6658f8e959b123c6be49ff802233f239dc4351e3238b451f43418daa086421a8771100e217c4388a77068206fc26b8bc8889f099c39d8a9a804f0894770852b0926009c22789a791221f7638c8880889f10d410c8225134e1b543f38771100e200442f887113aa326401785f1089e1f743dfc7350b8610ac4ff444f98a6233a0adc2011ae1009e1128ee10432234447b828d0e321b6c58f82db18c6314c1e8887110c21eec013405f808e056c353869f0a1208942ad856300be27c43df88c1118a231c46488cd1eda1c5c3bd87070c8a232c2dc844e8f7f1a7c02f86990ab6158c5668885044a3894429888b0b821efc50289088f7f08947128853111617044488baf099e1efa592c645111d2b365078225111616e4446844f11212ae639b826704162d1429380db1649017e02f887e925732ec2f4405f8d32017c352855b0d4e24ac1128f1510a6222c2e0865d0ead24ae4428f150d322ae4448405f8ab608945668ad51c4624ac2e2805e959b08945c9889093e328346e08e228a271a4c566868c82b7011c0ad887f110a35cc2848219086a1adc2898dc11d4e1dcc439888f1a4a0b943884513886a1adc71289f10a262ee448349f19c4a11c44f84513886a144c390888e9ae721fc50788851112224421a87170a25056e0ad887e8dbf050409f8f568ae724346b1857282b71b7c78a86df02b622123eec7dd1ef5056e35b888f0c8a056a2b9c90d11d20d144ea884d0ae61fea5dbc25914ba08b40848bb68dbf1b7c43f4573903e15cc25c85f10df51b7e52686de9ad31c7c44446df808e22146b485090dbd269e35b89a711b91b7e35b8219044a224456a88530b8a017c75386df16d52b5639485b915a935a66b4887e9ae317143464d699dfe221421a85131111354621f8373147d1c96468872511dd319e4388a8c89a31adc02484d108a92ee63228bb88223181c0888980986f1c5c61b439785ca0e5a329c4811b7d180632986008fdb1ab43f649c99392319a287c7150a1d112e35b844a8d5317cc3544a758d5e29d2680c6d91a012a5e36b8a968df31be458944cd8e361332151c71905452ac62d48ab09a8b16bc7584b3f89022cfa250c4370941349633281ec8e5f1cbc7028ad91bd50cbe38c832e8ef71adc3bd46018e2e18024f8c6b713e11fb638b87ec94c71c5c5314ce78b7e39aa633c6d519cd24be2428c6689231acc248473b8e7624ba287c6650a1d20d641a801e969302146d646a98dae2d2234ec69d0d511476242851c9647006478b4a758e2e2c8a243c48714e9303e1ba8c0e99e3150c6f44ce9888a3eda661c2ef1ee932a638c8f86963f1c646c046f98df22c7a653c5e31b0d328639b8d7298c71c646c1482f803a20ba5ebc7191b41177e0c185de8d471a7435147f189a21fc2266c48109992aae6f08aaa977b1acc6b845458a8a365a580c2ef16010a8e35682a2827716ac09d43418d620d025c8c6b317211bce00e86f2968311847ca4b3f8d5e3282250c6d309412a8e3918dae94e71abc6db4a55897635a2517c2191a8927064e08bd693ab120c71a49a39d4225624b0c6d513a9209e1f288269247121459f47c389d2118a1e0c3c10f85218e2308cf090bb0cd46614445836a1112289c2190d6e133c36a8c6314ed0e4630d858881c3144c070853485eb0b8432b870e82b3144458340878c260e3a037c0350389011e04380470e56138c17a404780de021c0ac839105d23704023888f10fe3c5437bcbaf110a1914492887311121ff421a8a450c8a1444604847506ea09821c8c08702b2011c03783910cbb370478a888f10fe191430d858902063704442892510e61e9c43e86b711020a3452e43918a72021c0ac8dc1008e0e44445415b8db608640ad88d50a223efa1c8cf151ada21fc36d82e5110a39ec439843517790ba630d8e490b11056643f8047010e05643958ea70e260b9473d8873111e22145d782e900de10d432e821d07221a643ab4391886a1ec4395872d0e2608743b983910e5a22044418ac910f6049c13282390dee2d04628465d910a10d46b6887d0d6e1d5a174c2e910fd192648686b31dd9) (ReplayFast.packedGroup 6 0x27b45fb4155891e16fc366410d808e149429182630e7216e422b86cd1a5a14fc29e810d04060c840f08692821b198c17c852e820f011c29285230a120bcc01781b9134a098c172821d1e9e384c36d8435021a041c39d829b129e1c5424188e8820f10d439c82fb06fe123c3df86cd0b4a041c287410d921e11c42ad8d90820f10d410e8715121a22942ad813d100e1dc42de87910f5e20ac40e86551b4e167c086806300c21dac0fb8c550eb2041c00781548a1f0a6c5e2855b0ace21cc45083530f621ff4522813d0b3216840318f5685e70bcc44243418406196c2a28323127a3af459342f3808e148c22b89a51c261b6c284843506820bcc4ea87fb10061ff43db8873043a0b9440387110aca159c2cb86550cae369c031806112390bce4d28e1304c61ce402385230a4a23ac01782e505e6080c2d285c5193e151475e893d06450d061a0855b11ca27544c78bc4872f0e5c43f44578b860f1a1cbc87d072e115c395819e88af143c22b8047110a142470f8f7b10e61ff42b186a50d321b6c29189d50c0a224417285091ef621c43dd886110e61ff43d886a70d3230ec32485670aca1a6446d859900c21d043a389c909ae13643b145998d4a11f42cc8da68c931a643dd88610d4e30ec4d78d1d0522348461e84d704e219840dc864a8c0b239c46c89130b7e35fa287c457008e142444284351c3e017c14d4457808e148c2dc83c71a5a26fa1e3c735091e10ac3668ce319f90e5e43e80470a1222141cb838709c61cac37d86ff19b62b7c6288e231d4e0f7c0f6843505ca1c4443987fd13aa115c35983c711c9115e1728bc70e210f1e247852c872f011c36d8e13110a14242498435078e1a9c2ad88d7121e0a4458f8c6305b61c6462984d709b221cc43888610f7630ec3af845b0f2a0e5a21ccf3f11ad0f1e44280470a12384c4d38341886a0a6e36d821d17390a56267899b10c227e459f4211824e30e40b1c16702c607440a4419d8422009c1a089f11122009c1088341052a27c471285630ab61a9434c869f05362304462819d118d0a6e4f88e250ac61a9434c869f158e22140238509033a2f1443987fd13aa1924471419d808e2d945b1850909020a6c0ce864515122c2460184570afe17c421c429b8b7e300a14ac02704220d0414a855b13e21a9434f80470a120a6c4628f6d0c0a231a14dc02704220d0414a850f0ab61a9434c869f1116011c2848f2b0e6e098c2dc86cd08fe222426783c71a3e0a2c14d823b008a11544cd87f3102a219461b450f8ab6098c0238e5b11e2184c04385b90b0e149c696835b01b624f466b4295868227c4352869f008e142445488af11663f9414a88bb090222e42678721090e22b42df8d1f181a20fa1a0c50f068119262df8a048a1f143c43f46058e2e2304240873704c616e43668d1f02b220fc38588c90c7e0b5c3098d2d0a5e0e242c3450f934a143c448452f8b721cdc131868b0c4e181431a450f910a1abc36a8435111208743f387710ee61d4c42f8652878f1abc26783499f12217c4cc8b7086830bec0238509115222bc4598435052a22e436d86450e361c1c439887110ee218440c8341141a14e46b6880686831ff438d88af1dc2295c45d4295941e3b8445d8e6310a6171455c421190fe0d042b1855b0d4e1a9434c869f008e1424013850f1e2a0a541e3852f06920ba474588730422325a297cf150dee24321e3c04716ca3c542ad86a50d321a7c28488850c920b941e388d511ba147460185bf0cf50f1e34c8f150ac61a9c17283c7120a24246298c3d10e10a5645782951fca22dc1a4865c878f224424085670aca156c34c869f0522133c376886510d21fcc3fe8819167e28d44ea8bfb0a6600cc1e38baa8a1f011c284852f070e221434c855b0c9216e4780869f0a1e235460588dc8a1f1a642ad86490b723c042b186a70d4a1a7c3b2898d15ae227c2878c5295af0b947808481180e229c6298c0f04ba32fc43947658d3217c43098c631225192648788d71206133c58f452f915e0a5456a8fe4868321fc01388850a5e011c2848ad706822354483889f1cb21b6c10e876486832b5c0138047110a14bc43e843506820b9478a8509090219241a482e91d4e2ee46b28c0f10e61ec43fe8a451fce11d41b9821d17e630166a2889697e72d7c5404bb99fd229246b24ad7804e2214297887d06821924108c265008e2d8c1a48127187205240af8211047119260138047110a14bc78a85090dee1b6c6b2864910e129e6359888a8d3b266c430880714f21a72297c0470a120d041c38ad50a5e14e436d8f77086a21cc6b687728a1f292456443419e02301444842959e0222cc45d8ee1099e2b5a02fc6af1121009e023805f004e21fc2918509068227c435386990d3e156c2b188850a1e0a5439d88911f260a5c01285c1111e2234322870710e2218437585f119363d0a39dc55b0d4a1a7c487890d11ca1c542418a88852b089444585b9052a2232287c739044a123c39d87bf004a143c2df86cd04ae3e4c7918471114e1c445248bf28a1f243c287890c8f7f099c2e486cc86830d04271872b0df6156c2b1888b0c362232325c7670f3a03e22dac9d511d515ce4c789d486831a9c35286990d3e0b944488d0311010c263df802e8383070463a402790fe011c02f85230a4a142410c802709c61cac37d86ff036a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32940968cf703660b5c69f86fd097220d4359884509021af443780450a22205a422cf15125a241a41ac90d114216bc7234817946a1fbc4cc876b83da1c3a32ac241050e007400c8ca51595185e0ce82bb04ca391411d81230cf504be0ce81f10ed604bc1c7c183129e382c32c802f01060a1c7d38cea84f33c0438386cf0ca904be0f8876b070e067c0ce894f0c2e04bc0428279102e00ac422804f071e1af441a86c11f720a0c1068a611d1d0e3e4a78279005621140278045175e3c047098ced047200741d8828b1c1a343431f84b9071e23444788d2b1135247646e890f1a56229a30bc19d03e21dac4a783871e02067c70982651de604bc13c802b046e2ebc4228e4519da0114058828b0c2e0ec47068ea30c7e12e41c788ef11a223dc3678a6713d10e3e7808a350fde1fcc4cc88651f12195213cc08505ee00bc4d18283088a0e3a11bc02b108a08dc68a815304f12116042804316e62d22097c19d03e21dac4a783871e02067c709800d076e211448e802b188e1a8421a812f097223bc46888f702a627a41458a66929f196c0c08e0a923b0edc0f8876b070e0674422802b188e04bc284815319d6383c1f0863f10b20dac5d784750ffa21cc32a883f11111956780865511b9211601782f70446006c20c4835810a33ac11983b100862dcc25b4817994a04b40d88d148ecb0aec3b288039f7200323b5c19f033a07c43b580070306200c0808dcd028e07740ef89d0900706740f8819f0ed6200c0c18119023a3e946da826f07b225dc5b287ca9007060c00382bb19ee37b4143807d1252346c2bb8fa48ed706740f8876b106a205c11f895f050e0a0c0bd818105ee200c015800d1d1e19840278e0f003d205e67582b70762200c0068085102e12dc0608f42906b067441a812d194a06cc0d88577050120d60ce82650246200c0068085102e3c3413c80c10a4e3d0c0a983b119d5205e31e826f12d509e604287cb123e12dc13c83b11e2208ea401c3b7100618f413783e31a32311c5ba852690070edc5348a511e9a3b246ae476b8576371c3b587718d7a08e23b5c76b025a06cc2bb8b3a8ed7048c3b2c94b1a7e188441a44158c4e2baa179c01b003218e214ac415119d067e0ce81f105e6067c2dc8759052a002c090897b00360d7415c807d1b6a0a0c0be82f700560eec73942958eb20a5439d4759803204a44bd473b99d6007c03e82408d3b33ac676823b025219ee4af8240852b189c14a465d86e232b2324c87107ab1abc34e42958b0e0f54324419f85e619ec0ce81f1033e121c14a88ef11a223d4479889b11ee14442fa85af03e62c3214ac2951111192e4468d4510f50a560f6888f1f160a5444042f3833a07c40cf82f30b72021c32086130d0a162409081290c961064675801f16060bdc0a9800d009e2d22325c3b10c930d541f08eb885e707c40ce819f0cf60eac17986c1111222147c58481086a192c46d88dd0c8a1922325cb25052a223a179cceb19da08ec094895f1b6a007c059804f05e612d21d5c61d07623d347a18a691d920eac25b80851ea5121e2e08bf0852b1444329848710e2224444186af0d9e16fc14a458b8c3a36d20cfc19f0576192c32e86f509da13bc4a58b171a3633b40428d150d8e26cc0b98edf0b15197615d8d3f135618bc318807d1b6a26cc4ca817d12b60bda325c61b162e16562c780570b1114c610d8baa860b12e41808305051614c44f5870083e322240ce81f10c96197477088850e76237445584810c7e10d42b6867b0a22195c367864f17062ffc46c8613010e190434285e70bd20a54017833b0ff602e41798b3f08ea00c43f7859518aa086c3b8473b83e219ec44281f10c961cec2678481086a14443678759181a16e468f89e48eb31b3c28884cf1b3e2fda39dc19d03e2192c448865d8c7e2b540f6861b0e76179c2f48edd02f6060c4a6464b910a07c40ce864b10e6197446a8759107e23723acc8d509022b5446d867b17c6144446c87070d3e1cec46785ad03751cee30d85bf0722161c1ad899d128e38f232ec65d11111bde54581868cbb07c432e867b9e022b5478a465d8c9621cc32946559c76374a329c5111ba5192e440887d1112221424087fd0f6210d4288847506ea0dcc2de4649907e1b3c68f46418b72312a302c07d0511070610b82590382165a2cdc2170ee5098644d825f0d0e085c63a41f79fda251a0f8c87d1116220444488850c0a07dc78a82610a2219143f881f084c31ff46048645086a1ff4240855b0b4e29144c8859b148a0982302c1f7111d16f610b82df04b22a0220ac641082a32c42d68a6a8a8b1bec5f786fc8a1f22d46cd88ba85eb0edc09742e38da200320f8c55b090210d42d38a9d06ea205c4228873099a0bd4171876b03e21d7a0fbc19d03ee1ca466e84ed09de251c4de86fc83ef199428788910cca14e40fb8545111507de29c88f10ab6234415088ef03ee085c6a5859709aa21cc21f84410f4e2eda287c8af116622ac45a850f1175167e12c87b10ffa0b74668824f1eb211d22a2c5451111166631f8b848b2f1b3c10b82df04b227322a2c6cf1e02133c1e5c7ed107e270c288884d086a1204607855b042e31ec3b987710b220bac40b881d079514fe1da8ef9044514be46888f11fe2237c16f85a91fe9143e3f68d4a85e70edc0c1800c83ef23bc46888f71a96) (ReplayFast.packedGroup 6 0x34ac44c467791ee243c4758345018d058e2d48982826304c40b14655921e23ac48985a91306192e4ef8a2a8c932aa45fb86770bf222d230bce410e12322c33b8e988bfb0e741cd83db086117ee7f488ca8b23235c56488a08a7f22f444a8d2b118d14e67a48c011e6e1c3a108c5c104ca0842277c4b71ad612c226ec2df09ad13660f683d710e629146b044d79dd228c2269c8ab112e112c46c44cf84b20974449445388a622e2226c25914450176058805c882f085c43e43d78ed62c1c74143d5912e236409e8a9687971b8c3678a671ae90b560da82d486ab0f8c1b442379f8615120f8ca69074e12d20cfca4b0e1106766528280825f32941e54087846e04bc131819d055e08ec0cf873716022d5404381f106aa0f2e4af8286870f1c5c1c3435596a632920f8c2af16aa0e3c0f8812d0c323f22158c55b0b52267a11bc237025e067c5078087110a22247118e13112210d443e82b10617193c4464237910a22240cf8087025e283c0ce88911116144438b84cf109a283c70987370cca08dc2e1887d0ab6133c24084350cca1b3c158863f14c60824706801b1ee20b5c3f689c285631b3c41f859b10e508de26788ad0d9e0f2a0f8ca0f0e6e082c2e2826715720f5c68c853f0f9612c430c82b101063c720cfc087025e067c4d28f4f150e12047128263033a0abc11d80451c262d54081822505f609ac0f884cf146a1fbc3fa87f313321d444328237150a3724374860d1c6e219426786ed0dd2120404c82aa846f0d4c41f41f1825e067c4d28890833f021c0cf853903e239c45438f4f1c4a224472084cf0dd2105c42f41f1833e021c097819d0e5a0c2c15a8d59089a252c0d782370f46099c0f88ce8846f04bc0ce872d1ab20c2c4a581af089a067c3968d59046e1be416b888f0e36099c40b8873148a192c44742378e5a0ad418d81f186460bc4078419f810e04bc6e08a871e9e224471285390d9e133c0cf890d079622e20cfc5110d9e133c32280cb107e22d410b877a810f04bc0ce8a0d03e22d541578263024204a41ea85b90e6e2c0404382410e760214313858706aa0032043c1290242021c3208613033e003411b802e87ab04bc0f88263033a0abc11d8b55025204841ea867a882f26642888e9087ab0abc1d58d37003e245c17882ef01660c9401743878d5e1b3c26785110e161f0451a4325876a12d20f8c12f03e22834770819d064a0e1c1ea88ef115e23cc47b889b084e1a1c10b815904b614444398bc30f62291451389b887ab222477088910e2e21f421a82170ead0e1e09785b9141a2ae420b43258b72021c32086130d0a16241928b9510aa10541a882b31a2a00bc00682f11da50c9639b85b904162a0c50d869483e322140978a0d1c4a07c47208ee1064a22cc4838905121217d42b18435042e1fac5e187731ace0bb4175851f10ca135c26c8afe864b389472084811dc215b40f685110e0e21cc43887f310c222442678ee31e0a28d4114877a83e32214097819d07560acc69b819d025e0bbc17882d7070e0c9421a8a0d1c4a3b840f88e7b1166227c0178873042e096c1f48cbe83e304bc17d8a0d1dc238940f8832507aa0b5c0ce83ab1ee10f5628884cf090210d473d851d10e621c443b8d1f0fe61ff443088190b7e28d46048199115a23a4024860b01790e9e03e8c5c870f04bc19281f1141a22242e084351c4a12042678d1f164a20fa192c6cf03e304bc5068890824f049c722419f86aa2c0c20c412f83e2067c09784dd070e0c941d388f111ee1c947ce43a7864a067c0f884dd070e384c332812f1e020e9c7208aaf1116133c1ea86e910be2664288815915c50f562fc85110fda2b8a1d3ce9912390c960cf81f109ba0e1c709812f1c463c04720832511de23444788ff111e623dc288883f0bf2363c439887109a613544108a4510c21d8455886eb054625cc14587631c8a1f4c08181950af50c960f884dd070e04bc7208f01086a09940cf8e131c46067424983a711aa240c482890905be193c2fc87090fd621c4110821f10c21d8455486eb1a420a8c2ea84b909ae0a2c3b183a11a1a37b43a3832500190e9e7208f01086a388c24084ef0bf60e9c26783d50dd221c443288210fe628d4022823d020616442ba43a789023904780843511ba38ec48989e91d32303c5e1887310e21fcc3fe8761172211d42ea8373074e1a8c3f145fb9e0212042778e41086a388c2fd85f9099e14443248ae28bf712047208f01086a237471d891313d22f0c2fe85fb10e621c443b87fd103211d466783730d461d8a2c8ca750b2220fa277ce41086a388c481890f1c7e133c324883e89bb04bc0cf81f11e2a21bc30b819d03e20aec26e800709de252c08e8d1a89bb067c30b81f1033a0aec6f688450a223c540978e75090220d4359800b000e388c69f85f115be346c081811d01fa36d426e8cf707c60f7c16b8e7305ee205c016887306fa20843fe86550aea169467083948c2f3c54097819f03e2185c437ce131ce22a1c7a78e4110de367426786e910be26644ad486f9e9e2a1c78a8e2310de24b44adc5111ae924b613284350902390478a887107aa2242437cf4f1f162a1a40bc5110ed5195621a86b308ea15d42d38e2a8c2f06740f882bb025e185c0428d15048226540d287710df9185e0ce81f105763c54097819f0c2e39d432a807d1a36)) (q (ReplayFast.packedGroup 6 0x1cd4062818b005a108c17b82ad09ca100431a8b3503f3068c0fc42ad8aaa3aac258418b810e026c062818b055a0b04017830f09c213942008a7d137d0c3e39a8959061e1dac090812907650f4e4ac817d02e60ece1d7800c861f33ac15c842919650b062dc8cdf0e6a00bc5e48d5f00fa18d44bd85870426215476e8281095a151c6fc42ad810e16e439a8013005e08044e5824509ca01f42584245840216e431a801f02b6049465e816083171cd432086131dba3c1c5098361085235da062c5b9010e020c6af409b810e026c013839710fa031408389a501e7231c46580cb119903160438027072e21f41318739008e14942918509141a004c6ab821103d222140628ea703da3614448818b048a079418782d70e2221cc3fe8a4501e62d9c43d424583da10d478c8e310e2a282c43988750ffa211c7b980f28317221435781ed0a063a9c0f4814505160b040c5824503ca078c16b871110e621c43fe8861086a3c640798e310e2a2cba122c6af03da10d478c8e310e2a282c57788730bea07c63fe80f2818b03140f8824503a639e419180ed18b9091618e831b01da07540e78c5d0bd107c617c866116ae0c6a062c93d05820ec430e8dce8137021c06285230a4a026c39c81f10a761384200802f03f707ec7c841f1810e026c39c852b09263564254808701361ce46ac80c50a1207c46c28b0105de22140f68e410e723b8449682ad076607a44478715141621cc5228e5f086a09121d9c2671e790ab61458f931d2221c44308b1b111a17d4447428581560c8a0f8c09b018a0eac04385250a463ec47b8409b810e031429285230a1214ac24981f10972129c2718e1f013600bc7098f4f0a8a0f2c14587568137021c0f884e30802031427284e1094a129c29285230a1215b411b809b19d61d5c017423782f631742f641f183e20a1411b89e309b908de0628509050a07c4043872b0df617c40f6888511160ab443983d7177a08da156c885104222344478a2111050a160f880870a56124c10284a8846f2f9447442058e5608da0f8c0c50a12021c2b681f71c3e07c472084dd03da35d404d887310ea121c3fe8a45108e07a41428b0f01e617d451e889b13aa2262079c8f313aa239a04dcee109ba390470f8d7513220814439887907a236e437387a70f621d544b582df190e334412c8a5d01e60c0c68b811501361e2a0f8c08703ee03142928509075607c476e84ab129a0bdc73c87570be20a2c6758ee11c3e35d443988710ffa218458d85b511ed0816748887310e22914430897283ef1cac0fb86fe818b021c06284930a560f7c25440c587f6021c1d9873907be0f4c2708401055a081425c874d05ae0312102c2670b8208140928af48e9b0acc39c897f1a620a040d18855061e1b042c443d3896212b403e8edd0d3a1afc1e9469d923a25042c342ad84c6355c34e40c59c823b8449682ad03da397438a80c51cba29fc21a88f2855b390477081ed03d221f4122c217048a1d3448882ad11d11d3610b874d111924b677088bb042e390448a89131d32158c4c648398e2a177e3678a0887f7021c1ef83fb0926021c29584a99c263d3c4f1854487f7021c1d9873907560fec68c8361074e0ed421785550a9e03b435f891d003d0e9e68c89591ea60e9c25743fb875613942008c5d02f615dc78484a904d90ece04383df0a56124c70f895b0766384c7a7854507f639047388e2303da267c4ce8a5f10e21ba43b084b9095a0e842ea89110196242a1fdc3fb09c210040bd85df19120bdc2bb892d194e28622efcd3719ca111425485ec87f725642568ef10f96268c01785df0b0606c450f43b392b6021c1ef89a707660024042891f12b212dc17b84e1005a0eea1d9c08707be256c4d389c9095a3b741d98839001604841fd897890733b741d084dd1c82387c7708991107225dc4ce85f10dce21cc2c7896b0f4e29140818a5d1cbd20e60f686731d06158c2fa85d5106e20e4522886712e725cc58743b3810e0f7c4ad89a713920ecc00649c9810e12e427084e5080226444dfc1291595264626e8e411c3e3b844c8899d0ce63a0c52f8a7e876712c42568ed9075e01f41d9891d01de2d6a26ece1f122a23ac46e84dd1225269e04389a705ee39e430f8f16934f0eac043891f1a6e10644d3800d0da201f462e82130a29269e1db8d1908021114784499f8ce60b7c4cf49a3801a0edc68c84e106d2286442c8cc106f5267e06588d6933b07b4384499190e621c45228861161e3bd454a8e5e931b23dc47584350b5a03324bbc1ed0e1221cc4388a4510c22c3c77a897392de397a4b5c8d111b623643578a5f165d13761b885ad09b92536368841915160a242f1894c92b7021c1ef8e1f0a56124c0158083096212dc25c84e10802339476e80cf16b624747098f4f0a8a24b47208e7114be1ba2496c57702f61114143491d8b1a06cc2c347d9810638ba2a2c90f1ac61f62171c2f50106247c17142f5805200ac17a43df8e56138c51985451ab20afc4a383df12d215547cd80ee912b2914529486f914e04f46f14845810a00bc41fc04300ba1d5a40bc3e50c711fd639687ed8df235623e9c8c511aa2b2444f47a3919a237456488a682c7243c2ad81628ed7346c03e87579f420a1a392c8bb11ba354c45346a38d2a1a2c0ea820c8cf719ec472427d913e16c413e467b9fe6) (ReplayFast.packedGroup 6 0x218409982610bd2146c160426191a2098445741338b4a1b3c016837b0be22c6c1458e971a2a04cc1608b6d05e904ce75e83690265129604387350d2614f45e443658d9e1c2c4f68b1a842b0514284818b02b6026c0438cdf018a384c1358735042a14f41b28bc8842b0514284818b02b6026c0438cdf018a384c1358735042a0d962d2832f1c8219dc37282c105ea2d0c28d8872865f06040fc85e8842b1a4c34581cf03f2084662d821083f3181459e41458316056c04d808719be0314709826b0e6a08542d2814505ae076433b86cf03f219f42f482c105ea129c28d84a509a621cc30785f90c1a1c6426783f7065e22da0fcc6cf05ae37e42f883df05820bd41b284a6828b08542d2818b005a0dec0ad809b010e337c0628e1304d6247c26e868908523a540fc8e410cee0b0417a84a70a3621942698719028a12e43244145805a0f4c0f1814500160eec256451b904229145b68e4c89bb1cd4156840102e607f43488445050108560c5815b0136021c66f80c51c2609ac39a86770d9e085416b81d30d1a17c41ef82c105ea129671184a9140e0d961a28e5109a621cc43286cf0e3224846d98708826700a401688590c3200340998e86842b021c0ce842919be1cd410a8547179108561e984b100fa007c0fe868d03c60b5407f814483f32e1442c800c833b1cd434981fd08020ab20c5c15b018a026c0438cdf0e6a36140c5836503f219d410a82f7123e0ab427084e519d6067456542158cde015c33a802b04020dec33180cf071e3af442c8c6d19d600347dc840083f3021c04d80c502b60d946c2818b03f210a4211802f19d6020c3ec828709ca1004652817b14fa346a0fcccdf0e6a129410a82f7123e07e4156869109c2139420082b983662b2a10ac73500560ae40678c6d0aae138427284010d9629f4565811d04290ae604181f905062a2c1448691057210044b68f9a894b0e3c75e83df19d61a44783880304190d96043809b1b0a062c39a8365094a19d417b80cf0d7e155a252c365010e026c66f80c502b636140c5826b0cee0bdc04180cf09ba31b42528401035a068c14344dd84d6056c062809b010e337c6c2818b0cee1b3c1b282f705ae169433e87d90972100426e82c105ea129c1a28e511102219443987190c2d13760bd85e88953235c45a84350b2d129636785a5010e1cd463685570d2212e423f85f107be220416082f5094e1c646174365810e026c66f80c502b636140c585a51c2609ac39a83650cea080415684b90cee1b3c017865905820bd4253834516da20943a98ef686cb021c04d8cdf018a056c1b281f90949129e46b87191c8d091e74182df048d129604384a5084600ba252c0871b0a1cd434883df18b60b541408493967225b4005802f07f70de428d43df96462cf21b2c09b010e337c6c280dd923e020c06e42f591a21c6429742c1919e1c6433d418b82b6031404d808719be1cd40c582c105ee00ac04183df0cc60bd41c783651d1e0034759840119d63ee21efcdf7085233ac1438d9903520fea160c08701361cd40c5815b018a337c48f81f9058208040178423166a19641568c5b0802016437942c1964e1a3467584190c76316c0d98d1a8317056c04d808719be1cd45e4818b05ee00ac04184b1096e10042a38df7176a198c2f281ad050d062e0fc818b040200bc2118b3505820ab21ebc8f7121e2ef4475430f8d9e34e20fcc1f904190b0620084451849080601582e30cc5062e6fb8b270846259c1d9415b8136021c39a85c50026062c2918525005e08040ad82650d9a059429e81df0d25056e04d808719be1cd42e2818b0a4614940178013018a056c16b88851c26224420b86cf0582233c24888d6858310d43678d0310f9056e66f873504021714160815b164e0f5c57282890302316a0c5c087013617140098cdf031600a410083df04ca05940b38e090286048c48f830e87bf026c0c582010052021c39a85c50026031466f83df191238240ad8b2702c206cc1fdc4010f9618ea1efc09b0316021c39a801319be08042e282c102b62c9c1d983d780fa007c16a8f968767339425842c1805200b40ed8cbd05120a040b0807d0425062e043809b0e6a171466f818b04ca1b3416082f7123e2b440918119061f10041d942c18056020c25884010a8e081c5da418b810e026c39a85c519be062c17b802f08460ab42728401040e2cd40d4821185aa0a020c5c09b010e00ac0c586630106171466f87350fb2139420082070d1a06a416a82868317021c04d818b0c32324a0c5c0870136062c16b808300561cd42e2801319be12c4649820702f62ed434682870a8e18fc0d886cd02c2095c09a889110fa1b3c10b87dd033d062e0418cdf123e037603380dd01d22b92062c08701361cd42dc80c50a4614940c5802f04220b0464481d303b2272c34686291b690b06160807d12be18d4379801f085227f44e542c185060a2467581cf1395084629285b90e6a2f2429e8211191209160e986928423337c108807d12f6084c6a6421195ca0a24272817d096a3b745d8418b8136021c66f80c50a4a148c2dc8013042200bc0c58201048a382416042458136021c66f80c50e6a16e400982110a4a148c017818b0402272c122807d0512075c160c16504ae105c7208ee111222214440843505be34d20c5c6130d09031604d85b9010e))) (q (q (ReplayFast.packedGroup 6 0x267c1b24043818a02dc16b8087007e123c2df81331c3e3b84021805d0d9e02140dc899d097221cc4388efb0fb21ec443082f704c200b40ec80dd0dd60a2c68a815b00163a241be8757023e01f400f842506b60e5206ecdb90bea10d40e088d8810b0b5c0c580dc80bb387c48a88dd11761c944538471099e085c3d985af027a258c2ce869f033d010e04381331dc2387c01f85bf016e0b5c448810d1c8206e425c87d905ee01a40ec8143010a345402e80428373267443888611231043604380b705ae04cc4488ee11c3e04340c5ce790be2187c62e840100fa12c4284875705160d92086c087016e037617b852501ba187c64940dd8aee10043ec40c5810e00fc0628a90816f021c01f80c5016e2a42062c48f0e56138c37f82bf128e109429640b7810e00fc24785bf0266062c0088bc9018a00b467e85490a82256405b40c58316021c099803f0b7e04340a380dd005e148c48f80c4821b021c099810c8317021c099803f0b7e062c01480690286021441f4143805200b40dc800d0286046c74341b986a2161c48e85f108020ebc2848e1f1aea22444388861110225bc43e418b807e021c09985bf021a03740178523123e062c0dd811b05e606e42c680ff06b6385400f41bb958a062a0dcc2f305a9062e0a2879e81bb04cc29280dc821b05f40178523021905f629282e2816f056c0be8281051202dc03e82d50b11056e5d8814586a20032099c4e303ed04361da83a709ca08dc20040c5821a04cc09b835106b61614062800c826f35342c641339a9a1622086c10d0b1a161c1798212821b0d441ad800d016e1624062ce150c7102de42a86050425026e09e80678c8a067a01fc08701361cd401f8027008e0e5c43e85090a461494131810d020e230445f802f118e120c2d4855b06823a4c0dd403f810e026c062803f16aa0abc131823b00ce004c4af8287194a17140994067855e2d54090812912be100412084b51dba190201fc0c50136021c66f826b0e6a3b8401f82f105de051405b8677005e3614442815b0cb20f7c09b806682b7063c720830b0315051604387350b7200bc29180670806051459a86290c6a100407681ca80cf108c291869304120c442008554807f026c0438cdf1dc20314033803f016e2244442815b0c7e196c720818b031f281c42088e48317388c0c781f116da20744c389dc82b7026c0628067007e021c05b8cdf110a22441018ee10e6a062c2d2832f1c82056c2f8888d0c9e08040dc813502d2078a100c18f1c4608040f8864b16d908065de890a82b7080c73b842902b5062e1018735164e1a4c0adc2b31f22150c2a583d3050100fe10180870e6a16e401f89cb03b63a32033c09b010e337c77080c504d6019c31f815b016e19dc6c28201005e108c20186591c82062c2d2866f00ae3504159888d050205a444281b99c4606e40c788370bae388c2fc81f1916a10d410b80cc8317026c0438cdf00ce03140ad8735016e3614100802f0cb23904711840304d619dc31f8145166a17c40c5888d03e220dc2eb8169050107c67118a45033a281c75281b99c4629140ce8a070a36063a0cec8e50cba22820c7c18f1159062e22284ac82b7021c39a85b9002604cc5ca86630a46100c0a289cb166a0acc58e8634828b082420084ac80cf026c0438cdf018a00fc0a2818b1b0a247c0338af9005e04dc62d849302b63a320c7c8e711ca112c44c415b803a13840ad413788461cd409b805708020ebc2aa837901da3e6400f418b9d7a3dc20a2c087007e337c39a8d85123e05140338af9005e108c349868b0412100431d815b875e0eb41fd41459b0a0b8c017842307be1a2a05bc5c50026113a01fc0870e6a16e40098133007e10a415980b71a9a2f2a05bc429056618a431a8683080203b403e8cb9016d00fe349868b0412189c31a8401056603b403e80b70aaa38bc02d803f0a462112099c73504ce153454d40c58136021c66f8735018a384c0ad818b0266063c32d81db03c207547118e4105020a2c675842909c20ab428481450b4a07c20a2ce411c261cd434a85f1028a091a0c7c08701361cd4062815b0266062c0dc8cdf1c26067416b81d303b208542d2894f1c8209ec214867d19d636d40c78f1b02060da471184a705820bd44c1881d104a1d444cc89870ea6219c1eb83f70e0a27721fbce5507ee10d424185211a420c9c49d43d78dca1c2a1b4ce2311ee229c09e865484f7026c0438cdf031604cc062815b0e6a06740ec81d3042a253c72085a51c2637e42f88c5b048e09ec28484a705820bd41a28ae910e61b945a1427b83b209ec68a87571a3606cc2008eab0aa909ee675827b088a0f6425742479d320f5a10acb270d1a33ac6da8d1500320ae20cece13010e07e41458ceb08521374284819d0b4a0cbc7118e4103e3362425386e505820bd41a28b430e9e07c4439419d810e07e46758429033907e6141828100fa02146528d1a833b384c0438735033a1a4c3458509039e07e41408e41051622440a2c2c105ea05145038840828b129c37283450e9e2232099c18b02b6026c0438cdf018a384c13581330c7e196c7118e410cee0b0417a8145140e12a20a2c4a70a36134c43987190e12091c5de41338316056c04d808719be0314709826b028a142410a82d703a607740ec86770d9e12942d286e50e1621cc43888210f62) (ReplayFast.packedGroup 6 0x13cc232458f8e72128662282630d990f3e3988b4686970dc467f881a867b02d4282433580aa3362114c8730e21086e10e887b17d2223a077ccfd00562e1c2a78557015e03ba0dec4070739068639c848f0f7d012e22280b50b1e0f8419a8931003d00de222858e800721844cd86d3086e32343748451034202741e7875f0e96005c3bc87d5107a0cf4001804b045206f410d88068007000c01b8c7306950cf64cd843708a20f3c3698805068a0cf430881bd009600dc01a88070b9e12820dec99b08a20f3c57081bd0e810fc63698003006a128414983f1075115de36786450e4216b4242855f0a221a9454445618afe1f5a2afcd1113b9153624585d28a97221425d88868a9314444e18547931e1f322a2c519110d150e143828101a632222a0c2d7050214f61728f368a772e2443f452f886a2212290c4c51411146e16f88d289df10f444344e58e322242270c8dd098a234226ec2910ddd01d603a8ed689a73744238870686df04f41b786470b410cc65178f5f066112be5458d07050512a6291841f0a9d0aae3678aa90dda0f1404982aa82f7279416f817b10e5115629c8873148a12a436d84548953232c40d88c6894b249479b8708892722cc46a82df0899115e36b86d911f91156445888f10fe0b9454c444f8d6a08b20cbc6ff0c462b620a6c9810cd215840cb814d0225112e5958901121212ec47b44438e560af637e86fb057a2b6210dc55f0ad218420dec1bd043618442b5880683cf0a840f343fb947a21b449240d981b2149a1fbc01f13562baa1efc0cb11fd0f3621a8455165612ec4804227903e2bb4084865f10c215745568811079a089c15488070ec6110c40643db87fe10242ab43d784c62e021e9c5bf078f12346e243b38782161c01681d507661a2a1e0c587166a1a541d9c38914350ebe394898487570b1439686fc874f1cac37e86fb072f13dc6284395847633b402a89fa83371ec40cd41f598ba163c094812103ea373a1bcc0b113550da63048c7886c307cc43d434186ba346a147c96314a507ae0f58745051e0c02197c21d147d091637f82450df50c4647a8c6911bd0c3647789d511c50c262c888c686073d8467d42f586fa0e5210ac2150bb506560ca897d07810b8e08387e885ab13a431182bd0e010ae62b28d50855b1e5c1b185eb07b6073c3474295840e048c0b3427b80260582130c11f0b11091e473865d1145091656f8c4c846f307c37f4081810213ba10ac69f0bb1084e48a88a7147a2372108cf3b11890816029820481c7038c18142059dde0adc0d28286840716cc441420197ea17f20fcc4450366276a0fbc7970bdd07c61328f208373236c0dc88d883c7279c43d41cb98361f0a0ddc4e91f8e1bfc60d8ccd08d106e614a88d4832325c400f417d92f22ec4095801d06c1017e02f888482f71ec4226415d92d2343209bc6cf14ce1c1a099c2df11b904be37b8288820f05ec30c85e881e7235466888b281bb1b5c2ea8e17153d033e3968d58816f085c45a408585be067a023c51113c2194a021c37118f500fe178802e804f021c01f8043004e011c1cb887d0a461ce413189a508ae055408380f28087021c01f848f008602dc63f85c30856098c566852319420c3404240b7810e010c39c803f091e1efc05b8b55055e098c0aa812f047502de04380430e722d2c01f80b715220bbc39c848f02aa36c417782f11651031639c848f0f7e27fa05bc0430fea2a4404380430e7200fc24787bf0b7e004404285230a4a33f4212854305660c7c14081cf005d021624787390b7e1efc7d482b3076604dc140807d06a2215400f8d310a29010e043803f091e010c39a85c308561b3405b8085078e148c5e840b7816e14940678556810b0214043803f091e010c2e187350d9a337c21580c5165a148c2928cfd1792170c0ae802f0d261a540ed8210818b170c39a8b2d0a46149418486290c6a100403e8b93015a0a0a042c087007e010c2e18735085602145968525016f322412282f6810b021c01f848f0086170c39a86cd19be10ac0be8b2d0a4633f45e485c302ba00bc32d86928087021c02180c5010a02dc06e81331c3e062e086883503da3cfc0658d2b114904ce39584e305761bfa06ec043010a02dc01f80870266062c17980dd19d618e44df81a91a290376043803f0086031404280b7031617c4099810d1c82387c2df82d7091e1384212835b07b20e541b584ad0a1203720c5c5bf031503760f6899d10e621c443a87fd148a211c06e86990d5e1a1c2d140dd83da037409e8191137224420c8c5af02860f5206ec191114611f44dc8249191d02de043820501ba02dc0dc8ceb0c7a00647dc82b8837313841d88f9b19120bdc0ec85ee81bb0eac05b861f080236d40c085e31f360bda042c0c50086021c06e81f905160aec67582b71c3e36747098085106a390474e885f1332285c79f408589c2387c6ce83b11a1a06e42f88e1f0d9e267c04286eb0a12217c1d78999001a166438441b987623434677817f001903760628043010e00fc24785bf026603740c581b9084a0d6c008839e837333ac6128638831716242c3812102520d6c39d415b8ac6175a0a1c5af147904367208e1f122a23744538913142e291c6a240dd87561062062c043010e00fc24785c904ca1b34243872b152102de73c857705ee100429287ca810b)) (q (ReplayFast.packedGroup 6 0x1c6c7b4887310e21ff44028c0910fe221c25d871b0d361a5c446816b00d9185e06d852684372d7c10d46078e560e9c2e782cd13550ebe44783af0bed0a1616289bd0cfe0a1411d45f794f222121d7c05f075e1f6a2f5c6fb0fa21bf22eec3b3035608321d7c6250b720ebc2c341f58c2e186c66d8993130a02d40fa45cf8dfa1bfc3188ad88b3b013c006441b8c62106a2bcc4090a4d15ae28c87108ad3184c5e54539863a0c8c0e9820e8a2b098c161404b8c36264c37d80b5003e06c4025851489ff188437d896907c217aa263c86d0e0d0fde2df83f68987217420185e8868f029c36843418e561bea19fc02b06810a4e45888ab115e14642628bd682df096c10b89e70f5a254a0a6c21d18422e22089cbdd08e903de4a3872909f6337201dc55b067e0d1c52284370db22b9c322881b0ee61c1c07b8871100a1d84149849d00760fbc3a387990fc60ea42f98b0d12ea05ac0b7411181ee169c2ad86b30986131c0888c65022615e2088c5a70222181c0a6411381ee085c08944fd91d223ac06588e481a70a1c14080d305ed13ae3228cc682f7222444284fd0a72220401384ff00b221f40138baf097209ac44382170d6e1c7c36c8a010b3a1fc40bd887310e21dec19f80610ffa2e9a1dfc71f0db22804439887110ee21e43d387fd100a20643aa8293093a333c2998535077e13ac36c82df0d6e085c12c817b053a30745d2453f85be220229cc027171513f601388871112221421b802709fe01643968b1307ca0ad44bf82d704ce140405783230416223c43e86450e36085c35b86d90a1a1c345e18873111a1dcc4c98ac689d7275445644d98e2e143453244c189d6009a25ec2831a6202a400f449b891610c42328c231e5d0f363fe87f30a5e2f5418683cd1eb9122653989c718e111e60c1828688d715945ec443189e237ca1d2c5890b0e04a44d8439380aa0d3627a8464825b06cc09641d99206143447d403f9b96076401f427780aa11a210ac5c51699039628c8900817b2afc5c6853d042e2e2c05e888b0f122b3c6b488d50ab6341205ec52f1716222c55f8b8d042e2efc5b5406d995621dc40c8519087a21c440284c10ec21eec321821d05ca018c0308277017a12f424d85dd042a15a42b585f700d902f624e8535017a0e9407285f70f0a2f342eb422b891230a204ec1090d6a0004609822b013a2eea184ccd51f890aee27986fe839b1c1c0e6870a84930af44d584f9057e1bfa102c5190699080613187390d99049e30d808b8df6161c1f089f481131ec43b9855b0611014e02c8089011600ac73680528117022402a8127003a10c404582391e8206cc00886fd0d7233f2045c08900aa049c00e843119c61b0467e405381120154093805300b2022c0068ded0022047411c82631e2a081427484611716080435e86fc840317c4311883509b22bdc10042059e2a1bfc3808c5f0d8e17c43118b8b106a136458882018a7207b443988750a7e1ec44238fe90b4e199a093cadb003e197c380408b811201541a7837708c62b6c04582391e8206cc00886fd0d720e6a045c34f00b2098c1328ce31e2a0e6c5b085a50d8e103437e8bed0be23a9c1c98d2514da1292044c059047608fc28b846508ce338c56d84fd069e20bc08e86c7001a080403fc02b011611e202cc2bb0c761cac396872900b2001c004812701120924029823b196e338c36386c9003a119c102836300fe08041a0c02d05ed0926093808905ae18ec1ca87290e560922158c6b30561090638783410e15049e1ca80590012001c31d87290e5a1cac15d812708d600442e7875705060904598861b0d721aec17b85870056080450945cf8c760aec02c80410c91090615d82870482006400e81a90a0234fa235c0590c760aec0298a5b047604a43648adb08c90e5602c8009000e009c32589591a1a39943b28bea8113016400382bb136601043798cb680b318ec394872b0576022402c83950476257c14182d7004e09263898b8b175e22144458887111e1acc69d855b0db2340432282490b9d0e5635e863a86831b6432288fe80b30d0402c8d3f0c62186c15d80890c76257c12086bd1aad0d0615d86490c75022602c8d3f0c760aec04489ab0c5e01541ca8c910d9205962c2846a81130d0402c8d3f0112059431d8d3f0e52197431b865f87c6118a32ec92900aa11920ebc0551251059631d87290e5a1f1415d86c90d8a123411c8395002603f46528621030e075c0b240898c76016469f82bb19ee0a1c06986bd04760e5404483e30cab1aec3e1465388c611941f189168683016469f863b0576007435e839480b318ec15d86f50c9624e402c8adb034a1dc202cc34101fa069402c80b30c931af411d405980b2007c11d8cb707c21b1c2c3463b85761bfc324863b0c9713a4013464985761bf437f83e50c2e001c3238bed003e2654020882e8c8f00640598cb68c770aec37e86ff07ca185c49c81a915b6007c1a080b301fa32da30bc2bb0dfa1bfc4c989ab0c6202a41ae8121048118162868c528bfb1b745fc45eb8c363122221cb970175065e2218949032d176e09e8709033e21cc35388948bb308644d645d5956616822e7c4770a322e3a2dac43d0db2146454445b3821e29622cec437148228022ccc5c51341165e247859683cf1ac416f8259042e079a2cbc5c3182d0a361468a428b23) (q (ReplayFast.packedGroup 6 0x4c40ec8bd50972078c0b681e105ca083412d8d6f1131083610b80390b8a2eb20edc1db03c107660ad80390b8617140458cdf019e2c4c37c85f10c2a0b5c0ec41e3832604c401c85c30b8a1ebc3da881f1002078c66f8b1317aa17c44f3819c83c7064c35a80390f5e1ed440087a51336085c098815b0b861714045872903aa30c45d183cf17aa3d7418684b905163f3c0ce8ae109a22e442288ba904b60cac61341d59c460464403419d904622620c9c08b111504c6098815b8e522f040134131807217142e1808b0e52056c0c980f7026228742798be10b21064e2978887032609ac66f8cdd17aa12e44428881077e22220c9c883111635b443e888510fe21ec4408acf0519056e35f803881ef1ca407b8a1c8263222c440887f02b635a442940cd90fe2234441821d0c9e033205ac02b0052198a03fc8a31c96226201cc03900fe26f439480b50dfe02b455b82c91bd6337430a85f101163a9c29e813117821194246848b08d2063c19d81d510e6063457441319ada388c29e8ea700be009c29787730d56201c3b488730f6e20ac3a881d51726063c06a819d0aea1244730403980fe26f439480b50dfe02b455b82c91bd633743168615011635b4753853d1c4604c402f80270a5e1dcc43980391726075201cc07f0c2a1ca405a8cdd1d4e37ac6b6808b0c5a1bfc55b813100be388c013852f0d561eac3b98873137a0b2429e80ad051602340ea852f1ab600e2098c465091a11a436180131992002c09840399d4e14f402f8d6d0be2222c43f8e230ee61da43de875104e222140f1810301ea064c3b987bd04e61aac3db85f1029a093c09a803904f61a0c2aa850918ca36442c983ec83c715ec55a8be6808722a446388c5118622fc2858042831b222c0adc6b510f902d605a807f137a02cc3168adb1296022c30a8a15088a056c105817b0a7a0464297805f011602f4711818c82b7022c03f86150c5a28544a58adb0a5e02d434189bd016602a422284b90be2056c11d8ce304c61b0c106802d19fa0b3a0adcb8b02b6388c297805f08ae201c41581e3116a22dc44985ab16cd078e445805f0ed21d440f1415b9ada0a0c14382d702d2056c44641e1915e2f6c478816f1135076e711805f1b223a6c3bf83451fe5076622b818f1c46017c403887103b638fc0ec871083b7017c3b487510aea076c730416d917e05b446041db90f6221c44688830aba16dc1f94119992a232437088fc816b01fc4de80b30c5a2b6c0458615142a111425c862b0be214bc05a81190c8e08ec05e82cf00160044361836718ad046639480b50d2601fc3168adb1296022c30a8a15137a02cc05780a9088a18ac2f881190a5e388c02f82690cc607840ed8757063e1504753818d9ada0c4a08cc52f1716022c711818c816b01fc3168adb129614bc0458615142a26f425c85f10e5202d408c82ce84d314bc711805f04d20c8c19f8ce51d4e35b41aa4269971609a21aac53d06272e6c0ea426984d2223418f82d71c3a0a1c0b4815b8dae193c3888e1702b50b3e5ea8885111605b4441411980fe18b456d894b0a5e022c30a8a151716388c4de80b3015211142f88421031a0464323823b00160044361837d073504662978b8b00be046414182870eae0b5c0b4802f05e2115c71181d510e621c43b98761042e22dc6d985d683ab2e2c388864f11b2241450088fc8233388c02f8ea7023107461728ed0831b017c0bd8ea7017a04666b6877310e621fc1728ed1111902f6132823a816b14bc50a80af0152111425c833b06aa28441c4842100161b3432380b504d205ec05e887c816b0c7c01f8baf050e35b4753841280ff022c39486fb0dfa02d403f898507c2007c3fb81a7036206b434a868d166a04645e0845d09e6074436681c9071a0584134411987c22bcc013842b0a0101fe39486fb0dfa105400e818d09ee13b427d83dd0d160b3c1d586a304ca1b3423f80590e521bec2768b8d09ee2e2c1d5853d0c7e1c4443987fd0fe6099402c86fb09f6017c276852f09ee2e2c4b486fd016a12e423a836b173201fc0228a35110901fe0ea823d18560464331807f00190b3e394868b0c7e14bc5c5808b059e2c4c189820b0d9a2e3425e88b51142231c12d813d05ca3b0c5c444bd9ada017c2ad87e7100e2004438871117b611fc3e6836b19c10b3e05a86a302f60b3a20ac7290df61bf405a828b0116007c62887f7128e069c0d881ad0a7a35b434a868d166a18fc20a84f309c610ac02f852f171a074413d808910e61c44227855b0d56201c3db882b15620352227c51911f502266b6808883a307440a4866300162a3a20ac7290d1a18fc6b6853d0116072420a850117161234366846704ae01145c6871110e61e9c445844f10f910563948bc1010d022e31285b90e52022a209c05f110a22342b1877e83a3077c0e8868c85fb0f042ee858885b31c7435441eb85fa006c0578da282a316ec20a413987ca111425e40e184ba0b640f988130f1e1f1c52a80e1081e104c0f5875b1236003c09c81508bef04f40cf44ff880621721cbc72d058a2e8c28a8bec80db336c1cb8c3e80bf17dc02f87da809713fc025405f80da017a310c00b18590ebe38d888882d714341d1406d875e0164303806d1112144434b866510fe2204243821a80db181c02c872d141a07d44448b8b05f62ebc1d78665110a) (ReplayFast.packedGroup 6 0xa04054891700f2178c19a8eef001a017c225852f175e1614374833910ca22241b587fd022501d6043803f0c3a186c675804f1122184c70f80511ba231742f882d7067e03a40c085e305ee035c03a800d03063bbc02a81988307186c44880510c26387c6e885f10b0a160419c837b078e0662074c03f05ae1874043861b19d622443098e1f00a2374462e85f1050e02a419a8198809f060c0908b051d12034a01fc087090e1874675861b00a2374430f8c5d0c2617c41eb826316aa017c7d58d57047616141468045009e245c3898739001a0a1c141844b0bc600fc19c8b8b06ee0f3443288730dd2134a02dc05f1ba2095c1318e1f0a7a0844074805b098a23fc44e85af04ed016e343805a84ef23fc44e88c311a619141fd40e98dd2282443287b10c8a17ea043c61b00a2374462e86130be2121c04384b9088a02cc1ae823b0b0a098c3618e1f0a7a2d74447821100be1914504408780a2317430e861b0c2617c40438381127e161413b8fab090e03a449e828d0e722ebc389889108962e2c2978dd103323dac68f8bda851b0c8c146831c8333017c73d844b13dd03a602f8dd11c3e14f410880e90a122e2c167840d111e066432284a510e221d443088470dd6199c33585af05fe225a167c5550d761542074c05f1ed621c4430887f1a3a2202043c4870c3601446e88c5d0c2617c412b826319c61b0c36086bd1c3e14f40438393111e08440cc840d01de153c2ac862116f203a429442118f4629247c241998c8a1294439887110ea1ec443088470f72199c53980d58b5e2272043c61b0c26387c29e80511ba217c4448888f1cf621cc43887b110c21f4c2bb819901aa0f1c3dc405198ba001c0288087098225c402a858508ca1b0c11e406785ae0c72028c613111e186c30980071c4a014430f85f1004e335443f8067112103061728b9e80cf1914627892510e221d443088471a86084468788ac80b7230447a8bdb0db6087403340078c3e100402d80070936009a02dcc5d0182016c01380550a99030630f861d122e1534013405b8c3e10042588509004e153462e80ab008a187c2008ef100a2187430d86130be2016c627848b085e156438987390a7a030476588bb1156318c45440c19cfa085c6ad83311121014630f8c5d00fa03040138cd5059e153424d8051199a11e2167c2cf18ba01f430f8cd5096a317c2f1861705110b3e62e807d0c3e33ec01340c198ba01f430f82cf0bc612dc62e807d0c3a33ac3ab8153005e030428a8324859f162c78640c18182187419f841885930b144e786fd01660e2c4d581b312520f9450a88270a010a360e98df0850b06ec3e7804a84fb14642b98ca284eb1e5c13a427b897e136213acb511992179a138c2170ab6096c2d585b284d304f412d85ab0c99094e1cb8dee8337066c668421f8ab6328c6808873043e08843d88a4504a63f542be409d813a28a205dc5110e2e1fbc4cd87f3133226d440a80991542073405d424999aa118c2328e0306b2245a102c2050b8a009c24587350d9a009c132854d0fae137c7dd42278b8a099c54d87370416123410a802d0a2508367b188b3044e20aa102c15d1521080e0ae889083c7080c445408185be22aa004c009096e3b346fe402b93321292004c009005602020f0c853075e223a0aec15d004d07766418f2683b711fc2958a250a9105760ae8abd0caa057455e8b410d76145a03dc07b001905760ae86bb09d20e547de41bb8dae22320aec64b004e1bfc4a3815d03750766395824882d707740a3411980be14ac42987a9023222fc0b588c2810b191404241d59156224c60682df0bb507461728c14833b017c7958e568327381c18a833d1bf505b621c88dc82b722dc45588b905b222d2098c4cf1101046602f8f0e81ef221c44183f31115033613a888c81170dc462c88228087146444e4039808600e439489d8807300e4442404390fa03340ad8545008500e6066815b0072170c2e285a50116111c02f80f70262046466f8c311ada0754415807f16ce223208cc193026203dc22380cd0072170c5d781191ada085c0678b13115a12e46ca4119807217142e180cd0326156c223815b110e1b6407b805f0e52201c08c882b097212ec5d1827d11c5046601c85c3019a111c0ad88870db22ebc02f8119032504c601c80f70e52098c16282850df90466561877e81ef00e42e1888301ee04640c98059019a056c01c85c30b4a1ca40ce872f1716111c5ea813102d90676223805f117a08742ad8b8d0a32120c754416d8ab60dc442682050972336c4824131888e017c25d8a3b0e3e1fbc4cc87f90c0a3f3a08cc08b1116056c44380390b8a21ec06687290db2220443e8345088e017c08785d9183221fc4128cdf19ba1d4c44484b9147503de0ad8886819b056c277404383261ad40988043007203dc2d287291766022c0ad81191c46170c06640438072085c0c986b50262056c2e185c50b4a022c0ec80431862388c08c81d5105621c467981d1048d010e0988217007207640f181930d6a056c2e185c501161ca4021816d09722e8c0ea819c82db1ca404580390b86056c0c98217026207640218bd503c61714106816d03c21b6c5d181da80872f545c682e50085083610b820d179e226a106cbd5042e06745c6856e833b2f5410b87fb179e06720f0c08b007217142e18193042e))))) (q (q (q (ReplayFast.packedGroup 6 0x22e438e85af03a90b66517887c81bb017c0f682d300ba013c0f982d9098a396c34388f305be2a5c2fa849501b90b6647e8f7310522d9a169c2d305be3a0c5378c0485a707b44ce883910e617d43d88a4511b20b4c45141d59156133c0ea40859156224c267813d01090b3e148886510d61ec43aa85fb0e460d8418042ad807222420fac4c50e4626ba025c1f500950a4e47988df0b5a0c42147c5b111050a364368cc681db1c5c4328873166603b213dce231c7e23942af890284ef1cd424586cc84db170c215848f0d2a1b34129cda901dd084e2628118841f006c21483e10a5907be02b87d683d7009c102822683cb1a3459a8662833b22342fc888a833716241d281290242021a0ccc5af12a61a9c52941338c8a16bc38e8132832712fc2858a7b124505f639584f30916370a0a2c2631bdd04ce12f821705be04f44a9819f0f661a7c1474131816224a2011c4370da6127c24e83f100e2008c1d441199336000c638408b8ab6022a070c72701c1044e393830481db1ac430040e98072094a023c71f008d021638e808481cf196c15640df8daa1372056c6af06d1028e2928c9280f337040ae400d80f20032020c041001900c6018800c814322144438c8d1121017644e84c51135013e27088d28067014462e861d0c36184c2f8803f0052013c02e80650066224204dc51914c900ce6e8805f0066068444782930c8a2204490885f133227ca019cdd1110a026c39c80328137026c16b803304ce03b418e82b305ca21fa04dc88304fa221a032c6130c36386a02ece251ba2112c02f8891111e1ba442f8887133213aa027c029005600fc0288c5d0c3a186c30985f100ca01746e88e1f009d025e47f857711c1019644486130c36014401f888f005200ac2f8889110fa220c44386b106e212fc285892e809f2244019c5451aca21c4430887d12422202015c5c1078d00a601983d30be2184c028803f0c36374401580290066386c03281990e72055412b83d3111e025c10b804f01362272027cca310e221845398884806700a4015861b00a2374401f8c5d0c3a184c2f881e9009e00cc7c988bb114e11c410b825b027a254c3d987b112c621cc2d08de50e2100ce6e8806500ba00cc04bc05f1162303429088ae80672c9402e8dd10e1221cc43887b110c200cc074404f8052186c0288dd1007e184c712804f00cb22ec45384710225013e30d86131c4a07a401480511ba200fc02786990d6230346858f28809f186c3098e2503d200a40288dd1007e17c4027870b10e621c443a87b110c2211c03288b30066227a032cb0b11fe1e04470404f80a22e2a019c217179d00a6015861b00a200fc30f8c5d0c3a184c16b803300ca00a40508bd5012e0acc582804f176205f476e8333014602b435e8318814710cc2258e2500be37442f880df0146039c13681810bc200bc205850902322aa448a88f711d60e8c484411990d2206429a88888143184c30d803f006600ac01482d700ca1ce462e80ed015a223c0508890815b187c30e861305662c1418f8bb1041e0f240e78edd0bdd00a6032803305ae00ac01f80510c3e317430e861b0c2617c401482b3009e1df40518282809f083c0e7828080530b5c08c8029012e03b429c877d0d96083c016842f03d6156428484b9009e3e4c791404f80be37444488f6b13da013a04bc05f1ba2389404b402982320a2c19e80ad00520c843658131033a2242098c1930ab20ff42a9402983d20794107802d005210bc098852918d904c602f8e250f5231bc448411980be37443898739012f112c4298119118901962df82d7005600fc30d861300ca3c8c7c98f3080cb317430e82b3160a0a0c5d88079028900ce1e986130c3a3174015805d007e0144046861b0be200ca02ec73909ea122c0768c32806707a46e88e2500662454480847111d6017448440339c4a07a46e88033117222c460688ad1166017628684c7145900ce019889f114a15dc44c403383d2223c358803311f2238c32282eb05da017426480650e8a246c1b68a4706dd019635881ef054e31ba02ec2eb0dd20194532886708220fac42380970e8900ce2bb88e10c8a09ea015c61b0be2184c028803f005607a401986731c3e146c32282df112e233c09e8cc706e229c2019ce1f1ba201740198b831156225c089c21704b617da019c03311722294098813d033500ce26781d512de217c4cc89ba8057184c30d8e1f007e01442f883d300560cec4478113026602046e886450a36017c16f88d1112e084c2708a730b5e0bac10b813d04b629946b3806510ca159c2b283eb0fe61ec43a18459006634f2089c6130c360f4c4478e1f00a237442f881128057184c44786130c3600fc62e85f100a20f4c01585bf1762163407e827705ae0d1c2a042778be2184c30d80511c3e3744089402b9c3e1ea470f82111f02374402f86eb10be1914015421391a610dc46841839046220a043c4f5093501d65af8880809f2d64374403f807e021c243861d00a2317430d86130be2013c03a81650a3614640b286730c8a387c6e88d6510e221d443088471102050c07441659c3e374444781138c8a1c24438887510c2211c07485af0286084c4698a7311a103a6453889b14e6227203ac05509ea122c0b28eee809f00fc30e80870c3633ac027889100a2184c70f8dd10c3e31742f880750506) (ReplayFast.packedGroup 6 0x21845fb87bb05b6258404a896f07a21ac410c871918761e9414b8259045a1d9c41d8611002e11243f5401790c225bc07c86650d6208643dd82db0e3230ec5fb83d112c202543d282590ece20ec308898b053217443c680f5022a052c00b880f10c22fdc3dd82db12c202544b783d10e321b543588219002a201c295849909b503e64308bf70f760b6c4b0809512de0f4414c86b104321c6461d87a50daa0a5c08980350ece1d8c3af879d0eee116c447804d03ea1124039802101f2201a089c6b1045a08c412f80f5111e1d9c425811282db2a6c2e282670416123457a41658932201a0aac0450462040c2ca414f8b8a004c14a414d9d6e0a1a0a1c08312ad04ee1778f4d07623dc206fc0df0b2904b662385270959044e3c68114821b04346f38bde821b3f0437d40ff89be1f62077c4e90e0103a67758f5081c306c41a140df8236049400f807b19f5037632d85e902ea383204dc00d1521022638380ef0e11021609d865705c2342a027c44f0a320f7c4804025801a2a44131872d01d100362df8025001a013c0dd808504c6009c04d80d51716112c448805f01110356247820081371c4c0aa8e24810b009c04240899d2221c443080de810b0214012804f03da017c4488089115e22c46dc84c501350226447852f0376017c10b80cc810b013c0dd802500be14bc7c988a7122a22ec5bf8912809f009c00680850b7e098c61c80290b12161c094835b06a224f4027801e810b16fc042400d801a16fc0138089010b00cc2c480850b0d02260128dd100be0222006c0270019022606e8089021a035447f40dd821a387c47a889b0b5e0372044c10d1c3e1314169888e801b009444880251c3e223c008800d011214ac0f681bb06fe017c07080ef0e1221c443a8861108e146444e88fd0a3e17d446981f3109219aa077c5190a35038600680251c3e06ec51b887110c2220407080ef00ba21d442381ed0bea050a077c8fd098a23ca070c05f01bf2c54447408983da06ec70f85bf00be112c448852f171628dc43988710fe6218406f888f14fe2412006c0290b7e16242c38129024203bc1ad801f06a20cfc0448ceb001a0a0a044c075004a00a42df858701de009c6e880111c3e21fc04482110a7a03842f4805f0c7e101c1ff8ca9073a123c59540ef804e21747a1408990fe009c6e88e1f02d201d4108853d01c20a4404485fb11ea23fc18087ae81c3225c5c182f68113374402f8291011201743228ca8811307cc42d408590aa0d6c1a8803e804b16fc042802701de07b40dd802501122934070854b111103be1c8861b10aa161c26185ec81d721dc40c88730ffa1fcc5698481099a053c57085310ef503865c5852f0022222438387c101bf2ebc02f870710e621dc3fe88190a6611d4206836b07320cec22888848113022401280270b7e1cb43fa80cf024e0a1416b84b903da2e2c388887310ee1fcc40c8baf111e222438d8533081a221438d801100be28e419d81db073d0226012808500be078443f40258b7e1cac4278024810b16fc02c808505d20572042c5bf08360fdc166808504720d7435e86fe810b16fc20d83f7059a023408180df0c0e16fc02c808506fe022206fc2630e5a0b2411d408983da21fc52680750a7a1b6c4478baf03ba222443a88791332211c3aa88851102022425d811303e62272044c87b01c2221a042c3910c3630ac2c3885d06b60d440168cbb007d013e2ce8f1e808708941fa8f50807f17a42f6840307710096122848f0d9a095c0778425007e013c15e83a700b627d437d86fd10fe35b429e80eb15b213e427986db010a010c0d3805f0a5e02244a2802510e618fc38e87110a32234a027c48f007e03bc20f84250d9a091402780270fae15341a78bc9072608cc11a8ebf003e032c5fe8b411c2a05ac07f40cb96fa1982027c245111e19146e882451c3e03bc206804f11a6227428d81f30b5e1f82027c2451c3e03bc206804f11ba229c0f985af01bd013e6e88245091e00fc077841f084a1b3402781d5048a1464440821b10fe33ac4f185890b0e0484094823506a2007c0068aa50eae0c1c77e404f848a387c247803f0d9a095c02783d302da331c64380cb1141013e35882251c3e146466388730f622914096816d009e225c2c483cb033221541458540825b1ac41508c8700ba146409b40df851a19b202dc1cb004d010e29e81ed046e017c2978042807f17c40778425091e1b34122803f17923b9c54883d30052009c31c805b02ca06a40da8936807f111400880ef083e109424786cd04ae09145e4803f07360df419b80df123a00a42e7881681bf002c22284b90be2191c096801f047e06a4621854109e6387c31988570a8621fc108816d059e037a01fc445084a08a40a68503007e30fc1b381f904dd08a6222800b06a20d3c323812d188608fa0a6c14d0576181c508414d883e10940a683d30052009c1798504829b18cc13785370772215a021ce23037621fc114814d027a010a189c48f19f908a629e80890451091621587350b8603be247801101dd035670f81bb004e035406e423789e61cac0be8703046e091215dc4f30e561c0c15d83a707c63142188c7cd0ff6266c51c43058fde1fe423b430190c23232037c06f0eae12c44aa84b480df020c4ae4001809a000403742ff89d6291c57342f7843a17da0eac8ab1126)) (q (ReplayFast.packedGroup 6 0x240c56e890506e216a43568ab109ae083441582df1d5a098c46a403d838e144401e890f11d63a644898c61090a16a423d8a970496135a01ec0ed007907565228ab1111503b644185a9111500f60ce85111c4606ec0e7802704f61ab40768159168621cc438899915d2218401e833b0dd22c6c25c828b08d2076c7c041598b8a07ac133820b042a004c50140ed84f61ab40ce8e23038e075443f80ed09723524432885f13320562076c6ad033a144471181bb004e03b41ea8b4305be21cc43883651042291457488610516091c19d806f08d2118c3618d2f188903b6356819d0a22388c0dd81dd0e161c1c16b815910ca2c6c1458281194a2d546d981e1103a261c076824683c31ab40ce8575021e03b44514159948a056412341dd8d5a0674711802710e621c44108ae910c215d419d8b1b020611a41458b5503b7311403741d584f61ab40ce85111c4627dc7628c6310e621c41ea8821148a21841318d2f048d073e0e38a90839721dc40c8a4f111d071e013803902ba13a401086bb0f861e5c53484b50c46194a029c053091a0b2c6288adb136d014e2468052810f0afc3258086838b0b5400f41c3844e2a6c133820b0cb6123410a416d88d21194246879681bf002c66440a381be049408d80d90956007c7978efc8123161c1af8357007e162439a848b016a0244278843108ca3844055816c812306c40d5854305020bbc0f2403f807e17a40b48ddf0122098405141bf8b7218d41d240d59d7e2d04069c0d31d120a02033c7370b8603545d082630d9e05443ac8d1f127a007c3858f1f0156019a0bacf1f0b0e189c49e41719ada14f443f818502e222b40ba88ce830b224c44b80010e32319a0bacc870e322a320b8c5b106e200520b6c3db0a52154a0b4c4df004d05962ad88ab112e043c4c4415593be15d209cc2af198504560e680990885044e1778281039e0c62086c6cd04a61a4a085c73500661904345842310ba179a084c33b1895016e013848b0e56016a082c735004e137c2a6848b08562e4c25480ab018a14b207cc07b1df903d616286fc81cf171c67c40c995c2018418240c39ba23c045d78b8b0a8e1c2a050c87f1122027e492800110e1025e39982b5057a04e437f4095858a0e12048cf451c5d023e17880830511021e03e806e80e7161c2c4835f02360494043801e807b207442f85750dd6040c1458e44806b046c092849a8043043455e4017897e222200ac953027a2592000c7a510c20a5c3588219012a00042458015002e08b4022846509723e4c53b4017800203d439c8095002a122c3dd88610daa0a5c358822504ae1b3400b82e50532223c0b487151556350c74e84b90be217b42f4870303de13fa00bc48b0e72095c36685c10f35005604a80010916005c3d282970d62086439a8015006a235c2dc86cd04ae262c1168103008a008201ac001012a005c00a87a50daa0a5c35882190ab6201c24582251ab608b421e80450ba6234a00ac001012a122c3dd87a50daa0a5c358821915361e6c4c5822d020601142e9887b138a008447d846b06520b9400a82988043122c2dc834d12f500563d286b109162a6c3cd822d006a0244082804502062184085874709921e6437885f10bfe03240e181c7049a1ec443987111796122c2e9844e8003222403988610e2e350c2f880010b7200540818588802b01cc00088610d621b5414b87170dda12e46a185f1012a1e9410c8ab5046201141e9822508d20d7c6ad85b90e6e072410580148003218435886d5052e1c5c3768d4307a22cdc03986650f7608640ce85cd0002334c1728c3a8003218438b8d43033a173435886d5052e1bb41e88b3704d6265c0398095002e06fc01088d30ece1d2c3ce87790002040c087816d1139000622387bb0f4a1b5414b86b104320004118402190c21c5c6a1819d0d621b5414b86ed097217c403980950f4a0864135817f004208c4022846908ca015c24683630f2e039c5a7801b003a04b46eb8c470812348c0c281f68043218438b8d430d621b5414b86ed097206fc2e683d1166e09ac4cb87bb043204242b887670e961e743c181c500d612c428486b105ca0a6c14c803d004101ce430808f0142223a010c0c9004201ca047c8610d621b5414b86e31c4a1bb425c8d4307a217c404a84470f4a08640478903120e0f4c4d4801511c617042c481030462011404f8465101a11fc2da408f90c21ac436a82970dc6389437684b91a8617c404a87a5043209ac4cb80c307a600542e0809702aa11a41af8357011e037c2c48b6516c624aa047c0950dc638941e981ed124a023c43a40c390c21ac436a82970dc6389437684d504d6265c3dd890d06a62cbc4d48a9308b61e5414b826b1e960ca4172887301860a643d88da7027e05040b84095804e025207ac0171101028638a8602812b221c04a888510c20a5c6468715111e0a5c4308c8d0e2610dc262888b10c20a5c36a86b10de217c43d2899b0b72161c2c4833b0206114455a847f04ae1b3204ac6d50d6208642ad852f100d005e3dd88610daa1ac410c871905b62fdc4b08017012a0284013855b02ca23b2050c2db0f7621844b780170ada06745fb84b90be20a640b487a50e320a5c35882190bd23ed431f8a4501ea028423240f5891a2ac444140a1808a09641164095888e009c43082970dc6028200bc0f90cca) (ReplayFast.packedGroup 6 0xbc0c0800b0a9a016c0bf8a691cf2160c09d85e9076212bc07080cb0081001e004800b02d23bc401387d70a9a016c003856106be01cc2ca819b10aa03842f486610b063d92005c02709161f5c0b4800b000e1584611835f0ad201cc0cd8855007d002e013848b0016171413b810504ca1e82005c0270fae05a47788bf5091600442cb87a10f2e0e4c6238ddf16f50026013800907a61234005803d005a010c0288a91003212e42318465069e015475f801f167a05e408e80dd1c4100660048019005a220401383d3091a002c01e8043152201444488889111621ec28886ad1a562c7c31f806f10fd01460138009091a002c01e802d008600642e482650d9a1cf402884c119aa088c59e81f11e82048c16881a7047a19e449a846105e901460138009091a172401682650d9a0064005803d00861cf444886cf07a6118c232834f00aa3afc00f8b3d02f20e3c6f68bfd022e21fc29e828b0c7e04d410e892510e621c43d88a450f760954139806b0962142444586ad0ab6168c239829a808713a476381d70a2d00b600c80270012123401e800b07a6010c01c84e90a2e00b443f8d6d0a7a3cb436d8e7b076a356c622887309621ec42848527049e093422a80b90dbd010e013800907a6006443e8ec11122356c440888907a6111c15082df0d9e085c4f4851110e621c41b2888b0f4e1ec4430860d0c1e070459b809d0ebd00b60138087038900660138009091a00f41e980790032010c762887f056600b400580270012123401e801900f20f4c0218ec510fe0acc0a18d3705de00bc1da82d71d8212e42608cd504463f84784850f0c7e17c42ef890f02de229a021c079004e002400583d303862a4201ec4e7136d006603c802700120f4c246826318fe2a42005c027001212340058019007a002400c802707a6080c0ce848d049206ec02184b900a209940f88f4105161bbc42f899906161292028c19d00a221c44308c6b0dd101465a180511a962aba021c027091a092400e846308ca380c1a78b41008233ac0bb811d01a50066004800b0b86009c2468249003200740ae83d30086082439b8a9b00223b1443f82b3028603c40fd802f084206f4349404382ba009c00483d31d82080c0ce81bb091a010c42f89991686014416f830b0e11014628888d480871ba437584b9051600b47c0403d84c631fa005c00b001100b60ed84648017057401383d315210026013803d0086057400580090be218a40da81a9036606bc719802d047208fc3608263123a0d5c06a402d83da39a40168287013e21fa016ce6900d600b4060887e805b39a435881ed03760a0416b8b6f0bbe217c25c89210372311457d84650d761b0c19140098016010c0ae803d004e165409481a5036200242c386bf19ce119c6228286801300b4005803d0b2a047c0948043004e0d5c22e846100a23bf45b9800900d10146013803d06ae002c2ca8125023e04a4021815d1d6e21fc4298eaf112100b6005803d0b2a047c0d58129024a010c0ae802700a215fc701835700823adc232887f0d760f04074400b8086057401e802719aa023c005859500a215fc701835f06ae007c48b807b00fa01dc232811b10fe1aec36180e907660bf417c8650801700f4021808f004e33540ae85f10016380c1af83570b0a194c00f86bb0d8601ec03e802d157604b2016c87f05ca35b403581bb005a38740c48651020222446ad8135173e36cc0cf400b8be200f4021808f004e33540ae846908c6011435d86bf0d8616341288c4516c612d462f802f07b20eec06d80d101c2002c097831d10fe22446ad82d8811f009c66a808f014212d470183d9032102860138cd50ca61afc3618c39014225c4234869d008204b45ba84ac81430d7c2c2893e811f009c2ca812100a215fc701835700f60e92028cd290b0d010e01e802700a216540218cd502fe327409683b1003e023c02a812101f201ec06c8cfa811f009c01e80510086335464e812d076205fc2ca80a3003e215409585e9011e21fc05083031582377c07440a18c7e2d9401c80a110f9023e3f4807d0c2e1b42021c03d004e01442ca8125025206ac0d2811f036217a42f6893501de18fc61a814d10fe0b94492885310e21a640478d4f00863b2a047c87f1fde0614000817104ba22aa01ec027038e073c01e80df0cb20dec076801d0c3210b4047812d1e1217b4799887f18562bf40d381a3020e3b1411f886310b23afa083c5c50d2a1af40af408f81da073c01e80df1bbe18fc0e385e5020e020c0478289050e0b5c06d828b056e12c476084b9061e38ec48788eb04f2291c5584107807a037c2f28797076e073c32c80ed003a10b430c865b0c7e071c013887f124a21c4430810708c6119c25c81471d823b140e18f831121051e0138ebf023a04040a38265029d041e35d86bf0d861a5410381ab035a08e476240ed839e00f406f8ddf0c7e071c0138cd5188e0ec43cb85e502da007c18189711c22142443f80a1178a22b40ea887281bf00f40e7802700de03b466a8107025a12b42f3830901be2de2083c03d039e03b4706802700de21fc17281c7186a1e5c5ae89710d761afc7628ec11b7a1a2c0e185090be22244781836481db186442b85e9186a068c34886b90d1d01be01382e3020e2544706807d096a01bc058816c807b071c01384470376388c01e890911c6))) (q (q (ReplayFast.packedGroup 6 0x1cac01c86d9002a14bc02f86450e3a1c24439802d032e35b45638772805b191436c871d0e1221d44238873104221c4297805f1c461dcc21d8217016e114c0ad82ff0b4e2a9c28c8111007500a639580390db20054297805f0c0e0164036887f03da388c10e85191b210086014887b1106005400388850b62220444382df004209f44478719055900a600a80291102221416f8007002a14bc78c88871116220c36c851906e209f44268c7b0e261c6438e84b910fa22446f5888e805322042438015000e0b7c0148891110a21f464288868053001c00a8039110a0b7c4438883111e1c7413e40218e3a191409e825d105a37946ea88730f6229140cc4015805200b400a80210b7209dc12b83d30e6a00e4245800700262f24039863509ea119401a80b10156156434084230d0614a40b08153026a21fc29e853b11221ebc000887c805300b443e800700420f4c00a848b153600e4448804310f616e413b82571ba2085c35889530f5e1ec4000887310fe00a402088e11fe615aa021c02d082e00b443e802107a61ac4441848b002a2a6c172887f0052001c01c8dd1008313bc1b8887b16ee2142014c02d002a00842dc8007021600a42b48855012100b6010801509160e4c0df4021802a0084020848b005a08042e18883002a0084020802d0086122c10085a50072014609e8263000e374427783711122221c44586ad0a32156c2be8851011620ac4188833043a207c400879310fe11f44eb8243020630641c1815680870054010887b008317141328276805b21ec4458015048a063c00380391ba204f403a88910d5a220444382df0e32021410f4021804213c400a80391d82001c6e8848b005a2a6c1048027002210f401e887d007f085c441888b10f60dc42ad8850807b170c215859715e2101c189402d958e00540038881007221f416f8ec1042e221c44887191a0100860038015007237442458465008a0084440848b08ca005401c8045004e3b0454d887d087a1e6c10b80070072374443d888b021e156c1734027800e221a010c0390042039428c81e71161008601c84e505be00e438588730042079c43e40219d82243c48088bb0ab610f42cd4015802a2a4400a848b0b221cac15d84f30df61bfc0988236802b122c00a85910e5613cc2e783790df500561e98015000e374470f80210b82121c03985f1006607b468980888043005470f8008802b05f400a8267004222447c98009964a001c1e9887b03d237442a28008804305f4548401582fa2a4424587390d9a170443d800702fa122c39c88911f26374400a40199e4a34ca00ac6cd0b4a001c2a283d300172c94004c13d0e0e21cc5228e2d0b41001e01380070e260024010802d0916002c70f8015007a1efc13380190d9900f64528715114d00660038713004e0024010802d0016387c0b48ef109161f5c2b081ef0d8209d43cb83e30c7a19843e481b519850056004802d0016009c0a5803d002a15842e54015801200b400580070e26009c010814b007a07a470f848b0d9a080412b87a100ca223c00c87150c8a35b47918c61002900f601380070e2600b40b48009001600841158a90805b001c79580070e26009c0048021112100260ae8891000e00240b48f2a801305740dd80070e26009c004802d1e02387c2a687d7091608140228b410676380c122826b01061e5c0c784ad0a12148c017803d041e245c0b981fd007e33ac2a085f100821c444398a4515d23b943568e4c80833a6438c8eba807f015c3668235046606da01ec18f1d82031c1608719094e0dc40b2402d800e1c4c013802d08c61194701803d00ae128201ec027005a118c2328b411c06194c0d98b55188900b6004815d000e1c4c013848b0d7e1b0c2468e25005a11a401e8c5f096212d45b1852701a2036c61a8663063a1a2c0588942807b009c003871302ba002424586bf091a389401684690d862bec01f8c45007a010404182af022600bc1918209003e0eb420e83e68083009c003871302ba002424586bf091a389401684691e5a39b461a80b50d1500f601380070e260574004848b0d7e1234712802d08d23114361803d003a06cc49f403d8be2009c003871302ba002424586bf091a38940168469188a1b0c57d803f02b2063c00f83d90612275c081889104f61ab40c78e2304f60554265402d8f2e04b462384ad07fa15e45a2868b035e3cd2004c15d000e1c4c01383d30012389452685b9005a1b0c01e84691c060d7c57d803f0c6a25ec00f81ab039100fe053807d00ee194419181d305f100f601686c302ba001c0048e250b72009c526871308be161c48e858d0c4e18d404780e1122e02ac1288c5f0c2e0c72016c15d000e002471285b9004e2934389846308ca1b347018263188900260ae8007004e15343eb848b0ac2380c2c7803d014a18d470f4007804e00240b4854d0fae122c0038e031682020c01685f10ca606d40d981a9050200fc2b08c230b1e01047048100807f06ec3eb833b00b608140b58e151d6e3b641a78d850a12063c1778b4310de391c01f8872805b009c00487d702d2001c70181bb0676122c2a6805b03de163c01e8205005a09143cb818f095a391c2848b4310de21cc0ce803f8d5a2ba201ec0a5184610c41308040805b001c004805b040a062a003c0070012002c02d8a90803305a4778802701fe) (ReplayFast.packedGroup 6 0x222a008c0390016001c0028b8b149a3594008888910e61ff401c888f148a00140038b8b0036191444185ad17a5006e01c800507a6014a008c0390016001c0028b8b149a359443987fd00221a6c01082df010223546ed801a8043002c0088039000e00145c58a4d1aca21cc3d8888f004222cc46a849301e61ad416e8061027e05044818c5507a619c4471401b8d6a006a010c011031a001c00280391716002c5268d6510e61ff4008869b1bb600661e98882802300e40058007000a2e2c5268d6510e600643b987fd00220b7c46a855b1bb6006e46b83d3119d00460038005171629346b2887300321dcc22388790eaa1ec43d3888f002222cc46a84930042096409980610eea0a7439f8a5d045e0a7c02640118ee61ff400d87730ffa1ec43d38005149a001c5c5801100431ff43d885670aca1d04030801d8a0e11f200dc007000a2e2c7f283d31bb622b2008c01104b6096444b88d31246156c467802b11ad0046223824f00c2004446989230ab6254c46788d70056225a008c775053a0044026822f12a61cfa00ccd6510f21d5443b881910e61ec43d3801b087a110421f88f911a6146c47f8d09089a09642de8645027e11cc236829d0022103c3a0875f196a0f0c1fc4011853e038a005c039000e00145c5872d00260064005852f198a00440f6871110e621c44108a450ec2223c0f684350d4a222c21e88f911fa0d2c2d385f316d233d47678194803710f4458401980261cb401c8007000a2e2c02f8cc5002207b43888873148a006c00c888e80371cb40088cc50072051200cc1ed00be1a6444586b51cd212343df85a71e51002e0098039164a002a00ac9c10b82012a009c72d05ae0b943f6887e8017001c0028b8b1b221c4443987fd0016004c7118cc51631004e3968007000a2e2c0088f5d1cb616fc4e04011802613ec56d87f70c621bf2005c039111e1cb4005801309720042009cdff0df50046008856d088e00e44478873148a1ff43968007000a2e2c00a85eb16261bf400d801d12d2004c1fb8c2b061a397c38d81cb01d5005601c888f0e5a26ac31780330c6202cc05780a9002a099c0664015888a00cc22387fd0fe6001c0028b8b16420c8c29c81ff02f6170417c8e1d0d9a035c1de847f08ea11441b5833b0672163408d8efc80231cb413180f5139e0b0c4d5400b8e5a001c0028b8b1c462e8c25c800b04c603d4161892880173f9443987fd0ab62754481871b01d5001600a805f0a5e00840028039186206ec00581a11822001401c80150042002c0d08025186207b40dd884f000e085c05b8d6d1162224c45c85a7012e146409e82d70031002e0108005109e30c471181bb00721ce400380150a5e017c00584b915b20b1c37e85f10366210c04a84b3042e1da44b1829303c603da005c021000a213c6188e23007207b40dd8739000e0054297805f0682033c4e785f110fe35b41728d910eda113c6b180f6800b00a4002801110fa085c44185b1000e0014008814b002a37440168545001604f4297805f11063c6401f8371008216e42ea863f0215002e4488dd11f26052c0f4800a80270f8401b4011800a052c01080150022026c24787390b8610ac6578597007a031420283170aad001600a8885000e221c0108005034221ea002c029000e374401082fb002a14bc02f8005117622b44498519098a0dc42418d5513aa213418886bf0ffe1ff445a833b0026258c01a85870e2a00cc45c88b70b3204d44dc40059106146410b80071ba20054297805f06e2120c4ea8c4105721fec2b1856711220006241899b100a1464262800118e20c9c0648049000a1d243f28783004500a600a80210052013c1478015004200a4018818f0b4a00b478c80070a5e010c0c187fb133600ec02f889d114e01746388451008a0cec0ba404f802a00840148031005a3c64003852f0086060c3ff89630ff6266c01d805f00a22264453805d00fe2134228804f1141014600a8021005200b478c80070a5e010c0c187fb13361ffc4b1803b00be2d9c443888311222234262805108a2013e19d86408087001c2a2403b800e151400a8021005200b478c80070062005401080291ba21ce429781830ffa21cc70d826304823dac16b8b55055e2c046f8831a806b20244328873093e12745e282aa8063121c0168015004200a413180071ba214bc02f8031153613f40278371090627543fd87fd103e266c439803b10fe2d541578103006a058a01dc2e5065e1c442ad83528063121c00a802100521afc0098031152100d62438007017a0ac40228c7111f500c61318739041616640b380fb092e05247ad81df164d00b600a88848053098c0d08caf0135008600a8885000e221c29f888100420054014802d0062026c2438a908063123c39a85c3048a0994366402d8052224401680290042123c00a805f098a00c431f8645111e1cd42e1842b021900c638c85df061e17c4150850f0e6a09b2016c0290042005402f80310e6a09b444885f100661c64262802d0c9e177a018c417111e191436c8e1f0e1221e43aa887110c221cc00685bf0a5e017c3b985fd08d6159c01680330b0e16241ad8351024a046c018801f011a356c4488aa3015a24ca016c913190a22da014c6d900420054297805f00721cac014888f0c8a1c7401687090b7e076443881271ada17f4446402d8052)) (q (ReplayFast.packedGroup 5 0x85c003800b1ba2074443f8017100e1f9c3b98871101621946404017887a001c0028b8b002e1fec4388d4708f9005e21e8007001637440028b8b10c22014376849f051601ac63e828310e60b5c3d887fd003900360138005002d00060048027000e002c6e88005089600345ea86b1087a085c17d8b8b0572006c38b8427061a238c3fd8807191e159c000401b97aa1ac421e8c0f003623bc7ae88df0ffa064c28e8873013202fc175878680372f54358843d00360c3447187fb1512046200dc0c9087a303c10b86b1057200442b3855b0ef61d1c55081cd0edd003600280070016112c00486b1004e10f410b82fb1ba22e2c00685c3175e222438b8bc30022156c0028baf000e002c2258dd101762214446888b021228e2008c717087a3404403877305da20544388114801b0024003888f000a002c712844b0d62009c21e82171ba22e2c5e1864509d6299409b88710c161824145829705522014235887f093e127403582830eae0bc401783e90fbd0026003888710fa0044592800b11220014008800d175e00140058e2513c6121c004400d800e002c6e88005002238945c5870710e61ff421e800c802b2014430805f089629fc37486ed093e1274305860901260cb41f787de801b001c0028b8b13c6060c24383d3001900461318007001637440028b8b0cca004463f847f091a017c00a801f00361c1c43882131109007e0058890803700540028007001600441318c7f091a112c02f8dd11716006c14582af0691006e00d863f002a00441318c7f091a11fc39b8f1f0472011400f8021091217c40738ca50bd10086008826318fe1234442401f833a12247f8401b802a0014003800b0022098c63f848d0896170c21e8b8b02a230e43ac893d003e3c7c2ce835118963a6403388848023004400ac00b04fe004a008c00500222222009c0051111004621e8007001637440028b8b00221c1c43987fd1bb6220a008c63f11061cdc131843d000e002c6e880051716376c28e87fb05ae0b94402887f124e04e44eb82af00d6194414084a301fa06940c383a116f5002e0058217043a21fc02c887c801700e400380051716002c35081bb11122e3436c8059116223fc3228013198a234c28d80111baa121443988e10f6229141e9844d11f611bc40d40138072001c00586d911fe2e3402c88b1000a22240dd86a1171623b424080110e5a004c6ac8b13002a05ec2f888fb02de2272008c64511a6146c12c8dd5008e21cc1b983750f622a02005c039000e00145c5800b149a3594439801100be14bc3b9801b175e220443e82df0ace167a00dc03900b221fc00380051716220410d855b090e) (q (ReplayFast.packedGroup 3 0x2e2c4438881111210f416f8d4b097e1474438888310c220141e9849f093a278c44583a10d5a156c1518aad1a4e340458f86ed111a17c43068221054a179c3af8ddf08b602e40384001801622440028f2b000e002c6e88027087a00046078009042e00145c586b105720bec006801700c6018400d81cd0ede1d1c2b38011111100060048007000a2e2c10b8027087a00040058dd108fe003400b806300c2006c38381cd09d6274c31f876f0eba004c4478227090a003c00c887b111609a4138879080371ac443988710ee62184402846b0ace1ba4376849d0e8e0aa415383c50ec5005e0048005004e003444486b1087a) (ReplayFast.packedGroup 1 0x1400580011e02001c6e88b8b1122002402f852f08962ebc4438881110a222416f8d4b070e030c43880150005002600280010016224478080071ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1472989 : (runProg 6 (evenMask 217) (s1472989,get4 s1472989 0) p1472989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h60 h76 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4017 u12 12) u76 76) u91 91)
  have u43 := (R (R (R Z4022 u12 12) u76 76) u107 107)
  have u51 := (R (R (R Z4026 u12 12) u76 76) u115 115)
  have u63 := (R (R (R Z4031 u12 12) u76 76) u127 127)
  have good : Claims4 f s1472989 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1196,(R u71 Z1999 71),Z2762⟩,⟨⟨Z619,(R (R Z4019 u12 12) u76 76),Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),(R u43 Z2224 43),Z2899⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4138,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1609,Z2377,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1045,Z1800,Z2580,Z3445⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3778,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 (R u27 Z1232 27) 57),Z2043,Z2787⟩,⟨⟨(R u6 Z653 6),Z4041,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1494,Z2301,(R u57 Z2924 57)⟩,⟨Z880,Z1638,(R u63 (R u43 Z2401 43) 63),Z3278⟩,⟨(R u6 Z1077 6),Z1852,(R (R u51 Z2619 51) u59 59),Z3546⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3826,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),(R u57 (R u43 Z2080 43) 57),(R u51 Z2807 51)⟩,⟨⟨(R u7 Z695 7),Z4079,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1518,Z2333,(R u124 (R u123 Z3087 123) 124)⟩,⟨(R u51 (R u27 Z916 27) 51),Z1704,Z2469,Z3318⟩,⟨(R u7 Z1120 7),(R u6 Z1912 6),(R u124 Z2688 124),Z3598⟩⟩,⟨⟨⟨(R u43 (R u27 Z490 27) 43),Z3874,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1412,Z2161,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z749,Z4104,Z749,Z749⟩,(R u63 Z1543 63),Z2357,(R u57 Z3124 57)⟩,⟨Z1000,(R Z1741 u66 66),(R u57 Z2497 57),Z3373⟩,⟨(R u71 Z1156 71),(R u70 Z1949 70),Z2730,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1204,(R u71 Z2004 71),Z2767⟩,⟨⟨(R Z628 u69 69),(R (R Z4024 u12 12) u76 76),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2260,Z2904⟩,⟨⟨Z854,Z4145,Z854,Z854⟩,Z1616,Z2382,(R u63 (R Z3233 u59 59) 63)⟩,⟨(R Z1054 u69 69),Z1836,(R (R Z2589 u113 113) u122 122),Z3488⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3784,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1275,Z2051,Z2792⟩,⟨⟨(R u70 Z668 70),Z4049,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,Z2311,(R u57 Z2928 57)⟩,⟨Z889,(R u1 Z1647 1),(R (R Z2434 u107 107) u127 127),(R u124 Z3301 124)⟩,⟨(R u70 Z1093 70),(R Z1875 u5 5),(R u51 Z2650 51),Z3568⟩⟩,⟨⟨⟨Z440,Z3830,Z440,Z440⟩,(R u27 Z1336 27),Z2124,(R u51 Z2813 51)⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,Z2337,(R u124 Z3097 124)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R Z1715 u2 2),Z2475,Z3323⟩,⟨(R u7 Z1127 7),(R u6 Z1920 6),(R u124 Z2693 124),Z3615⟩⟩,⟨⟨⟨(R (R (R (R Z525 u67 67) u76 76) u91 91) u107 107),Z3878,(R (R (R (R Z525 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z525 u67 67) u76 76) u91 91) u107 107)⟩,(R (R Z1422 u76 76) u91 91),(R (R Z2168 u105 105) u122 122),Z2881⟩,⟨⟨Z769,Z4109,Z769,Z769⟩,(R u63 Z1550 63),Z2361,Z3179⟩,⟨Z1004,(R Z1745 u66 66),(R u57 Z2505 57),Z3380⟩,⟨Z1170,Z1958,(R (R Z2748 u113 113) u125 125),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3756,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1213 u72 72),Z2023,Z2776⟩,⟨⟨(R u6 Z638 6),(R (R Z4030 u12 12) u76 76),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1485,(R (R Z2271 u76 76) u107 107),Z2909⟩,⟨⟨Z863,Z4158,Z863,Z863⟩,Z1621,(R u63 (R u43 Z2388 43) 63),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u6 Z1060 6),Z1842,(R u51 Z2600 51),Z3509⟩⟩,⟨⟨⟨Z368,Z3791,Z368,Z368⟩,Z1294,(R Z2061 u72 72),Z2797⟩,⟨⟨(R u70 Z676 70),Z4054,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,(R (R Z2325 u105 105) u125 125),(R u57 Z2953 57)⟩,⟨(R Z896 u66 66),(R u1 Z1659 1),Z2450,Z3305⟩,⟨(R u70 Z1100 70),Z1886,(R u51 Z2657 51),Z3575⟩⟩,⟨⟨⟨Z454,Z3839,Z454,Z454⟩,(R (R u27 Z1346 27) u59 59),Z2138,(R u63 Z2820 63)⟩,⟨⟨(R u71 Z721 71),Z4091,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2342,(R u57 Z3110 57)⟩,⟨Z972,Z1722,Z2483,Z3335⟩,⟨(R u71 Z1142 71),(R u6 Z1925 6),Z2707,Z3632⟩⟩,⟨⟨⟨(R Z601 u5 5),Z3882,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1450,(R u43 Z2183 43),Z2887⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4116,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1563,Z2366,Z3183⟩,⟨(R Z1027 u5 5),(R u51 (R u43 Z1754 43) 51),Z2548,Z3386⟩,⟨Z1178,(R u7 Z1973 7),Z2753,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3762,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1223 57),(R Z2034 u8 8),Z2783⟩,⟨⟨(R u6 Z647 6),Z4036,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1490,Z2283,(R u57 Z2916 57)⟩,⟨Z873,Z1634,(R u63 (R u43 Z2394 43) 63),(R u63 Z3268 63)⟩,⟨(R u6 Z1071 6),Z1848,(R u51 Z2610 51),Z3521⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3806,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2072 57),Z2803⟩,⟨⟨Z686,Z4059,Z686,Z686⟩,Z1513,Z2329,(R u124 (R u123 Z3083 123) 124)⟩,⟨(R u27 Z903 27),(R (R Z1687 u105 105) u113 113),Z2464,(R u124 Z3309 124)⟩,⟨Z1110,(R Z1900 u69 69),(R u124 Z2684 124),Z3589⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3861,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R u27 Z1376 27),Z2142,Z2835⟩,⟨⟨(R u71 Z730 71),Z4097,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1535 27),Z2348,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z981,Z1730,Z2487,Z3351⟩,⟨(R u71 Z1150 71),(R u70 Z1941 70),Z2723,Z3653⟩⟩,⟨⟨⟨Z612,Z3886,Z612,Z612⟩,Z1456,(R (R u43 Z2194 43) u59 59),Z2893⟩,⟨⟨(R u1 Z811 1),Z4132,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1586 u91 91) u127 127),Z2371,Z3204⟩,⟨Z1037,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2565,Z3417⟩,⟨Z1190,Z1979,Z2758,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1198,(R u71 Z2000 71),Z2764⟩,⟨⟨Z622,(R (R Z4020 u12 12) u76 76),Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),(R u43 Z2225 43),Z2901⟩,⟨⟨Z845,Z4140,Z845,Z845⟩,Z1610,Z2378,(R Z3210 u122 122)⟩,⟨Z1048,Z1814,Z2583,Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3780,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),Z2045,Z2788⟩,⟨⟨(R u70 Z661 70),Z4043,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,Z2302,(R u57 Z2925 57)⟩,⟨Z882,Z1639,Z2410,Z3279⟩,⟨(R u70 Z1086 70),Z1860,(R (R u51 Z2620 51) u59 59),Z3563⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3827,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u27 Z1325 27),(R u57 Z2081 57),(R u63 Z2808 63)⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,Z2334,(R u124 (R u123 Z3088 123) 124)⟩,⟨Z925,Z1705,Z2470,Z3319⟩,⟨(R u7 Z1122 7),(R u6 Z1914 6),(R u124 Z2690 124),Z3602⟩⟩,⟨⟨⟨(R u43 (R u27 Z493 27) 43),Z3875,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u124 Z1414 124),(R (R Z2164 u105 105) u122 122),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z755,Z4105,Z755,Z755⟩,(R u63 Z1544 63),Z2358,Z3158⟩,⟨Z1001,(R Z1742 u66 66),(R u57 (R u51 Z2499 51) 57),Z3375⟩,⟨Z1158,(R u70 Z1950 70),Z2736,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1207,Z2005,Z2768⟩,⟨⟨(R Z630 u69 69),(R (R Z4025 u12 12) u76 76),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,(R u124 Z2261 124),Z2906⟩,⟨⟨Z856,Z4148,Z856,Z856⟩,Z1617,(R u43 Z2383 43),(R u63 (R Z3234 u59 59) 63)⟩,⟨(R Z1055 u69 69),Z1837,(R Z2590 u113 113),Z3491⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3786,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1291,Z2054,Z2793⟩,⟨⟨(R u70 Z670 70),Z4050,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1502,Z2317,(R (R u57 Z2929 57) u59 59)⟩,⟨(R Z892 u66 66),(R u1 Z1650 1),Z2435,(R u124 Z3302 124)⟩,⟨(R u70 Z1095 70),Z1879,(R u51 Z2651 51),Z3570⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3833,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,(R u27 Z1339 27),Z2126,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z706 7),Z4086,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,Z2339,(R u124 Z3098 124)⟩,⟨Z951,(R Z1716 u2 2),Z2476,Z3327⟩,⟨(R u7 Z1129 7),(R u6 Z1921 6),(R Z2696 u115 115),Z3616⟩⟩,⟨⟨⟨Z580,Z3879,Z580,Z580⟩,Z1428,(R Z2169 u122 122),Z2883⟩,⟨⟨Z775,Z4111,Z775,Z775⟩,(R u63 (R u27 Z1552 27) 63),Z2362,Z3180⟩,⟨Z1013,Z1746,(R u57 Z2506 57),Z3382⟩,⟨Z1172,(R u7 Z1967 7),(R Z2750 u125 125),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3758,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1214 u72 72),Z2025,Z2780⟩,⟨⟨(R u6 Z641 6),Z4032,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,Z2276,Z2910⟩,⟨⟨(R Z866 u2 2),Z4160,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1624,(R u43 Z2389 43),Z3264⟩,⟨(R u6 Z1063 6),Z1843,(R u51 Z2601 51),Z3515⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3792,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1307,(R Z2063 u72 72),Z2800⟩,⟨⟨(R u70 Z677 70),Z4055,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,(R Z2326 u125 125),(R u57 Z2954 57)⟩,⟨(R Z897 u66 66),(R u65 Z1670 65),Z2456,Z3306⟩,⟨(R u70 Z1102 70),Z1889,Z2659,Z3577⟩⟩,⟨⟨⟨Z457,Z3840,Z457,Z457⟩,(R (R u27 Z1347 27) u59 59),Z2139,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2343,(R u57 Z3111 57)⟩,⟨Z973,Z1724,Z2484,Z3337⟩,⟨(R u71 Z1144 71),(R u70 Z1935 70),Z2713,Z3635⟩⟩,⟨⟨⟨(R Z602 u5 5),Z3883,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1451,(R u43 Z2185 43),Z2888⟩,⟨⟨(R u1 Z795 1),Z4118,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1582 u91 91) u127 127),Z2367,Z3184⟩,⟨Z1032,(R u51 (R u43 Z1760 43) 51),Z2562,Z3388⟩,⟨Z1181,(R u7 Z1976 7),Z2754,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3763,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),(R Z2035 u8 8),Z2784⟩,⟨⟨(R u6 Z648 6),Z4037,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1491,Z2285,(R u57 Z2917 57)⟩,⟨Z875,Z1635,(R u63 Z2396 63),(R u63 Z3272 63)⟩,⟨(R u6 Z1073 6),Z1849,(R (R u51 Z2615 51) u59 59),Z3522⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3816,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2074 57),Z2804⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,Z2330,(R u124 (R u123 Z3084 123) 124)⟩,⟨(R u51 Z905 51),Z1693,Z2465,Z3310⟩,⟨(R u7 Z1113 7),(R Z1901 u69 69),Z2685,Z3591⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3866,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R u27 Z1377 27),Z2143,Z2836⟩,⟨⟨(R u71 Z732 71),Z4098,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1538 63),Z2351,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z985,Z1731,(R u57 (R u51 Z2490 51) 57),Z3352⟩,⟨(R u71 Z1152 71),(R u70 Z1944 70),Z2724,Z3654⟩⟩,⟨⟨⟨Z613,(R (R Z4015 u12 12) u76 76),Z613,Z613⟩,Z1457,(R (R u43 Z2195 43) u59 59),Z2896⟩,⟨⟨(R u65 Z821 65),Z4133,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2372,(R (R Z3205 u122 122) u125 125)⟩,⟨Z1039,(R (R (R Z1797 u67 67) u107 107) u115 115),Z2566,Z3420⟩,⟨Z1191,(R u71 Z1988 71),Z2759,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3733,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1200,(R u71 Z2002 71),Z2765⟩,⟨⟨Z625,(R (R Z4021 u12 12) u76 76),Z625,Z625⟩,(R Z1478 u125 125),(R u43 Z2228 43),Z2902⟩,⟨⟨Z847,Z4142,Z847,Z847⟩,Z1612,Z2380,(R u63 Z3219 63)⟩,⟨(R Z1051 u69 69),Z1820,Z2586,Z3469⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3782,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1269,Z2048,Z2790⟩,⟨⟨(R u70 Z664 70),Z4044,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1497,Z2304,(R u57 Z2926 57)⟩,⟨Z884,Z1640,Z2412,Z3280⟩,⟨(R u70 Z1089 70),Z1869,Z2647,Z3564⟩⟩,⟨⟨⟨Z421,Z3828,Z421,Z421⟩,(R u27 Z1330 27),(R u57 Z2083 57),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u7 Z701 7),Z4082,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1520,Z2335,(R u124 Z3095 124)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1707,Z2471,Z3320⟩,⟨(R u7 Z1124 7),(R u6 Z1915 6),(R u124 Z2691 124),Z3613⟩⟩,⟨⟨⟨(R (R (R Z521 u67 67) u76 76) u91 91),Z3876,(R (R (R Z521 u67 67) u76 76) u91 91),(R (R (R Z521 u67 67) u76 76) u91 91)⟩,(R u124 Z1416 124),(R (R Z2166 u105 105) u122 122),Z2859⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z4106,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,(R u63 (R u27 Z1547 27) 63),Z2359,Z3172⟩,⟨Z1002,(R Z1743 u66 66),(R u57 (R u51 Z2502 51) 57),Z3376⟩,⟨Z1163,(R u70 Z1951 70),Z2742,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3746,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1210 u72 72),Z2011,Z2770⟩,⟨⟨Z633,(R (R Z4027 u12 12) u76 76),Z633,Z633⟩,Z1482,(R u124 Z2263 124),Z2907⟩,⟨⟨Z858,Z4149,Z858,Z858⟩,Z1619,(R u63 Z2385 63),(R u63 Z3235 63)⟩,⟨(R Z1056 u69 69),Z1838,(R (R Z2591 u113 113) u122 122),Z3495⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3787,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1292,(R Z2059 u72 72),Z2794⟩,⟨⟨(R u70 Z673 70),Z4051,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1505,(R (R Z2323 u105 105) u125 125),(R u57 Z2951 57)⟩,⟨(R Z894 u66 66),(R u1 Z1653 1),Z2437,(R u124 Z3303 124)⟩,⟨(R u70 Z1097 70),Z1880,(R u51 Z2653 51),Z3572⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3835,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,(R (R u27 Z1344 27) u59 59),Z2132,(R u63 Z2815 63)⟩,⟨⟨(R u71 Z714 71),Z4088,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,Z2340,(R u124 (R Z3104 u122 122) 124)⟩,⟨Z952,Z1720,Z2479,Z3331⟩,⟨(R u7 Z1130 7),(R u6 Z1923 6),Z2700,Z3619⟩⟩,⟨⟨⟨Z590,Z3880,Z590,Z590⟩,Z1429,(R u43 Z2174 43),Z2884⟩,⟨⟨Z781,Z4114,Z781,Z781⟩,(R u63 (R u27 Z1553 27) 63),Z2363,Z3181⟩,⟨Z1022,(R u43 Z1751 43),Z2541,Z3384⟩,⟨Z1174,(R u7 Z1968 7),(R (R Z2751 u113 113) u125 125),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3759,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1215 u72 72),Z2028,Z2781⟩,⟨⟨(R u6 Z642 6),Z4034,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1487,Z2278,Z2911⟩,⟨⟨(R Z868 u2 2),Z4163,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1625,(R u63 Z2390 63),(R u63 Z3266 63)⟩,⟨(R u6 Z1067 6),Z1846,(R u51 Z2606 51),Z3517⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3803,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1309,(R u57 (R u43 Z2067 43) 57),Z2801⟩,⟨⟨(R u70 Z679 70),Z4056,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1511,(R (R Z2327 u105 105) u125 125),(R u57 Z2955 57)⟩,⟨Z898,(R u65 Z1673 65),Z2458,(R u124 Z3307 124)⟩,⟨(R u70 Z1103 70),Z1892,Z2660,Z3578⟩⟩,⟨⟨⟨Z466,Z3841,Z466,Z466⟩,(R (R u27 Z1348 27) u59 59),Z2140,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R u71 Z727 71),Z4094,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1533,Z2345,(R u57 Z3112 57)⟩,⟨Z974,Z1725,Z2485,Z3339⟩,⟨(R u71 Z1146 71),(R u70 Z1938 70),Z2721,Z3641⟩⟩,⟨⟨⟨Z607,Z3884,Z607,Z607⟩,Z1453,(R (R u43 Z2191 43) u59 59),Z2891⟩,⟨⟨(R u1 Z798 1),Z4119,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1583 u91 91) u127 127),Z2368,Z3198⟩,⟨Z1034,(R u51 (R u43 Z1763 43) 51),Z2563,Z3412⟩,⟨(R Z1184 u8 8),(R u7 Z1977 7),Z2755,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3775,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u27 Z1229 27) 57),Z2040,Z2785⟩,⟨⟨(R u6 Z650 6),Z4039,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1492,Z2297,(R u57 Z2918 57)⟩,⟨Z876,Z1636,(R u63 Z2398 63),(R u63 Z3273 63)⟩,⟨(R u6 Z1074 6),Z1850,(R (R u51 Z2616 51) u59 59),Z3524⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3817,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1319 u89 89) u122 122),(R u57 (R u43 Z2076 43) 57),Z2805⟩,⟨⟨(R u7 Z691 7),Z4077,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2331,(R u124 (R u123 Z3085 123) 124)⟩,⟨(R u51 (R u27 Z907 27) 51),Z1695,Z2466,(R Z3314 u127 127)⟩,⟨(R u7 Z1116 7),(R Z1902 u69 69),Z2686,Z3593⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3868,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R u27 Z1380 27),Z2154,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z735,Z4100,Z735,Z735⟩,(R u27 Z1540 27),Z2353,(R u57 Z3122 57)⟩,⟨Z994,Z1733,(R u57 Z2493 57),Z3353⟩,⟨(R u71 Z1153 71),(R u70 Z1946 70),Z2726,Z3658⟩⟩,⟨⟨⟨Z616,(R (R Z4016 u12 12) u76 76),Z616,Z616⟩,Z1462,(R (R u43 Z2196 43) u59 59),Z2897⟩,⟨⟨(R u65 Z824 65),Z4135,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1589,Z2374,(R (R Z3206 u122 122) u125 125)⟩,⟨Z1041,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2567,Z3441⟩,⟨Z1193,(R u71 Z1993 71),Z2760,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,(R u71 Z2003 71),Z2766⟩,⟨⟨(R Z627 u69 69),(R (R Z4023 u12 12) u76 76),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2234,Z2903⟩,⟨⟨Z849,Z4143,Z849,Z849⟩,Z1614,Z2381,(R u63 (R Z3232 u59 59) 63)⟩,⟨(R Z1053 u69 69),Z1828,(R (R Z2588 u113 113) u122 122),Z3472⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3783,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1274,Z2049,Z2791⟩,⟨⟨(R u70 Z667 70),Z4046,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,Z2306,(R u57 Z2927 57)⟩,⟨Z886,(R u1 Z1644 1),(R (R Z2433 u107 107) u127 127),Z3284⟩,⟨(R u70 Z1091 70),(R Z1874 u5 5),(R u51 Z2648 51),Z3566⟩⟩,⟨⟨⟨Z431,Z3829,Z431,Z431⟩,(R u27 Z1334 27),Z2117,(R u51 Z2812 51)⟩,⟨⟨(R u7 Z703 7),Z4083,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1522,Z2336,(R u124 Z3096 124)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1710,Z2472,Z3321⟩,⟨(R u7 Z1126 7),(R u6 Z1918 6),Z2692,Z3614⟩⟩,⟨⟨⟨(R (R (R (R Z524 u67 67) u76 76) u91 91) u107 107),Z3877,(R (R (R (R Z524 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z524 u67 67) u76 76) u91 91) u107 107)⟩,(R u124 Z1419 124),(R (R Z2167 u105 105) u122 122),Z2880⟩,⟨⟨Z768,Z4108,Z768,Z768⟩,(R u63 Z1549 63),Z2360,Z3178⟩,⟨Z1003,(R Z1744 u66 66),(R u57 (R u51 Z2503 51) 57),Z3378⟩,⟨Z1168,Z1952,(R (R Z2747 u113 113) u125 125),Z3686⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3749,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R Z1212 u72 72),Z2019,Z2771⟩,⟨⟨(R u6 Z635 6),(R (R Z4028 u12 12) u76 76),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1483,(R u124 Z2266 124),Z2908⟩,⟨⟨Z860,Z4151,Z860,Z860⟩,Z1620,(R u43 Z2387 43),(R u63 (R Z3236 u59 59) 63)⟩,⟨Z1057,Z1839,(R (R Z2592 u113 113) u122 122),Z3508⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3789,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1293,(R Z2060 u72 72),Z2796⟩,⟨⟨(R u70 Z674 70),Z4052,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1508,(R Z2324 u105 105),(R u57 Z2952 57)⟩,⟨(R Z895 u66 66),(R u1 Z1656 1),Z2438,Z3304⟩,⟨(R u70 Z1099 70),Z1883,(R u51 Z2654 51),Z3574⟩⟩,⟨⟨⟨Z453,Z3837,Z453,Z453⟩,(R (R u27 Z1345 27) u59 59),Z2135,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u71 Z720 71),Z4090,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,Z2341,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z955,Z1721,Z2482,Z3333⟩,⟨(R u71 Z1139 71),(R u6 Z1924 6),Z2706,Z3620⟩⟩,⟨⟨⟨Z599,Z3881,Z599,Z599⟩,Z1430,(R u43 Z2179 43),Z2886⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4115,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1562,Z2365,Z3182⟩,⟨(R Z1025 u5 5),(R u51 Z1752 51),Z2547,Z3385⟩,⟨Z1176,(R u7 Z1971 7),(R (R Z2752 u113 113) u125 125),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3760,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2033 u8 8),Z2782⟩,⟨⟨(R u6 Z644 6),Z4035,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1488,Z2280,(R u57 Z2915 57)⟩,⟨Z872,Z1630,(R u63 Z2392 63),(R u63 Z3267 63)⟩,⟨(R u6 Z1069 6),Z1847,(R u51 Z2607 51),Z3519⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3805,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1312,(R u57 Z2070 57),Z2802⟩,⟨⟨Z682,Z4058,Z682,Z682⟩,Z1512,(R (R Z2328 u105 105) u125 125),(R u57 Z2956 57)⟩,⟨(R u27 Z900 27),(R u65 Z1679 65),Z2459,(R u124 Z3308 124)⟩,⟨Z1105,Z1895,Z2663,Z3579⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3854,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1375,Z2141,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u71 Z729 71),Z4095,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2346,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z975,Z1727,Z2486,Z3341⟩,⟨(R u71 Z1148 71),(R u70 Z1940 70),Z2722,Z3652⟩⟩,⟨⟨⟨Z610,Z3885,Z610,Z610⟩,Z1454,(R (R u43 Z2193 43) u59 59),Z2892⟩,⟨⟨(R u1 Z806 1),Z4121,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1585 u91 91) u127 127),Z2369,Z3199⟩,⟨Z1035,Z1773,Z2564,Z3415⟩,⟨(R Z1187 u8 8),(R u7 Z1978 7),Z2757,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3776,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 (R u27 Z1231 27) 57),Z2042,Z2786⟩,⟨⟨(R u6 Z651 6),Z4040,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1493,Z2299,(R u57 Z2923 57)⟩,⟨Z878,Z1637,(R u63 (R u43 Z2399 43) 63),(R u63 Z3274 63)⟩,⟨(R u6 Z1076 6),Z1851,(R (R u51 Z2618 51) u59 59),Z3545⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3823,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),(R u57 (R u43 Z2078 43) 57),Z2806⟩,⟨⟨(R u7 Z694 7),Z4078,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2332,(R u124 (R u123 Z3086 123) 124)⟩,⟨(R u51 (R u27 Z913 27) 51),Z1701,Z2468,Z3317⟩,⟨(R u7 Z1118 7),(R u6 Z1909 6),(R u124 Z2687 124),Z3596⟩⟩,⟨⟨⟨Z474,Z3873,Z474,Z474⟩,Z1386,Z2158,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,(R u63 (R u27 Z1541 27) 63),Z2356,(R u57 Z3123 57)⟩,⟨Z999,Z1736,(R u57 Z2496 57),Z3372⟩,⟨(R u71 Z1155 71),(R u70 Z1947 70),Z2729,Z3661⟩⟩,⟨⟨⟨Z618,(R (R Z4018 u12 12) u76 76),Z618,Z618⟩,Z1468,Z2223,Z2898⟩,⟨⟨(R u65 Z830 65),Z4136,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1598,Z2376,(R (R Z3207 u122 122) u125 125)⟩,⟨Z1043,Z1799,Z2579,Z3443⟩,⟨Z1194,(R u71 Z1994 71),Z2761,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1472989 ok1472989)
