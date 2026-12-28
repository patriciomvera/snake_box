import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s2223141 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136902151184565) (lf 7181492323) (lf 3490133)) (node (lf 47832446984211) (lf 13624729795) (lf 1071986469458493610) (lf 14228168788)) (node (lf 55528894308389) (lf 14832738507) (lf 8523800679) (lf 100066832859176)) (node (lf 12819243183) (lf 66526963769369) (lf 3482023) (lf 125357748158536))) (node (node (lf 1122437) (lf 1548349) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 7969822190145161560200) (lf 8412670172895966150788) (lf 1135037413930598572) (lf 10201653272)) (node (lf 100617059377319) (lf 16040714443) (lf 8523833435) (lf 12080382004)) (node (lf 864788446912512144) (lf 122610245001371) (lf 3244315) (lf 125358687682646))) (node (node (lf 9887797121271134814212) (lf 9298010295745849426076) (lf 62129454243913) (lf 3424627)) (node (lf 10805813403) (lf 8486466157489704943750) (lf 140203773485231) (lf 917511)) (node (lf 8560118009301034123400) (lf 1744981) (lf 140203706269886) (lf 128655075131446)) (node (lf 93696104730989123407855638) (lf 121510733455565) (lf 3473717) (lf 16643981408))) (node (node (lf 663569) (lf 140200551833775) (lf 128108608430249) (lf 3441021)) (node (lf 14966579351) (lf 58829979623499) (lf 1007699) (lf 16644186232)) (node (lf 7315234853) (lf 1777753) (lf 8389533761) (lf 139650460008506)) (node (lf 66524279136297) (lf 52232909938719) (lf 3162439) (lf 138554169589866)))) (node (node (node (lf 1204359) (lf 136901614182553) (lf 7181459491) (lf 3473751)) (node (lf 118208171548823) (lf 55531042054213) (lf 62129722712165) (lf 1089632)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 7986798647) (lf 117659019165736)) (node (lf 16040452267) (lf 136903762043033) (lf 3211529) (lf 117661971955796))) (node (node (lf 1105927) (lf 68723570860085) (lf 131407143297191) (lf 3359079)) (node (lf 50031738740763) (lf 47834057990211) (lf 69826572574827) (lf 12482723847)) (node (lf 127005875298467) (lf 8781650092566125297862) (lf 8255135803) (lf 136351522422836)) (node (lf 3557187603) (lf 120960977551514) (lf 3211553) (lf 136353804124246))) (node (node (lf 1679533) (lf 106115691405495) (lf 66528037642341) (lf 3252619)) (node (lf 14832378013) (lf 128106595147973) (lf 1144045712696983726) (lf 16912449543)) (node (lf 58827831877675) (lf 12544200349672429731860) (lf 8523849825) (lf 139650191573046)) (node (lf 104465954168998) (lf 139103053766813) (lf 3408183) (lf 128658162139236))) (node (node (lf 1812111379) (lf 106115691421881) (lf 136904835670185) (lf 1105925)) (node (lf 106113677910169) (lf 12175328513094859710530) (lf 13651140118577370775602) (lf 98966247473176)) (node (lf 12684992683) (lf 48934106603545) (lf 8120967233) (lf 12885688384)) (node (lf 66524816023605) (lf 140202699612319) (lf 3375433) (lf 17046683760)))) (node (node (node (lf 1597587) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 3391835)) (node (lf 6715326495144419672198) (lf 117111478853827) (lf 59930565189677) (lf 917509)) (node (lf 56627600613411) (lf 5436465223) (lf 16712016057) (lf 136350717116456)) (node (lf 8781505959783715651750) (lf 1117012018962530504) (lf 3326221) (lf 126458065109076))) (node (node (lf 581639) (lf 106115557187741) (lf 127558852591782) (lf 3359083)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 62129856897071) (lf 14228185172)) (node (lf 8486322024707362447494) (lf 114912858317001) (lf 16980353213) (lf 105565330604086)) (node (lf 33538661834789) (lf 68725987057755) (lf 3326245) (lf 128657491050586))) (node (node (lf 1433735) (lf 106115691372703) (lf 66527500738601) (lf 3449251)) (node (lf 6375596059) (lf 128106595131529) (lf 62129856946225) (lf 12080783412)) (node (lf 102816082665643) (lf 103367511432038939215151174) (lf 8523817025) (lf 119859250413626)) (node (lf 104465886920854) (lf 1826911) (lf 3440955) (lf 139653278580836))) (node (node (lf 46732801122323) (lf 869299194305052832) (lf 1117020815994978472) (lf 1187973)) (node (lf 87650737709102135901454371) (lf 129207314800843) (lf 2039989) (lf 117657945423896)) (node (lf 15906218149) (lf 48934106505241) (lf 3195139) (lf 12885819456)) (node (lf 136901614297269) (lf 1144036915261587614) (lf 3244363) (lf 136901614297269)))) (node (node (node (lf 73733) (lf 104466222637226) (lf 15638241477) (lf 3440993)) (node (lf 6789122479188201341064) (lf 125907840344261) (lf 139104127639781) (lf 16912449541)) (node (lf 56628003266595) (lf 14027448523) (lf 8389615723) (lf 102266661453876)) (node (lf 106114751783085) (lf 104576584825608357357961242) (lf 3326223) (lf 138552693194836))) (node (node (lf 1630343) (lf 139101174472885) (lf 66527500755045) (lf 3441009)) (node (lf 981871590655615122) (lf 127008023044291) (lf 140203773485287) (lf 1106016)) (node (lf 89464347826477860678565896) (lf 5704933395) (lf 140203773386943) (lf 119858981978166)) (node (lf 11363446580124630417428) (lf 51133398294557) (lf 3195179) (lf 15301640288))) (node (node (lf 1695919) (lf 105015911309487) (lf 136904835916005) (lf 3187075)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 974947) (lf 1187936)) (node (lf 129205167055019) (lf 122060287959238) (lf 8389599345) (lf 128655343566906)) (node (lf 31339772813337) (lf 53332690001999) (lf 3408193) (lf 138553901154406))) (node (node (lf 7822230220957683957892) (lf 5033730115) (lf 131407546245291) (lf 12214902838)) (node (lf 1351717) (lf 1679437) (lf 8523817079) (lf 10201464856)) (node (lf 7449485359) (lf 66526426865737) (lf 3326211) (lf 116561655005256)) (node (lf 101717107875993) (lf 6913040483) (lf 3375445) (lf 101717107875993))))) (node (node (node (node (lf 1204357) (lf 106115288604825) (lf 6913024067) (lf 3539285)) (node (lf 47832447049751) (lf 111063963566275) (lf 129758144315562) (lf 14362386518)) (node (lf 55528894341157) (lf 15906480331) (lf 8523800663) (lf 102265856147496)) (node (lf 16040468655) (lf 119311441764505) (lf 3514795) (lf 13422690376))) (node (node (lf 1220741) (lf 35738222026805) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 1269787) (lf 8412670172896167501956) (lf 1135037413527748780) (lf 11275395112)) (node (lf 127005338443943) (lf 14966972615) (lf 8523833403) (lf 125356405981236)) (node (lf 3691421747) (lf 122060556427466) (lf 3277083) (lf 126458199326806))) (node (node (lf 1286277) (lf 1564735) (lf 62129454243881) (lf 3473779)) (node (lf 12684861595) (lf 1646665) (lf 140203773452495) (lf 1106032)) (node (lf 8560118009301034107016) (lf 46734814781461) (lf 140203706269886) (lf 12214730806)) (node (lf 93696104703966975552176150) (lf 139103053766869) (lf 3506485) (lf 16912449632))) (node (node (lf 1319057) (lf 140200551833759) (lf 136904835899593) (lf 3473789)) (node (lf 14966841503) (lf 58829979639883) (lf 811091) (lf 16912449553)) (node (lf 7315365933) (lf 53332287348821) (lf 8389402689) (lf 109964048269376)) (node (lf 66524279136281) (lf 122610245099727) (lf 3211591) (lf 139653681234026)))) (node (node (node (lf 1335431) (lf 9150449853405299277976) (lf 1876069) (lf 3490135)) (node (lf 118209782161559) (lf 55531042086981) (lf 68727060930667) (lf 15301910628)) (node (lf 8412526040113556504708) (lf 15906611405) (lf 7986667575) (lf 11275075624)) (node (lf 12819226791) (lf 119311307448473) (lf 3178765) (lf 119860995244116))) (node (node (lf 73735) (lf 68723839311925) (lf 130857454854342) (lf 3408231)) (node (lf 50031738707987) (lf 56630687883331) (lf 62129856929839) (lf 12483354682)) (node (lf 127005875364007) (lf 1712209) (lf 2072701) (lf 138550545711156)) (node (lf 3959873587) (lf 122060489179290) (lf 3277089) (lf 138552827412566))) (node (node (lf 918828892453732484) (lf 106115691405487) (lf 62129454227529) (lf 3375481)) (node (lf 14832345237) (lf 128107668906183) (lf 1076488969238724782) (lf 16912539772)) (node (lf 58827831894059) (lf 12544182333624451366932) (lf 8523849793) (lf 109963645616186)) (node (lf 104465954168982) (lf 139103053717709) (lf 3473719) (lf 15301738596))) (node (node (lf 82814444134824463330082835) (lf 106115557105825) (lf 1117020816129425608) (lf 1089543)) (node (lf 106113677893785) (lf 129206509478091) (lf 2072825) (lf 100065759117336)) (node (lf 15906218155) (lf 53332287348809) (lf 7584096321) (lf 125357211287616)) (node (lf 31339638497305) (lf 140202699579599) (lf 3408201) (lf 138555109113976)))) (node (node (node (lf 1597603) (lf 105016045559963) (lf 13134568224772871192612) (lf 3440987)) (node (lf 7895918115861830975622) (lf 125907840311491) (lf 68727060930661) (lf 1089648)) (node (lf 56628003282983) (lf 5302214727) (lf 16711884985) (lf 138549740404776)) (node (lf 1450033) (lf 1117012018962530456) (lf 3162383) (lf 128657088397396))) (node (node (lf 1122439) (lf 139101174472891) (lf 130857387475110) (lf 3441003)) (node (lf 120409073901723) (lf 127007083520195) (lf 69826438324327) (lf 14362402902)) (node (lf 8486322024707295297670) (lf 114912791199888) (lf 139104060407996) (lf 109963377180726)) (node (lf 31339638464533) (lf 53332555816989) (lf 3375401) (lf 14630649946))) (node (node (lf 1695879) (lf 140200686117047) (lf 57731139051561) (lf 3473785)) (node (lf 4228112407) (lf 128107668971721) (lf 7584161873) (lf 12215001142)) (node (lf 129204227498147) (lf 103367511432038939215151126) (lf 8523751521) (lf 12483035194)) (node (lf 1515577) (lf 53332690034775) (lf 3522875) (lf 128658296356966))) (node (node (lf 46732801155093) (lf 869299194036617376) (lf 1925227) (lf 10201636888)) (node (lf 11476967587) (lf 129207314768067) (lf 2072805) (lf 10201333784)) (node (lf 15906349229) (lf 53332287332425) (lf 3219847) (lf 136352327729216)) (node (lf 106115288719529) (lf 6510338141) (lf 3342667) (lf 106115288719529)))) (node (node (node (lf 172037) (lf 104466222637210) (lf 128108474179749) (lf 3514795)) (node (lf 7969714099905612644488) (lf 7822338331541218279556) (lf 139104127639757) (lf 16912523388)) (node (lf 56628540137507) (lf 14966989007) (lf 8389615707) (lf 105565196386356)) (node (lf 106114751783081) (lf 104576584816600607743361050) (lf 3522835) (lf 139652204838996))) (node (node (lf 79791760533807327459983364) (lf 139101174472877) (lf 57731273498697) (lf 3482023)) (node (lf 2214830107) (lf 127008023109831) (lf 131407411994831) (lf 15301927012)) (node (lf 128104447402149) (lf 6107619411) (lf 17114710238) (lf 12214599734)) (node (lf 34638441930775) (lf 53332555767885) (lf 3375405) (lf 15435874400))) (node (node (lf 927837191354318982) (lf 140200551866551) (lf 128108608659657) (lf 3219847)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 974931) (lf 917521)) (node (lf 129205167022243) (lf 122060287959190) (lf 8389599329) (lf 12483166266)) (node (lf 66524279136309) (lf 69825498701911) (lf 3547567) (lf 139653412798566))) (node (node (lf 1237015) (lf 5033746499) (lf 131407411765419) (lf 12483338298)) (node (lf 55528088969251) (lf 5167996997) (lf 8121147495) (lf 136349643374616)) (node (lf 4228243495) (lf 48933972287513) (lf 3350935) (lf 117661166649416)) (node (lf 136901614297257) (lf 7181475939) (lf 3391829) (lf 136901614297257))))) (node (node (node (node (lf 1335429) (lf 136902151184553) (lf 6913024035) (lf 3359063)) (node (lf 100615582834835) (lf 1613893) (lf 130857655943338) (lf 14630821978)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 8523800631) (lf 105564391079976)) (node (lf 11745452199) (lf 136903762043081) (lf 3547567) (lf 136352864600136))) (node (node (lf 1351813) (lf 33539064504365) (lf 108203214755541699262988326) (lf 3506533)) (node (lf 50029725442067) (lf 1630279) (lf 1957999) (lf 12080701492)) (node (lf 127005875314855) (lf 16040714439) (lf 8255266907) (lf 128654940913716)) (node (lf 3959857203) (lf 999920078253801626) (lf 3375389) (lf 128657222615126))) (node (node (lf 1417373) (lf 35738356244535) (lf 66527500754985) (lf 3506547)) (node (lf 14832345243) (lf 44535120453701) (lf 140203773452463) (lf 16643981319)) (node (lf 1400875) (lf 51132995510293) (lf 8523849849) (lf 136351656640566)) (node (lf 105015777091751) (lf 121510733455517) (lf 3522869) (lf 17046683744))) (node (node (lf 1450129) (lf 1581121) (lf 136904835899561) (lf 3383707)) (node (lf 1318945) (lf 58829979607107) (lf 811059) (lf 16912621692)) (node (lf 90673421238059478307651620) (lf 48934106603593) (lf 8121098337) (lf 116561118134336)) (node (lf 35737953542185) (lf 140202699612375) (lf 3227975) (lf 16643981424)))) (node (node (node (lf 1597575) (lf 1531963) (lf 13134568226422340206660) (lf 3539287)) (node (lf 118209782145171) (lf 97926681079912863791333380) (lf 68726792478821) (lf 15436128358)) (node (lf 8412526040113757855876) (lf 8707854109071898132676) (lf 2039929) (lf 125355600674856)) (node (lf 16040452263) (lf 136903762026649) (lf 3195149) (lf 14227865684))) (node (node (lf 188423) (lf 106115557187765) (lf 130857454854310) (lf 3424615)) (node (lf 10404224882845128286226) (lf 56630687948871) (lf 69826572574823) (lf 12886007872)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 8389500989) (lf 139650057355316)) (node (lf 3691405347) (lf 1810525) (lf 3424547) (lf 139652339056726))) (node (node (lf 9961593105864873607174) (lf 140200686117051) (lf 62129454227497) (lf 3408249)) (node (lf 14832607389) (lf 128107132035269) (lf 1144045712696787118) (lf 17046757502)) (node (lf 58827831861283) (lf 14832804037) (lf 8523817073) (lf 116560715481146)) (node (lf 101167352037526) (lf 995415378645057692) (lf 3522871) (lf 136354743648356))) (node (node (lf 10403111059) (lf 869299194305118384) (lf 1117020816129425576) (lf 1106053)) (node (lf 725166411895472272) (lf 129207314784459) (lf 2040037) (lf 109961363914776)) (node (lf 12685025453) (lf 66526963769431) (lf 3162371) (lf 126456722931776)) (node (lf 66524279119913) (lf 140202699579551) (lf 3457353) (lf 139654620758136)))) (node (node (node (lf 873787397950718084) (lf 103916399583387) (lf 13134568226422339960868) (lf 3490139)) (node (lf 7896026205551422750854) (lf 125908377182403) (lf 62129722662989) (lf 16643981317)) (node (lf 56628540153895) (lf 6375989319) (lf 136904768684216) (lf 139649252048936)) (node (lf 62126769446953) (lf 1794139) (lf 3211535) (lf 14227996756))) (node (node (lf 1237127) (lf 139100906021037) (lf 1908841) (lf 3457387)) (node (lf 120409073868947) (lf 127007486189767) (lf 61030076833871) (lf 14630838362)) (node (lf 1384489) (lf 5839167571) (lf 2089087) (lf 116560447045686)) (node (lf 11363464596172608782372) (lf 51133398294605) (lf 3408169) (lf 136354072559706))) (node (node (lf 1433759) (lf 140200686117039) (lf 66528037642313) (lf 3506553)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 111225344864161882050265136) (lf 12482723857)) (node (lf 129205167038635) (lf 103367511405016791359471638) (lf 8523751489) (lf 125356808634426)) (node (lf 35737953558581) (lf 69825498701915) (lf 3277119) (lf 15435956326))) (node (node (lf 46732801187861) (lf 869298094524989600) (lf 109412288176133265261609034) (lf 11275378728)) (node (lf 11476983971) (lf 981897982156300482) (lf 2072789) (lf 125354526933016)) (node (lf 8707709976289488486564) (lf 66526963769429) (lf 3227907) (lf 138551351017536)) (node (lf 106115288719513) (lf 53332690018337) (lf 3178833) (lf 106115288719513)))) (node (node (node (lf 303109) (lf 103366643761306) (lf 1892455) (lf 3375461)) (node (lf 7969822186296669536392) (lf 8412634141899923931268) (lf 139104127639725) (lf 17046741118)) (node (lf 56628540203047) (lf 13893198023) (lf 8389615675) (lf 116560312827956)) (node (lf 106114751766697) (lf 122610379350219) (lf 3178773) (lf 119861129461846))) (node (node (lf 110512261243017) (lf 139101174472861) (lf 57731273498665) (lf 3359091)) (node (lf 1946378261) (lf 7896134315035445444742) (lf 131407411994799) (lf 15436144742)) (node (lf 6789194545579406164104) (lf 5839151171) (lf 17114710206) (lf 125356540198966)) (node (lf 31339772698647) (lf 68725987057749) (lf 3375413) (lf 15704342624))) (node (node (lf 139273) (lf 140200551866543) (lf 136904835915977) (lf 3375485)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 974899) (lf 1187952)) (node (lf 837765199746654370) (lf 118761685827734) (lf 8389599297) (lf 136351925076026)) (node (lf 66524816023607) (lf 53332690001951) (lf 3195205) (lf 15704391786))) (node (node (lf 47832447000599) (lf 13356277955) (lf 130857723322570) (lf 12885991488)) (node (lf 55528894275619) (lf 14027432139) (lf 8121147479) (lf 138548666662936)) (node (lf 7449468967) (lf 66526426865689) (lf 3416479) (lf 119860189937736)) (node (lf 136901614297241) (lf 6778806339) (lf 3424597) (lf 136901614297241))))) (node (node (node (node (lf 1597573) (lf 136902151184537) (lf 7181459523) (lf 3408215)) (node (lf 100615985504407) (lf 55531042021443) (lf 1941613) (lf 786437)) (node (lf 125905692598437) (lf 14832771277) (lf 7986798679) (lf 116559507521576)) (node (lf 12819226795) (lf 119311441666201) (lf 3383707) (lf 138551887888456))) (node (node (lf 1613957) (lf 33539064504349) (lf 131407277777063) (lf 3539301)) (node (lf 50031738724379) (lf 56630687899719) (lf 62129856929895) (lf 12214919222)) (node (lf 127005338427555) (lf 16040845519) (lf 8255266875) (lf 12080513076)) (node (lf 3557187619) (lf 122060556427418) (lf 3178785) (lf 14362214486))) (node (node (lf 1679517) (lf 96114251527134608856825886) (lf 57731273269289) (lf 3539315)) (node (lf 10805813397) (lf 99135754527527676485877828) (lf 1144045712696983758) (lf 16644104312)) (node (lf 25841543503907) (lf 12544200349672429731908) (lf 8523849841) (lf 138550679928886)) (node (lf 105015642742935) (lf 139103053766861) (lf 3359031) (lf 126459138850916))) (node (node (lf 1712273) (lf 96716463925156082222497824) (lf 128108474212521) (lf 3408255)) (node (lf 87045020344130017658339344) (lf 12175256455500821782594) (lf 679987) (lf 92369177608216)) (node (lf 11611234469) (lf 66526426882133) (lf 8121098305) (lf 117660629778496)) (node (lf 35737953542169) (lf 140202699612367) (lf 3342663) (lf 16912449648)))) (node (node (node (lf 1335443) (lf 94905178124558541550665770) (lf 13134568226422340206628) (lf 3359067)) (node (lf 118209782210711) (lf 112713432342723) (lf 59930565189709) (lf 15704563818)) (node (lf 1368103) (lf 1695823) (lf 13872496543862660726840) (lf 11275206696)) (node (lf 16040583343) (lf 136903761928345) (lf 3244301) (lf 125358553464916))) (node (node (lf 319495) (lf 106115557187757) (lf 1071984270166769830) (lf 3457383)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 62129856897103) (lf 13422878792)) (node (lf 8486285992611741450374) (lf 101553901283135817486237712) (lf 14020088513050138345532) (lf 102266795671606)) (node (lf 1482805) (lf 53332555817045) (lf 3522851) (lf 14630518874))) (node (node (lf 1302663) (lf 106115691372719) (lf 66527500738633) (lf 3424633)) (node (lf 1302559) (lf 128107668906181) (lf 1144045712428351662) (lf 10201735192)) (node (lf 10994520702001000833058) (lf 1761367) (lf 8523817057) (lf 117660227125306)) (node (lf 855785096552431766) (lf 1135028616360984732) (lf 3359035) (lf 138553766936676))) (node (node (lf 1220629) (lf 869299194305118368) (lf 1049465172316979368) (lf 1089553)) (node (lf 864779649745649808) (lf 129206509461699) (lf 2040021) (lf 116558433779736)) (node (lf 12684992677) (lf 53332287348761) (lf 3187075) (lf 128655746220096)) (node (lf 66524279119897) (lf 1004422578034032798) (lf 3195211) (lf 139654889193596)))) (node (node (node (lf 1089541) (lf 105015911211163) (lf 130307766132933) (lf 3408225)) (node (lf 1253401) (lf 117111747322053) (lf 62129722662957) (lf 16644087928)) (node (lf 30239724199971) (lf 7449862223) (lf 8523849851) (lf 100067638165556)) (node (lf 97318524526761) (lf 104576584825608357357961290) (lf 3260687) (lf 136353669906516))) (node (node (lf 1368199) (lf 139100906021021) (lf 62129454243941) (lf 3285391)) (node (lf 837756402579759250) (lf 127008023060679) (lf 61030076833839) (lf 786439)) (node (lf 89464347826477860678582308) (lf 6107603027) (lf 115457101795695841518534718) (lf 117659958689846)) (node (lf 11363464596172608782356) (lf 68725718605909) (lf 3457321) (lf 138553095848026))) (node (node (lf 1695903) (lf 140200686117023) (lf 66528037642281) (lf 3539321)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 1007735) (lf 786449)) (node (lf 102816082649251) (lf 122609976533143) (lf 8523620417) (lf 126456320278586)) (node (lf 31339772813353) (lf 53332690034719) (lf 3350935) (lf 136354877866086))) (node (node (lf 83417800140907063963435012) (lf 4765294659) (lf 109412288176133265261609002) (lf 12080685108)) (node (lf 93469629776035) (lf 1053955576194228418) (lf 2072757) (lf 126454038577176)) (node (lf 1433647) (lf 53332287332377) (lf 3260675) (lf 139650862661696)) (node (lf 136902151184567) (lf 106389051217826615441096736) (lf 3211601) (lf 136902151184567)))) (node (node (node (lf 565253) (lf 104466155389082) (lf 57731273252903) (lf 3391845)) (node (lf 7969822190145161576584) (lf 8412670170696942895236) (lf 1135037413930598604) (lf 1105937)) (node (lf 127004935774371) (lf 14966972619) (lf 8523833451) (lf 117659824472116)) (node (lf 797232803100295312) (lf 122610379350171) (lf 3195157) (lf 14362083414))) (node (node (lf 6198790635083801870468) (lf 7084401006900703232156) (lf 66528037642343) (lf 3391859)) (node (lf 85837127663781805736280084) (lf 8486430125394151096454) (lf 140203773485263) (lf 15704580202)) (node (lf 8560118005452542083208) (lf 6107586627) (lf 17114579134) (lf 126456051843126)) (node (lf 93696104730989123407855654) (lf 53332555767837) (lf 3391797) (lf 917600))) (node (node (lf 270353) (lf 140200551866527) (lf 136904835915945) (lf 3416479)) (node (lf 12819095703) (lf 1663051) (lf 1007715) (lf 16643981329)) (node (lf 7315267629) (lf 122060220711062) (lf 8389533793) (lf 138550948364346)) (node (lf 31339772715033) (lf 52232909938767) (lf 3342661) (lf 136355146301546))) (node (node (lf 47830836371475) (lf 13624713411) (lf 130857723322538) (lf 13422862408)) (node (lf 55528357437477) (lf 13758980293) (lf 8121147447) (lf 98967321215016)) (node (lf 11879702699) (lf 53332287234073) (lf 3449251) (lf 13422559304)) (node (lf 106115288703129) (lf 6778806307) (lf 3473749) (lf 106115288703129))))))
set_option maxRecDepth 524288 in
private def p2223141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x454212448f87f6123c145840c90e7149c0d584e88dcb0fec2448449081915c632d85708b1b163402645b780e616da370c4fb0a1d1b7637284eb0dba1b822c5c58b00811b7636e85650db11b9636c86e50abe1b72438c33510df01cc1a4456f851210322b6c56f0ad921b6153835090d719542c1834890d301cc0db4867851221962068623068d218e0a4814d07320e5c05380ab05ca0b84407486189b2040442f8831081d217e26e8073020207ac0dc485d84fe0bfc150423b847a08ea42dc1f30391216629d853f04ae1ff242bc77f10ab0e143cf485386120a820b8c3c902e12146129853e909f0ad421545ed8c7617b2426c5fb0c99212e23c83508c0b19943024849905218722eac5970c6e17522ccc2a7084115ee026857b0b31211e11482108c5318a433285e8908b09240e54843824a10b2420c3eb103520fe15b842a8c9f062c02d45bf8cbe16fa30fc65f0c3d15fe2bf864e907b08cc10d45b7866a0d2a2c0c5810b6d17162e385bc8afb15f431545858b0a171211dc23b0095160e2c1860090770d2c311c6230c7617fa41cc1b9106f180441ac61b0b8520ce2f585fb8cbe17ea418c8130b81173e1f2835e8b0f161c2e74317855a0d4418b84208bcb19242f2482f8a0e0cec1ef82ad06a120b60d28229036920ae2de88298cca18a2413c289082120961fc840e9043149419b84e88ffb0c943fe481f898a0c9402d481d87f6122423b46318cca18c23fec18f00b502be05787bd0a3e1f143fe853b015e1ef429287af0a3e1f1435c86d9104209743fe853c902b129c3dd45b383aa10dc26f84d7032a04540808423026e18a433285b28ffb02bc3de85190f86147c3e287fd0a721ae436c85250f5e20840c4881f04311ff63fe80af0f7a147c3e285250f5e1b6435c881d102a0c841d1481d815e1ef428f853f0f89205612f825d00b51ff605787bd0a321f0c29287af078e1b6434483c9009608d435c88150432086c0a880b30ffa016a40ac0af0f7a147c3e2824d102a1da240dc4c30a75205628c881d0f851fee04180810a4118be31d862e8a43046c08e847b8ff60002175c3210a7502be057847b0f89087612f83ed0a8502be40d87c3043a02bc0ac815b02aa1b6435c86890a420bac3d782f305e20bb400a805b009602d41e4882488f702bc10e847b02b21b6435c8815015e087423d853c90370874057815902b6055436c86b90d12145c28d87c50f5e0bcc17882ed002a016c025881b016a097c066821a902b14ec12f8814904b086c07183a690370874057815902b61b6435c86890a2e146c3e287af05e6208400a8819816a0e9a40ac31f00b5204e2c086228b2b01f40e04479902a181210ec0af02b2055436c86b90d12087423c87c50a2e14843e187af016602c402d849d009611f41e38327074511e610e80af02b2055436c86b90d1211e43e1851b0f5e02cc05888210b2a012c1d1830b08f911e6057821d042e14f440c80af102611e42994819815e087410b86d90d72206c40c859490371b6434480c5093a11f210ec81b043a0eac3d785210a761f1240dc6b90db2204c10e83ab0f5e14843e2859504be086a10ec0af02b2055410e87af0a42146c3e287c30f7e2094126881b0ed12096409821a904714e410d421d8db21ae434483a910421f1428b87c3043a0f240254813815e056436c86b9042a204c3e2881f0f86146c3d783ab10430fa41f3805a903f08cc3b4881d8f7e206e27585670f8120562c385f8901b0004081880c902702bc10a81550db21a2428b85210f861ebc11b804b043b0f1c1d44171878e012a057c0af043a1ae436c81710f8a20542ca848508fe02bc34488130f86146c3d782f100b6205e12e821e902b05c43e280af04be087a409c237093905c605786d90d12145c3e18171043a0bae28b87c3046e20520b8c483093a08dc10e40af8db21ae434480af018605c405981730b2a1f1428b88150f861274241417388fe12140b98303009505c605780c30db21a243d782eb0a36204a057c6d90d1205c405a80af0f5e086428d88170f86127423f41718db21ae43448171016602c410c881708fe121424e82f10f86016c28b881a82e305c43e087af0a421f1410c824d05df1da42b387be82e31a2435c86d90432036c40b847f090a0c0c1778015103a02c4178804b00b605c40c580f6903b1ebc28d84eb0f850bbe36c86b905e60bbc3d7805b0a42206e12e87c4902f036c36c86b90d12063c02d84bf06421f1424185170a421f0c3d780b109390bae3d7851b0f8614843e284830db21a2410980c3046a012c17588171033037429f48178f5e14843e286d90d72016c260847e902b1b6434485170a421f0c3d7823505da012a2cac4c1097e016a2c6c5950ae701042b9858c902712743e14811894e108a2b6c56d0001203e000880d808215b432c858a901719642b645c78cca171a24ec49d0936012a404c2f1100f0f9c1d14805856e0d62401c2890efd20062a3854d0f8613ac3e047ff8a0e10823fec51f0a4a1f143d783e70a760c841d582170a7d1fee02685710cb616523fcc59500991fde13f847c8feb022c1ae41e983d21cc23f9c1dd0e6207a438b41dd83b6077438d443f887e1f343eb84370fc910fe3f987c7087e1f2a3f9c43908921f523f8c7f10fe61e241b6878c8fe70dd41b3879e8fe31e5c3d483630f81) (ReplayFast.packedGroup 6 0x39a23dc37710dd101e045835a867f101c19f860a8223044c088847a917f022c0e548b183ee1da22e8c5d10c26218c107436b86d61e341b2877e86d70d8c1b587788bbf0a9c44e4001807600042ef48a1834a182a447c3ff07fa0fe4018834710f20a24038888e912b00c4189888f851a00042f3488b87760a2c1a346ff8dfe07840f687168dff1bfc0ed87008d1b088c346488787d60fb4006431b86360c8c16d417382b605ca435c4a708ed20f606e80b8902b035c03147d18312063407b46cd824e10ca365c059063e12140b5815c8d8f147428c87588d8700e401a835c8d7f157c37c46bd8a3614643d846b38d661f8c24687d08d77129c23a46b981ba02da359c7e30d661f4235ac6430c361ace1fd840c8d4f1a9c3ee848d0f951ac6029804f07e11abe28e85170ec11ab607080928d5720543de4457889a115c3e646a78916124c3e446a5811a072a351c51b0a3a1d421d8c60f07621922350c047016d1a7e01c803708651a6e080882c8d1b06940f2810103690a0e179828282d711f40b584848d0b03fc4124673887a22c2336c365110d005634980148cd31a0c34f46658d0219a232fc67d0cc9196e33c865e8ca31a6c32d46498d121942323c6970c91191634e86468c871a3c32246418cfe190a31fc6770c8118f6339863e8c6f1a3431e461b8d1618da30ac6750c35184633d86148c1f1a1430845d7849220f202dc67100b50176337860e8067008401940298cd600a201fc0170bad00ae010803e80330174015801880b719b402d400d801a016a005c00b00b50026004805a802b1b0c00a469f8d660052334c6b10029199635680148cbf1a9c00a465b8d960052328c6b90029192636380148c8f1b3400a46458d7e0052321c6af0029190635280148c7f1a8400a463d8d7a005231bc6bb0029186e35180148c2b1aac00a46118d6a0052307c69f002901460288014809f013c00a40398072005201bc037002900ce0198014805300a400a45d78cd20052029c053002900d601a80148083175c02040018bae00022d8c5d70b61013631b804c8aef18dc2bb45758c9215d22f7c65b0bdd16e632d85b88b3f196c2cf459b8ca2166a078c65101e1182e32f863e8bb7197c30845978cca165a2e9c6650c1d163e2ed858e80d7176c03545bb8bb6174a2d7c61b0c2916b630d860a89d3191c27445a58c8a13a22cdc64109d1165e31e84e88b23190c27441658b760592078c5ad01e1163e2d780f0817f169405f406b8b3601aa026c597009901062c880408af3163c02040018af200022bbc577000115d62ba800090cf142444a48638a4e218a410c3fb1041091e256824690b3114c445484987f221223fdc43b10cd0c5e2838316805b00b43fd4521805e1482429c4411141207e0f7886a900300e442c43338a1622fa104c20911a10cbe0fa8250858310f444742b18072207a073c05f01cd041600e8104855f00c4157428d80620ac201dc01f0519006600c803a80c301841974077803601da013c02710a50afe01c82c0857b00e415e429f80720afa0cfc027053d019e033833280f3008c03c406580ca067a0d0c065034103b62a98800807f00cc01f406380c603b23fec0390ff9024601a8090812700d40494131806e04c2096c0370259025601a80948537009c14d410d804a0432077c06301dd04ce01b8132825f00dc09742a1804e0a8214ec02705390a8e01382a2821700940854109804a0422464c063119122be17f88ae90bb009c42e48e185e20e8a46fc2f1090518ee15d843284eb03ac13a44bb85e212ec23e46358c7618d246ec03d0141236e06e821a8b27164c02648cb8f1a235c465478b87621e2a46bc79509d6235a2b8c57100012366075826e9197232c3cb45dd8cb6177246bc79911ab157c3c648d389121e4a468c469119f0e3c28a48cd807a02622eac0f5043112be284811b080a108a123c4af096201342ea8246919715943ca48c981aa030407648c788d20e1428a436f86de1e32462c3eb0a7d196619d878a894301ec0e74173843e08640618172893f127c02484a08bc319642f048c3824a0722460c12903a122fe03e837106a908fe0238049047d22f61b1887e84a3094404381ca90cf0fe44334245848a06fa432c33706e6219231fc63f09d1193e01b864e91030dcc19b88809177098c29f48b9834a068c39748218512208420688130c8522de13183ed0a7d22c608088b1111d22d6363805a9167037c1af488987f20fec3e948738a1621cc44488828b2719642c948b1906206d2457c27f05ed21262108849081922b6274888906a122ae0d281b491530d1c3118410914f096c0e8489d8a0e2272419c43705120b1c4198346914b068c2ca48a3886e10322fec6510bf9188632886208b9b176c2e648a187f2124c2b7489f80da086a44ec351084218bc304489b854e20d619682c68c03180441a81b69133122444bc3fb081d22560e087fb037d202e000880b0b4d224e2c281b49123129c2008420911f0404412488d822a108a2bec11509d2108c2be863e8c5b1944316488b820206d4418882690d70df4039886b0a1d2226303865f0c7d221e2838335054e0a241a88479068d221627583ce9097212c43c48838a1601f41a9487d90fa06da440c289068d21fe19a834690fb18142de487b894a14ea43cc335069121de28c852e90eb)) (q (ReplayFast.packedGroup 6 0xda443845df818620f21b8c3710bbd15be244856e86f30cdc1bc81128d3f157c3a1469d898a095429e465b8da6002c004800d0cb51a5e34787750aa21fba347c5450aba1dda122c7750ebe09143a3468b885a10ac159812900711a2644b83a68c7b1b3c005800d001218f20dfc1a30a1606fa342c53f0d5a0742341c5290c151a0613b88fc8cff12e421540038006245233ec00311c505ce001817280a3000c028467b80061ac2027c003009d00d6001803480a7000c0294037800600da24ec0030d8500e6001803886ab000c34f423b800608ea0b8c00302e1012e001804a82f3000c24e40d383ae034a0b3c0c3016d057e2498824826f059c0ae41138c16193428741118a9a191207dc64700b700542b28648802f0a2c143880c800f0fe400b800700b603ea07fc355062a0d4a003c8250d0a001a07dc1110ff204dc0af857280b7044c0bc8422802f03fc003c0fb101d00160018037006a068c0d2865b114e1842001c007000a000c4a28689002e001c0028003002a15ac02d81f70cbd016e0038005000615ac2a9865f00b61a7233cc07305f512f625e893c8cef12e429e42fb88a60a2441d82fa8ceb0a7c1af4671811e074202dc01704a6214402d80e10395016e00b825310a2072429e818d00b50bee08082fb09ca209a337c33b07a60d4a02dc32700b519ae1de887e8c73140c476460f8ca2191c2ac80148bcb0e8c193847c8ba312fc1f38542883f146448243b186d2220a035c07100d50e0e0ac8816802f005c33e41c3822a070a17dc10108a62422173c12d08650b1603480ac84f3028c10d41bf87f222b200bc017124d008613c82e6802f005c0018007000a24b200bc679002e001c002800309ee13ac31f81db0c8d005e33c8021058a24e4341850b07a219bc3358007000a005c00184f709e613ac27a853d0c7e1a2c32386810486093412a8257034619c41b3867b00b60c3c1f386cb0c1e1a243478529075e0fec2cd860b0b4a22b430985d10b9219342c183b3072e08940df850f10fe0b9417d8579083e113c2f2828c858b008429d4091866e0242012c08306a5008633c8021004902662b280148043001c0028003128a095c0038005000614fc1e883e907da038406b86890d06008431e84eb09e213bc328863f0d020ec44944023889a241a010c0230042081c04c409180e6245a021c2570a7d00961c186790086062412a84c503060634260868f0cee0b1404884a500490b16003800500061464293865109aa1842012c679000e001400180150d1618dc21b85090802008401282c50afa182c32386750c9a18e409e84f503a6080c340850f06fa18f233bc0070006001429f86710cca13bc27a86390c8d19c6003800500060cdc19a89408c73001c0028003127e0052021c0430707001c00280030706005226ac24d046608621c1c007000a000c1c184f30ca10e0e2ac84ed0d2d02460038005000606ac1c1824d0c21010e02d84bf0d1e00142618133000e000c31b801506420c9419384a50cf2010c34586710d2e135429f8091049a02da26ac53f049a19ec0d58527058b122421b850908020084012857d0b36182c48f86750c7218ac1028421027e11a409e867f03260b1426a4671800e001400189428707001c00280030356068c3088677045a0862048c671000e001400183ab0c1e0cec19b86690cca24641af8383012125163238943802a1594344457d894e10042be40658306019240ac2031029250633483e50c1d24fe2ac8650849f048412781ce927b056423f49098512209c0dc84e3121124ee2c08195026d24e629e83ed07d6095402d49378a8e0052468c81311a124d615387ff88021ffa43ec33506d201cc43e8882924f1a743448007000a000c4934933849a14fa498c493002924be1458287101d24b63288689000e0014001892b8abe0052494c363066a220c23c847a924f154c00a4897863e0ea2349c56b002919f633e86890ad61a4a436c50710d91ffe25387fe8c03040c44b4247866a0da403986010695070e315842282d3086c0b4821e81a7068c21b83f9058219cc08a861d045620a42e38423038606fc0698246920f0fec4838898924b13940da492384b60862057c0af0a521d4a490c289066e247e483840c923b147405787528db31b6400580090c91203607e880c92370ffc0d3860a923320041ac491784520edc0db88370691070606c809082f707040bd81c29023100440849158016003401a4913866e0e62488c36711d1243e224870c82db05b4032490d8b06169214ec2c904fa0a72485c44d1133040444c4909906e0d2a268c4d1026d241e4098590920b100430549038516125446843b5876a0d1a480c1ed03ca1dca47dc27f05fe0a72163c8fb058d23fe19b834690d307ac43448fd867a0d4247dc6050bd123de19a8350900b0e1440245ab8b560e8a1d9c3b311ed23e63ef83fb0f9923de05383988b5703741d4404d81ce01342d548f587761fe2368c6d100120034005863e8f170ef43c5461580161852479c00b0c8d23c619c8071069123be317859091db0f6c47448eb81ea05723d6c3350f5905f62cb861d081d05e60bc817d026d23a619a835291cf0cd42cd48e5834a089c03a81b691c70034004803691a3040420a486f863e22ba1ddc3bf077615ca1a1c1b909c60d0c208483980e620e423d480b9016) (ReplayFast.packedGroup 6 0x14ec25f832506421a9c1ac8361070a135c2be86018abe1e522ecc5610ec915f635383bd0afa1fec2e1c55f0f9515f639982530ac61d8a26bc36109de13b43c687b910ae1fec1d683b707461eba09cc0370032135c09c876d04ae095409a4139803200dc26b813889b3037c3fe44d78992142426c865b04aa135a26cc25709af1cc42b1873a89931b7413182610c9e002c0068009093a000c28981cc806f006405d87a30a121cdc12987670ac61e7a00cc0190a7e0c9c29e4019803200dc2644143807a050a0f8c18d0add00de28484ef09da13ac278853d0a7e00dc3d087370f121eac38f81f1031a135c2b780e1039607ec0fe870909b21bc22b7c6dd10e9135e24987a683e31b7427880370e3e13ac3d584ef0f12142439b84ed0f4214fc29e81c903a207ec0fe80e10e121a14378843d0012218426086a6806f14fc29e850909de13b427584f1006e13040c684d70f9e1e6439587470fc21f9c21b81c9091207ec0fe81f10e25135e29e818d0982142427784ed09e2135c35387cb0f2a1c9c3a181c903f607f438786f909b310f443040378dba0fb4443800b0012196c01b803503a1135e29e8509031a157c39d81c90ac222c2264c4eb098f1f64248c7bb0883157c3ea40198a0e1f5428380190abe1eea1d9c335111d034e24980d2803b110c00e405f8346017a17dc1d905f5057e21b815e86cf1244300433f898e0164264401d8a1215f200bc01d002d02460d2809080bf076443e404d80be013217dc50b11490a7e29483b284f709ec44a42678a4a0cfa127c3270d95091e220893484570fec2b7421186ce21e2107c4fd1221082e25c843283cf07cc12741e5830a23aa09bc31d053d03ce0798136838301b40e040bb8a0e02ec3ea8507003202ec285873f04a615843b641398ac21f5209ac6dd001600240068636817702ec28580190e86142c2af873a817713c400c826304a6098405d813903ca04d438d41e589e207942b0872682731b741308263098604e4004864f0a22000c0e641e589da07140f381e50ac21f2a0f3c4ef0ac21e520f2c1e50ac21c3a0f2c22b09ba13640f288590ac2079c215845d0f05079e15a8782826b13b43b58705020201cc26181e7026a10aa0f3c4c309da1dac27787650032136c26c843508ba14ec3b183e705120d943b4878b115101ce36e800b0012003432f40198a0e142c27e88ed003201cc27684ef09d613c43e787990fb21cac105825303ce1dd2105c6dd09d613c439584ef0f3213b43e781cb0392230c09581290e2614f426184b90cfa1f843f38087091211340f8c8610df9079e26e84d904c6098412d875f044602ec38981e510b21e1c22e8139032b213c0e241398dba130c158864f086102ee36e812508be07c2039c6dd003213f428588ed0a0e1f5c3f584f309ee1f3439480730f0a02ec3b981390486098c12d875d032a1f940f3871108c207c642182b10861079e11187cd09ba136426b81010d1a115c2e085bd1026161c44c840f041e1f7c2438145097211fa0cac4fd04b61d7413187730a0e1f5c087864f11c6130c15a810112021a3421585c1086a24ec3f2413989fa142c47680190a0e1f5c3f580bb0ee613dc39484f30392238c480820a81771b7434e825310a2072c0e4853d01c204e2039c6dd09fa1fac27b872909ea1e5c27987cd0a0e1f5c00c850b11da1364039810108a6209c313858510be1bec05d832f0d3a094c0e4853d027304a4261867c817713cc3e684f70e521dcc480868d017501ce36e84fd0fd613d43cb84f30f9a0a2427b87290a0e1f5c00c850b11da1c4447188c3039a21c4131825304c21d743b9822300e61bec0428003098610cc09ac3230a7501ce26e81e7048d006627e850b11da141c1a780730fae1fac27984f509ee1f343cb872900321e140f88221026a1c44471889703e61dcc111875d04b6086c0e880d9113e024a09ac4f309ee1ca40e9813503ea1dcc11180bb8eba096c105401989fa13dc39484f50f2e13cc3e686950a0e1f5c36f81d309ba136426b82c305f6040409a809703ea1dcc2e1824304b61d74111868d0fca17042de85bf08ae065440985810b0e1764133840f120604e410880bb092e00622e1c4fd09e613dc39485070fae082e3e6810109ba135c29e8677094a1f7c3f284571132187431386310b0a20740da868d028a088410c875c826b04d427b872909ea1e5c27987cd04161bec129885f0cee17043ef87e51026115c44c42fb8dba13f428387d70e22238c2308431085a0ac413188f483e3074c27e834f09ba13641448859048e225c37d41c58dba0024006800b06a901ce36e81d309fa142c476850709b613b427784eb03e207ec289851103fa1f3c3cc87d90e561c4c37e802b06d2217c03985c305f6160c3c3834b050a0b6447a8263038a0ac421648f58dba14fc29e82b1085203840e848ed8e8e13ac3a248e38e2204943eb489783fa07e438484fd0e21193e36e864e90eb002c33e487184b6072242dc4b111e920f600880b685bb0e1c16e41b780e607640db483b801e01e240bc24d0a791626129885a803315cc2c48018901f0fe4211480d821a03da31cc3630c710a7e140829e8da70bcc1d146cf891a103a2b7c44b0add19ce05a83a881a7142406945c983ae19ca2cac60b0b92165211ec23d02f1137e26f84d710e91b0e0ad84828d63))) (q (q (ReplayFast.packedGroup 6 0x223c1f583ed025202340048261108504a644783eb07da04a429e826104a6000c43c4129911e0fac1f684c5109e04a400a85650db1223e42088510a7e225413082630252002444744fb89f622763dd85650fa922661d7847a912f022c0fa81ce912b0984131800c911f01cc2b3801485730ae401c45138ce20744289887d111e00d2338c2630ce1223e15c84328c77002400686448ab71fbc2ad87c488530fb4047842906bd04a6094800b098618ea334c00d0012002c334487990b221e429d83eb109e1b642b4807290f31ff42618879110f1b6404cc0090016026243ec4c3098a108243cc84f06bd13e627c87c50aca1fa243ac43903b6143a433c2570a7921863f287730ad61f023a8c5270a4a1d422c4c1250b1120c648588310d3521663b385670f4d215e3d382318aca1e7a117c231045e012a2c6c2e10b191b7612481c8847b1b7411e40038dba000a0b9c6dd02e5002e36e800a80131b74004400d8dba0032427c6dd110d200636e880084771b7411d41718dba05c2158c6dd056100ae36e802a8ffb1b743fe404b8dba012a0bcc6dd02f11d8e21787cf09d61f32217c4f309da1faa1cfc6dd049a14f42998219043614fc0c483270ec60e7c00480b882c710e4081882502c606d21e2c6dd0ade0024006800b007210ba1e0c6dd078a0f0402546cf87f61b3a085c16f0215213636e800d11e5212636e83e707d222d2421c53d03e2074241ac73b022a1eea30ac6dd001a185226cc6dd039a10c426c842c858b0c841d585cf0746031416247fb8ff615642ad87be8ff71f042af87e48f1715642ae87708ec7038c46d47338022003c150804902151cbe1f3871b8fde154c3e147058aaa1dd2381c7e70a2e1fa236ac48308fa06240ae46118dba002c004800d0c211a5e34b87ea8d9711a428a4447822a111c21246ad863a0a0417a4513811a07421cdc4c50a850b1606c851283c7078c38b4105822a046c08240d187360e5c06882c48d53182439487270aca1c82342c3fb022519f612b82550da1199e426850e8c6f038407181ca8c1b157c393460989e2182439345378c16199c29b460989e213ac395855f0e41177e071842d08560c8c32745cd85e60af221dc289054e10ec42445cb866a0d943fd45c18e3206ac38b42f786020bda2d9c75b0eaa1c0c3ab86d50e5e1aa4069458186b215f626f835a8a4301141e7451380da02da26fc6dd0a7e136429d44c988960a241b9883488431b74004800286330fe418c437187f2228a18cc421087a10dc38742fd8f161e341db87ae84470c6417e8066825f21741d583a3018a0c241e7410f8a4a035e4778890819f0cd41b188ad09d20ab415585cd10cd00de27587c309e21cac3ec80190fce0dc4067874709be043c01b825304b6088a01bc4eb0fb21f0c3f383710032033c3a384df021e088426884c909e21cac29e853f094a12fc01b82bf025e03842ea81cb0ebe07dc06b44df83f6137c29e853f0392072c25f851181c207c226fc4eb0a25043e27580190fb21f0c3f38371019e1d1c28984ed09d61f3c278872b0e2604041b880190fb21f0c3f380cf0e8e134426484370a7a14fc25284bf006e0afc087812f01c2037440780f5039618ac10f81d30b7e22ac3af44d184c20bea264c4d7099214f426084d084471dd4111875e81af088c3ba40cf89d613b43e784ef0f3213c439580cf0f56135c06b84c10a7a095428840d789d6035c26844d787d612fc29d44d189d614fc46283ed057d0bee260853c819f033c29f853b031e12fc06bc2bf04ae1442067c363066a068c21b83f907a20b1c3c384df055a0aac06785c10b9618242c882fb110623a412181bb0dfa14f410484a5098212fc38982bf020216cc06b81b50eea0884103826e819f0f44163878706c60cd421b83f90dc61a6440985810c5e033c44188e90dfa00b410484230e26075c08084d10581033e1b186e30d32181c30685fb0b9a0bec121853d094a130425f880f057e033c1f485210f6e0ebc47842fb83461b8c364869910ce0bec0eb84d689bf068c44e88ad06a21294304860d0a7a18bc2e6824309be0bec26bc4d70e250b1e1b18335086e0a9c144832d058e21b21b8c4ed09d61f3c3ec87e7086e1f0c1fc84f10e5613bc3cc80190a1a1f8425384890afa14f429f83d1064e132c0c4818d03060dc43d58037066a0d8c476889d0c6e0a9c2ef87868c6f13bc2758799066a13c4395822104321d7c11188730eea1bf4103826c8bbf068c02f86fd0412172438943718a7e0f943db8371034606943a3875f03a2248c10f808d0bbd0dc62928337075e16442d288130b060dc423d86fc8afb13b427587cf0fce1f8424487d9086e1f0c278872b09de1e6400c850d0a2623b40d1857d0f5618dc288465f831e132a31bc6dd04ae095415f83eb0a76200448c832106be0e241c281c10f0e0eac41087b68afb068c12183f9066a15ac3ba824d0ebe149c27485910b9a204c17d83710df9144e12985118ad61dd226bc2090df90dc6485822b0e2608243c342bf8dba002c00680090ca100de36e83d109de13ac3cc87ab066a1f6427687cf07f207240e881fb0a2614440fe871300561bf4356843d06e200443c382bf05b20b6c18282a0803313ac00c80370fb214243a382530eea1f0c27581398ad61f9a01bc0190176136c27784ed006e04e41f584910a12) (ReplayFast.packedGroup 6 0x9542198131109e14c427b817501f21aa427587f103aa0a543cb87cd0f520cd4454429590b2143c326861f0bf6104443f878e818f0a14029885d09b6009c063871a85231ef437287b8818f14640088059086a0eac071853907ca0f9c327800d112a10cc12a884f02620e940ee875f0f9e1f9c3cc87ab066a156a02cc0c501b602da029c41908b60bac267829507c6152c35a80c700b20a6c167829100a60fc435a849c853723ec14d445b899e0a541f1854b0d6a031c02c824d0a720f9c03987f70d261b621f1c2eb099e0a5406380590da62064028805309ea0afc30a8059018e0a5440c86d300a2014c26784f5057e09340ee42eb852a031c42e829b8906085c1d4429585d613cc175829b052a016426780c70a2e0f8c12780090ca20a6c26780c705d6145c02c829507c6093c3b043e38a2e0f8c27a865107c60e8c178872c8537031c175851700b2116c071824f001a002414d8463002a151427982be8a8b038c00485591099116e06382eb0a2e0164369829b08c6116c1f184f30c1d0f8e47080088537158c38a829a85d7031c02c82eb09ea152c02c80c705d6133c3b384ef0a8a0f8c12780088a8b0e8c1788009057e18ec2a2884c87c7152c02c80c705d6133c3b38809059e0a441f1867a901323ec1d480b7008a1b523b3c54b018e133c40482bf00b2031c267854b101200343b0c0090e5b24ac36c454b8a2e031a175c85d05d61b1c2a5824f0745152e42e854a8e2b012436a46c7831e11f2085c81902160e8a35ac009063e19ca0e0c35f06b20e240e0456385fe09fc14d40c78832031a085c8af04fe014a063c10b09ea031a2aec74903b61cb21f1c3e3001a002424e436f859209f415e409380da024a063c0c7021507761b787710ac61efa085c85d02161c540ee810b00b21572173c45f05cd1a8600480148abb157438d464586e61e7a30ac9370c89157642e82eb09b60a1421a825b049a201c32d8073001a002421082bf033e190c30d85cf091a19a435a850b0c3a20a42ae884d08ba11a400a8615026a07a608a881083bb042c42e825d0752084c299871a83ab07743a281d50ee507760ee81e88217042c36386a109d61cfe38280ed0fca153e2a787be8e0b1fa43e285650fd91a8642e82eb0d411b1e42e82eb0e362174350c8070a970ea427fc00d00121a8415042698fde22d43f4410b89b6217402c8055031e062c0c083a909fe0b442a586c709d610cc23684f70a66042c134813c8d8f015442e83a90186152a359c6b30a46147c3ac46b38ec2149c3f145bb811a16ec3f6423f811a1f5c28087ec818714cc27b823f018620f415045d9866a008a2a5c85d07520e8c2a5871a8b77140c3d4454b8a32015427f824304c209541f2868f08ba11a4378884f0262028c2a586090b6622e442385bb09d1152e44485d911120cd42b087668a331b1c3af85270fc113fe0cf82a300221a82166c2cd060a0a8a26dc2c904fa067a267c0e308b7036c1d343a58d4e1cfc3e7405980b2092e27a80c789de1a3a02cc0590026031c125841b04b2136c00580b301c60e9445782ed02b60a6c23f845b099d136e0c580f782ae03da12cc25d04be002a125c0c700b2004c1428435054221740cf80490d860e8c071800b0c9e055c125825d04b21acc27f846909b613dc40644db89b614642a587050fcd152e2a3854a89b7141426d87c68e7f1f8424487e689ff038c005825d049613fc38ac3a9042614ca359c15708ba118407b810d09ee13fa28cc7150fde1f6c3f187e90e921acc08a861d10522042282c5190a09031e20c80c68e6313cc3474517831e061c23f40c780260a8442e8047018d141628b87ee89b7136c28085050e7d136e26e84db0e2a1f6c3f1801d0e91156e48f81ab0e6215ac39d40c7818e0bae07180db0749031e007855a80b3016417584f509de152204fc1a5108d016620c8058813b027404f80c700f1227e20084228d2f023434b87a891131e5419a87a6906b20d438545b78f2a1c9c2db86f88e37236c38d4697811a141c3eb405980b2015c42e800f00260a84023855b816e0ea22a4c5490ab5145e28b851f0fc1152634b85490fd51a5e2a2854f0f8513fe27f86968ab7156c3f645498a921f0202cc89f09de01623e3c7e9049309243f3472f8fd21e9c1ed87be80b3227c276889f05d6004c150885d033e012418282c908ba11a402c88b0826322243e484010f8d01661d4821700b2043427b88db0e5e1f9a02cc0590261236e46287e9049315243df413181ee04c412484eb11b61c6e38d87e691b7152c462c0ed116b157c3e2454b8fd2152c3b845198a2e14643f1489f8832227a458c6c3067e0ca2455c7a907b61f0244fc89f114b13d4347489f90ba0ea41098878911f13dc34748798a661a3a42bc7a90f421e9c37287a485d70f9c17583a28de31f9c3ba856b0f850dbe2b0855f0ed10da6378836906de1bba1b4c36306d21bca378c79f0f120ddc378484f909e142c28487a2909f1cdc283873e8d1f1fec3f387eb0aca1f0a344c08d0e8a142c3d440d981b201b404a4241808e0124120463b801618ea06bc40101ad144e34488af075113fe34787730a961fb227ec87f068e0cdc3ce44fb86760f4c1b68350811b13fc04684f98e86159439d412b87da0fac2b7408d89fa215c27d84f909fa0232094c12b03a2144c1ab86cc811b)) (q (ReplayFast.packedGroup 6 0x192064c7bd0ad61dba032c3cf0302011406480cd00c9043604d8026821713bc01340f785d6000a013c0030d1e0f240b880270612014c27980f70e7e03ee1f383e9069a003207bc46d01f61f043f2856b0ee6067407b40fb818e1c141f383e9001a065c05880f7847609c440a826c818f15342a740c190c202c6177856900bf15943b8402780061a3c20c80268007000c13f80c709d60e8c001827f00be031c008805301621c6c14883e90d72059c02280c1083203dc234818100cb09c4032853c81ef0a4435c804709de0a8a061c327099902c6001827f00be031c0298285086a0ea42d580b10e36060429e83e707ca12940f8800d01ee03ec1a68183074a04c427780c3034211a410288cb04420dac438849d109e0424206861d0c4a204c41485830cc611f443b81d1077a07e2084c5c30f71030e07b8013021211bc14780c281f708b4100821902fe09b207bc41b0526030e11780c30095031e00180c704fe0e8a063c00304fe0044063868f075216ac0b3853281df220c37940c7800609fc02983a90b5602c434784190a6608cc07683e70a7a0034262846b051e012c11a8532818705440cc4079866a21b2031c151027605d202fc5ab06aa0484006400380a6000c275805f0a7e1c6a02fc05f000613ac07b805300c621bc33985ab018e0f9c061800b02ae01e410c40d98e4e1efc3d3879509661d0c49486f8818f000c04dc4eb0e35018e029805f01361c6c03180c38c9224ac3284079883214c40c884ef02de067c234810c8007017c00188790d1e13cc03c82ff10ba13d411780c681371b0c1d084fe80f30ea410a848280c70fa405a83830d69000e001805f0a92133c299400380be0a4405880b30186003c398806301ee014c142843508da11ac16782d1059214e434b827d07ce002c0ab82190d1e08d426a804b01de0a5c03c800301b2026c35481d503de2182061c05f021621bc33986470222017c14880b501f5018e02f805300c612ec25e80c302b6002c0a9c0b3043d030e03180c30832017c213854302a619ca213c0630a92030e029867680c7017c02980630a2602cc05a80c309ea15221b7c323064e10ca061c27d07ca0f9c1b780fb0016131406140638832017c07b80530542067c42e84db0092118433985ab07460434213854300c60c9c2a484330baa133e11984ce80c7018c093800a8a87191c088c1110029109e1f380fb00c6109c061449d895a18a424e41918a7e14f41f387d1099504ee09d8190896712cc3ca44ff82b6087a07bc4f1111d018e07b800a80bf017c275871b09fe018a298c45908ba13bc0cf44ff89d6017a031c05f09de018a120c5b30e31018e029805f08320a840cf8047009211a40c084f10a7e14f412083e900ca09b4138820700c50dae1b5877b0c8a1e220e8c1d10f5512ce3f383bd0f7d017e20c805e895b1f643d587e70f86226c3c3447d8fc21e943de866b0f25073e2b78421039d116e45587ec87871eb43cd439d833a09c21aac2f10bc906660cc817485230e9c1d483e7115d07e63dd85990efd07463cf83bd0f110686136827104062322062c1ab0e89030e0e286cd06a9017e347802700be054c2d5405f80be1a3c27a8027054221740238049075202dc00786d480bf1a3c01381a100a610d40e8846b08da0b4427a82a110ba011c1d4873f016e13d41e8852b050a0f9c1f280c50d2e13dc00187330d5214cc061853d0442066c0c6813d03a6080c0f788ed0f52017c3cb41ef8fe2143c326861f0bf6215c2db85650521017e02f86fa83a31cfc347802703420f9c45783a909ea13fc34e80c2824311f40c484828127076c0f786ea8007000c09081c903a207e4049427d8a8609f41d1434d898a14f213ec321115d084e45c85c083430e8c0a9c4f510b9000e00480030ade074207cc7c10df60ddc3cb40278786009a062c009016d014e20c805280b3016425684a90fa501663ea84b30fb9014e029834d00b20e7413e80f904fe054c0298309054611a406281a1008a22120d0c1710e350316009825d049a152c0d083ab018a085c109804b02ea13c408443e38db21a4c039439d8832014c184834d0541054e20c80590a6209f402983e302a509f613f84830a2e1fdc10b83ab01c6116a0a9c05306120a8c167853104fa01641d68285086a154439f825b049a14e434487f109ee1aa40ea839d10c2054c42c455180b214c407c812f0a92152e12e83e70019151639e81db0e4505560aa848281f3038c07c453180a60f8c298453987ca0d62298c0530832009a02cc41900b1133e26785310f7e15543b445318aa6155c3b844cf8f8a1fa42b5877681db03b4382449d8fc21e1c3d587d9048e1f9a1cec7950f1a15ac3b241538cce21fa063c0c70f161f942b08772818f1dd43f585670fcd016602980c700b2038c1ce86c702a61fdc22dc3270019054e063805300b20e7436380e3093a0f040a983c30e360f0c07183e708b512760138013049e00320a9c15311be002a02cc053069a016222dc761057d0f8e1e1868e80b32174013801100b10bae1e1871a8537003414ac009057e002c396418183ba1bc2063c0c7069a014a02cc059075503e602b80db115e0eaa063c053050a217426d80270022016406383ab09d610d407c873e81db03b43b885510fc903e60718171075a14e41f283e7001a225432781870302) (ReplayFast.packedGroup 6 0x1f7c29181050fd904662b9858b0ff204642b641438406050a097c075077e084208cc4b10232108a079c00310c1005e3f287d70dbe1b1421f87cd0912005a051c4010872222c0b183170b16164c25b811d113d000e27584ed0005027e09080f30905018e0f5867880071c6c01b871b030214ec25288510006074c10082050482042404f855f09261eec39080630e75027e3ea87270e861c3c1fc85090d3610f4415888c80c706643854003851e042414e80030e36060428a80a3071e04bc304851d0452018c30e865d013e1eec3df88530efd028e147829d0e36060442884f1042604bc304851d0452018c32e85bd013e1cec0db86f2813f157c1de82c5074a14ba031c51d0006006430485150a7e0954121853b10a2161c04f80a307560c840d08053870a014c06d80df00c60eaa08ac7c302a21f1207bc3f90512008206bc2d10fa901963dd856b0ed900c6018870b0e421e7c2ec87bc804324341a34003804213ac263800309de008200ec1d703d61baa001c2cb00420074231871b02e610d413e8213109e000c3f387990f0e1eac19a82a70de20a84032400380420074231871b02e609f40018231059207742af853f0a76200412a8257097e0a0c36c40658a32035c3f0401d804213bc010871b003a03dc0b9401d859609f4109871b0042213c0328469003a1d7c3f387cf0f321c4c3d587470e560cd40eb811502c20a843ba82450b8a1a320b0c51900461f8200ec02108d2084c120851d02c21f2c3c7870d0e7a1e8419a801d0f920a5c2b0876a82c300842348241109e084c21a81610926070c29d84a509260fe4234884f086a14740fc871f0e12066439b41f9866a182c31584230abe20d20e1c74d0e3a1c1c0cc873482c30fe43ad851d10f6070a032c43502c209f442782cb04261c6c21a80650f961e3c3aa87810f421474153833501ae1f2414b818080cb09f4427871b059610d429d84a500ca124c0fc874f0e9a10ec3a541f9886a0b2c38d827d109e084c28e853b094a01941fc88d503f20bbe2af879e83f30cd4305862b0abe07e2175c0090c350b4e283843a80cb0fe43ad87a711121e0c393851d0a0e01940d288ee85a31e9c3ca87cb0b961e0a166c30b094505863e781610f310b2e2788020846b016425387e28463213c28c802108ca118c21a853b094a08d42af87530f7a1dfc200823085930604162c8010a7e14ec141825704aa12fc00586a084fb09f438d42358eb61f7420081c282e714fc11a853b02e6135c0c7805281ef0e1407b82a389be0d620b0c7c30f560d8c19a850707f21f9c37186c90d321e1c14482a7065a0b1c256883307b20f742f585e90c3e20a4413840d00ca058442d42a18a7e14ec25f80cc83871c3c3a1819703850a76300878c852f14fc29d825504ae12fc0c8c00903210a3e3ad855f0ea509f6428818084db16b42d242318e161e7c3c6873b054e0cd413640218e7e008402fc05f0fca1f042b58773020b14ec29f84bf045d017e118805f0a7614fc26084bf00b7095c0058009001a016a010c68f09ea0084279846c80431a3c39f8435072a09f42338235026205fc34b81050d2a1b1436f875d0fae1f7c3cb87a90f9a1f943e08527066a12242b5877310a21d140d585910c16035c48f862f0c6a181c15682ab051620440e8811d005a00841a985f307ba15ea082c235052608c402f8105113908c62b385690f7d017e02f8768820b0a44293813110a213e40828231051d0a4e3ad85650ea50416148852702090a463ee85650f7904160988395051e15943de87b909120412147c1970f96193443a827f89ee1c9a082c1ab0f7e1ef43dc878d094e0cd42c88597123e035c409862f0c6a192c14582ad104a20440e8881d10ea00840a4810484fb1a3c279846a846b14ec11a853e82d3086c0b4427183ae1ca2136c1ab11de111a11ac1ef0cbd04162f985b1020908be12a8257016d08b634b88e70f5108563ea88890fba0854393421b80ae01542654215880204ea0f7c3250589074620086ba8343063c12b8611026a003400586690012196c28e86650c3606ac19a83f90b2d05d629f818f02e9067e004800b1262186a0cbc889032e1d0a066c25504ae0afa027c25f019a013a0ccc1ab0452172209dc5270275065e0d5860a8323002c006861a8307098429e417f86c21fc429c83e50af905d613182be82e70f9406f80db075603dc0314171840609ca028c25d02e601420b7c3e50a7505a612b83e90a81028616980a0802f0fe441280170819059e1c0837d0f1904ce0c280f50265056e0ed874282ab148c45041518a8e1efa09dc1a50b2d04de00686d88223187c2df83430c1500c63a981a50e4100be018802f0849043608086ce81ef0d7c165835a81db1c740ed87348007105c00140d5854a2242066c0b5103205a410d83ab0782033418083ce816f00244264063826e0d7a029c00d084219d2013c0490a41004600680b30755000e01380530a7e026c01380530a7e03dc20c885d00060c241508027021a0eac1e481710022014c03180b701aa11b4076823b0739018e07b841910ba000c18482a1004e04341d58171059a0a74029823502aa02cc236833f065200340cb8062821b03dc20c8027025d042e04687d70a121d1207bc02700a614fc07b406587f21662013c0030612009c0858053021a1064151846909d6)))) (q (q (q (ReplayFast.packedGroup 6 0x15e42c5857501fe02040bd411d823a203a07fc5930ada020407f42178f3e1d4c3dc83350389067610687e5033a1f2a106c457121e1c420a9c1270fca1f2c2278782824f054c093878483171e3440187b882a711240a9402587ba00920c3c52707f622b2029c24b000613041f483e707ca062c0c380530416121422e85cc83f709541198219031214f20f1c1ab03c5079e285874283c7142c45641c587f604ea0e0c7bd0f721c84485870a80f301e43c6405580aa0eaa0cec4510e1d058e0b187f30e51024e04981e30dd1015618e828100a905be3f083fb0f9d050e201814282af002c0ab8259043105a625c853a82a711543c0412788961f32092c3e707d2071207dc261069903ce1f383e9001903be1f3881a81af157c385404387d2010a069c12503f613644614039813602cc01c809b000609342758933069a03ec1f382948073026c00180d307ca0f9c01c845d01ae004c00582bd098a1b3201cc09b01a60f9c001803901af03bc06b80088073002c12c84c5007103be04d80d307ce000c07980d784ba0d32069c09b0006035c069881b0015034e07780030136035c06980f3801a0f8a077c0030136035c40d800881af09741cd40d38006206c04d409d86460c9c21540578f2a22243e586f90e1e018c3c14053804e193c3fe842c806b00340058034807310b409380f502a60f12013c43103e210aa008c3f90c46228a001c02701360f9400183e509d61604008816f0a7e097412d87fd0072014a008c057043a097c008821a80730c8404e4035807200d41af404f811607f402788be813b07041d5407f80fe1de41bb86ec80ff0dcc1bf86ee80cf0b6c16c830500cd01e63dc87bf0efe08ac3de405587560bdc1d3405183f6231a027c64f0399009e01380788067243423d402789e213b414c850d002e0834013809b049a14fc0b4853d07a20f9c25281f1053a213c27583a511960cd401987bb0e421adc36b87b90f7e1ef43e1873b05a6034c0d1877f0e16107c104860706d203ba019c3a5109e093429e84a50a7e0f44098833500fe182401b83bd0abe04243a180d901ae1f740d18209083e1c3c315843d0461009e27682990a1a005c275809b049a14fc013805100aa02cc02781e707a203cc10b800d026e058421080b5077a002433689290066067431e8207071e027214ec1f710e10a0e19a884a842f014400582590021081623188ce83cf01442e88011026902d62b78421114e196a059c3e904be14fa02ac02700a20afc12f8010809f009c02780110322014602880b50705004605984ff0021013e12e825904be0034175401180aa0fa4008804e82b3097412f807280230bcc00840518982056402882f30909009e1f385d105e212fc40383ab004e0b3410b84808063147429187ee802f00c400b888f0e5105de16b80e506560fda079c3e707d219f417d86d080ff11043ec4031802e1822016c1ab04da220a00bc0310fae03cc01887f10f821d743cb802d03ce005c3f685530fc9005e0d286970f520f441f38849045e1a3c27980170a4e0bec3ef4017887e1f943e68177066a1f5c36286df0d2a16942cb88ad0b0616b430e82ad052e23a414187f9010601fc3a2801709a21f7a0f3c03110c1019610286ca806300b401884eb098e13ac38d83e707d2019427584010536095429e84c1033f1f843ee80c98abe1ef2032c3e907ce06041fc840100ca079c09b406588020fe414e819f058a019406487dc858b0fe42b587ca853b01cc004800d00161a4a0f3c7b900ca1ef20cfc76f0ed6019624c84c10a2e14f2018c02d00621eec03287db0aa61f52032c01907ce0fa403287a30f221d5c3dd819f09d61f62032c0650fa900c6016829901360064018875b09d61d4c2af875e80630f9c1f488d707a2079c018807989d60a72018c4eb066a06940d782c50f7e1f0c09b851d04aa182c29e8607098201e43bf820909da00c408442c5806e067e19a81a5045214741de85970cba14bc276819f0d4e0a8612a82fa83cf0fa41f383d109d60da40f3829d8f3e1eac2af87a683cf069419a81e7057e033437e853d03e2130428c87e10c1621cc303874711d207dc25041e7866a0694114851d0c1613a4303858511d201ec14e86f3026e220c434873b03ce1c2a14ec1a5066a14742cb85f9077a1ac435f41cf83ee094c0e74161801200340b0429989d606020cec009001a002c3204161801619920a1c33d055622b2083c19d020e050a082c6350b21012e14c804a805b000c3eb802d01e70fe439887cc805b000c3f887c10f521e5c19a875d0fae1a5c36f869501e61f942a9868f0e0a21440b0810509e6017c3a2861d0bf2181c315843f0fbe0a5c18b87ff1022005c155802d11e20fcc1a9429780ea0efc1a44283911609f42b983bb02ab01d41a44105834a182c0aa85270fda04143ef427d892e040c412412984c204a20f4c44303d101ae0d4806a848b12e40b78677108214ec1f681c5030e121428b83030c9e1ab421940a38a16028a003c43d000d033e28580ce821f10040874241811a0de2094c4c5025108d62848874833f00340cf42318a1222320f4c50903d1018e1bd8062840308cc1cf406b867201aa0fcc08d103d01e61b2807880a3130402841d5883a08d20e1c08d09f506de19b8898834310e43704173811a143a0b1c1af03a905860d2813b0b2e) (ReplayFast.packedGroup 6 0xee3f2808d06da1ecc1e983af117a1a0401c8081004a070c36d86c10d22068c086841d051a178c2f385dd0ae615c42bd803b0206051c08b83b301e10436279843e81cf17d42fb85e1021a164a026c0e7009a169c2d485e1021b15b42cf85dd0ae60a340d684050236051c03b803b020606842c7865680730d3c31c8039000a1fa205ac04f0fca07840ed870f00e61c9a042c04f069e0e44452804f89d6013c27780030f661e543f383b7016a0cdc04287830faa04343a185090f7e0dcc27686090f96068c07b410d8e36038e0868180816b1f9c28d80fb0e05021604287b3009e13bc0014085816a1d0c30481a301c6081c042838f0586013c3ea8097026e081428a81d70f9610d41fc810109d613bc3f387950a360cdc05984e90a5a224a05ac0e3016a04361038253039214fc29e832f064e07c2071c1dd01c5013e02780b481eb13ac124404f809e038e27587e68167068c080817c809f07740718743009e016c00287b30a3614ac3d3833b040e13bc27687950f7e04242598363016613c428a8727086a117422f81a30f06063c38782890bfe180c0eb81010042204c2c289250a5a1052059c4ef0f2a013c3d387bf06c600143d983d30a5612cc276810901c6016c28d833b071e02cc3c185f90bfe17f414486050ba6204c3308351072e0a9416f80f50fba0e94086852e81eb12e4150820b090a10ac07a82e6821b0fec2cb841303621822071c1dd04a607f419781cb10fa14f206dc253030102ee1c7845d0a29013e27587e70176117c38784590f9610d405a804f0e8613c412287270fba075c080810d0c4e161441681710eb502ee27587e702c2077205ac4eb0f8d013e0fe8389080e1fd402786a50169013e1c487f50576101c071804e816b0ae41ab88c0810b021412c87e8810f13c43934085810a023400c87e4810b021404687e508ba02d406d805a810b02343f2845d000a1ecc38784eb09da13bc30480db0fce1f2c3ca87a700b60edc05d80850df2217c41b86b0810b11740fe81cb010a021c43e868a84b302343f285010a061f5409187a6846f0ebc144845310c903be39d80ef0e6d036e06d883e843f001438d4189800a026a05cc0b9000a13ac28240b989d61af412c87e080db096c014853d064e086c26588430312248c10f823700da02e2092c1a3107101fe03f847b068e049437a425f8f661e0c37c87270eb60dec048425d8f6614943ee42598a4a1eda095c7b90f7a12243df40c38256030a128c2e30b1909060d285a48473094400642358a7a038c29d42318ea21d6429487b081b70e1422e82b7100a0c9c06d42178a7e095c006421590a20cbc0ffc1e70a7907ee38585650e1d049609286ee83df135c26888b70019079e193805e839f13bc3cc419788fe0c84241419188fe121418182f4823b142408e418f8f0622043e5417f8e421e7c37986b108f20ec20b8c84101f2097c12e800c81f3210429f834d07da0032070c25704aa003206dc35d01c20d6204ec0db01f1009e04e802682af12e40ab820a82cf038c4594161840e0e2428a41598f721134385415783ca12120a0c3ed07d6003202ac1ff00a904de3c186f904121c3a09ac2630019049614486ec80cf0c6c03340b791a61e3a04cc525120900561d783371071003609b8009016e003404c400b8c9a05ca004c1370016003400480150abe13ac32840f381e623fc3db40e186ae03840134123870a0adc22e8359013a009c070835c820f0b8c25a847481f700143d940ef87b60f4c3a480050e71014e1e1800501de014c3c440f38f0e0a243e740ef80a6196206fc277055d034e17e87b70f860ebc3cc40c783b6068c2278240816b117c06940b3872a0d841c7838d0f061e5414483af09f902c6070805e8097041c02540a384ae09ba039c209111d017e1f7800507e101763f287d710221f7a02ac23904dd014e19b83350f39010e091819b028100fe15a833105ad00e63d987bf0cde1e9a01ac0c70e0900a612d853e800b092c0028029000619dc25c853b00a60492014c029000a017c02e88488053001415080c0800b092c00283e50a7614fc0c78055006a07bc01c824d0181001612580050052000c077803f0536010c0c0403f8d3a0602014c0050d1d005e0748170800b092c00280a3002e000c07780fb001200340058137002a15ac0e78072802f13dc00280c110a20f9c129853d007e132c0fd824b002e0a4c279843f014607c434b817f0392074c01481730aca085432540a387d222ea002c4eb0009016e0f387a6800b030427980b100b6001412580a3002d016e077869d0a7e016c11740b1800a092c060803f002e13cc051c68902fe13dc14982910a4e13e409880a30aca1f2c39381970faa193411a40a38e42076c014405d87d20f9c0798886807f0fa41f3869d01bd00a63dd878d0f7a1ee439082170c960682002c24b007213cc0bf8689016202cc499823307ce0fa40fd815701e6064405b80b502c2002409b8669026a017401f802909ee190c31f833503b6001411a864d0ca6192c30f85fb0b7e18bc302812f004a028a059c24b00720302058c24b007203bc05980b10d3a24cc06fc0f3110e02da058c0b10a7a09740ac80b70ad204da058c4c5016202da06dc1670dde0dd4379405581be036c02a85ce806b002401a421d80de233208ec4b1023905ee07a812c81ff)) (q (ReplayFast.packedGroup 6 0x19b203ac5610ed101c628480f6806b00d438d4061800a12e4216842b056a0acc0c88037830a05ea01ac03700c21d1c01a8123030207dc0648253098605d405881ca80c300d403a87d900c206bc05d4061806a048c3d58005010a13bc3cc80d30f861bf4494806080ab05b413740358fce1e1c3e1800500e21dd427780d30f320dcc03a87d909da1f3c07985ff102617b411584c90fc20a9402a84b90cee205c01a80cc80eb107401b407182721f0a030c4f10e550166038807502d500c60ee852b0e36046c1e8853f0ff60f4409b810704a603bc0d5850b04860154002807707a61ef419d852b006203d43dd841f0c0e18ac0308189080200143df81e90e160824278805880c301543de800500ee0cec15382470666018207ac3d104aa095c40d800c802f095c00b40898a1a1a3c28684f50fe101de03b8088806b0c7c01a40a98a4a1a5439482410b2216bc31a8397053e05841cc8477015212ac07a416982d219dc126822f063e0c8c01a414b8296052407a41c383ee06020d7c207030104d609a82e883131df41e9877e807700ec3d341358bde062207ec261026902963ef872503b61d02020c5e70bc6039c07e8041014a06620d6c0c50216165a0cfc7c10f52116c1e980050f69063e37f871104e21d120b7c19f0b4505ae0c7816e81eb03d40b58250834305ac07a892e81ff05ac07a80fe805f03d401740cf81ea05ac067400781ea05ac003419f82d615da0ccc16b0ae106560b58574831f05ac2b6418982d603d43fc404181ea01020bec0f50ae505be07a858a82c305ac07a8862818b03143ae403182c200c20a1c50d02e6083438781430f95009e23082b7070e009a0b5c6b702de05ac362416f89d61b04364855f0d6d05ae2b286c0803b1f9c393801d04bd058635185290f6d055e22f81478972035a09bc93303b903d609b84eb01e9050e2288172826f04dc36f40f581ea1b8a09bc6db0aca1b5a097c52b043d01de03b87ae82370bbc3d3401d835e007438081d90dcd03d636d855f0dad036e1578313062a0e5a044c4eb0f6d021e47b86070bf621fa02cc79f0e761ebc39080870de501360448059009a1294275826901af14f42ef853a8113016404480db006e04dc044c059094a1fa427587e7011203240ee408980b21fa427884a509d61f9c39380610e8607640ee87bf000a1ecc0308817020e13bc04487948193094c29e405981ea12a4275805881731ebc38587bd0f721cec390833b09120fec28580b2810f0cec0ec81a3023501362758189009a067a02cc0c90fc1013602c8459074a117c043804d0f6e1f3c0b787130f0e1f0c11b81ce809b016422f804d01ae1c3a026c05908b201341fd8108809b021c05c804d0f0502e625281810e36205c083805908b20e9404380b9025e01842af84ef01a601e440986630a5e08a4304412f894a11640978817020e11642af87b90c1207ac418412f8f961ecc3df8237028d036e0ea87da80b3050c06d874303021f5428480870f0601643f480050f661f742008435094a02e440b8107035604bc3878465074a1f2c4908146825f018409781df094a01643f48817000a013c278825f028f13bc3ca4087894a1174231846900b204bc1d281470f961fa438787d501b61d0c0c08817020e0664043414788ba050e09781378abe1aaa097c7d90fce129c3f040db8e36129406d853c8017023422280990015047611082290432041a08dc50b0b29007600e86e903be1c5a048c1c7086502261bb8090804f0d741ac8089004d04663dc848d0f79038607081410a7d043607e810d1235045e08b823080631d7c01880050d45041e1478106822f00143594111835201c40dc410d89c2138c2738110820f1d7c27582930eb903fe28580fe805f00bc08c406d800a01b2016c50b005903ee2838142806b12e401a40f18802041a012c50b0049039e21b827c812b10dc08e400f801e025205ac2630c9d025e1f08083041d02163db87c307a61eaa03bc55f0f65018602786f880130a8402a84d707da002202ac2a10a7614fc25f8257001101362af877e806300c4357875e80770d3c1e980fb0e5d00e604684510d0900d60b5815680030d3c02787e5006a00043a1825304290006042838b0f2a013c3f28035000a1ecc1d783d30d1e0d3c444836d04ca023404b86c10d22000401c81c3004a00ec040830f105e0c4c18882a90faa1a7400680e910ce095c25c80550fba097439383970346184c2ed859b0bfa185c204829710160fda000c085016a0e2c3ca804f0fca00d400287b3075e0f4c347834f11120b0c1b6808d0d821a4430385ad0bf6176c32a88bd02e610d427b8727034623c4086869d009a1f7412e8267072e1694170840907f60002026c4b9046a065201dc085016a0e2c3ca804f0fca00d400287b3075e0f4c347834f11120b0c1b6808d0072070c04082a5007617e42fd864d02e610d427b87270346043420e867f0ba61ecc34887dd04ba0e5c2cb840904f500ee027868f0fca02141c58795007604bc13f403b809e1f9401a80050f6602141c58795075e22f4347803b051613cc3e5403b809e1f94046836d006a00143d983d3010a0e2c3ca83af117a1a04108803901020d3c4448025038602d434782c304ca025c36d86c10d220134073806107ee18642bf817300761c9c03b80730b3a1c3c2f084450519) (ReplayFast.packedGroup 6 0x2ac25385250346035c1a08337075e000c2cb85a509d2247c087862b0c3a16bc145828701b60174257840f0bc606f4020806b03310396079800502b20294292815702a2042c24f81d30246036409680b3034603340948487017603bc08d833b0b3616442cb860b0c32204c2fc860702c6039427a80ed01720ebc1a483f70366134c2074163800a056c0afc4f50169056e19d83af06c623a41a4807b043905660ab81d3024a054407980d9000a04b405981a3019a035c094808509ea05e411e80ed022a03ac1378337012202ac12180fb049a013c18781070176046c05c852900fd055e09681db0d51054e01e846705b905462798084825b033c39d86a90aca056a00ec1ed0039030e0ec80ac80f3214412980790186225a01bc12d006e1d8a0a5c53501e504b6205812c8283147c06c83d5066e0ebc29b859b04860304309823304f2244a09bc3af072d021e1558287010d04b606880cd0912029a05bc0b70f2900de068848b0199004e01b812d08fe1214009849b063e04da047c4e3011d04e61ca83cc826f0e5417a4031878e00c209ac2ed006104c62eb8084811f1394047405b8a4a016a012c253004901660fa82388037006c02c404b88ce012a00fc01f0341030e0c680c281e31494078412f875e2202094c545014d03b607680b4824f157403a401d83f60382001c0030039029600180a4824b000c0b141238006063a08ec0030339046e001819e8233000c0d64115800605a2054c0030151031600180c48217000c47c41098006054a04ec00301390176001805c81ff000c09340c18006030207ec003045903ee001822e81f3000c08540f7800608fa07ac0030b7503ce001873e81df000c34440e380061a5a070c0030e21036600187c081af000c34a40d380060e4a068c0030fbd033e0018744819b000c3f240c980061faa05ec0030f0902ee00187a88173000c3f840b580061e5a059c0030e5102b600186fa8157000c3eb40a780061f3204dc00308e10266001846c8123000c21f408f87fa0ffc07f402d80061d143d4875d005a1bea045c0030f521e143cb85cb0f990216001868e80d3000c34a875d0fbe02ac053806880c7018c3dc405580aa09ca032c06500c101fe07d850b075e0fe403b860b0b4a033c0108083037a18ac2d7828b012a204409a83968053094c014853f00f207240c6814080f314ec0c18140800b0014018405b88ee052c23a40358e4e1f743d3805b0f961c3c19d83fb0165000e27784eb006a000c4654077867609b41a940638e421e34385877f00c61bca03ac09b0fd901a617282e102d5019634e814080c31a7440d821680a308cc12689330a7a079c06e8822809f135c15080e080631ecc3d780770aca1ed2012c1ff10a100763cb833701310066101827480130ba4068400389e213b402880190136001403b800300c2007400485c30a360cdc1de855f0e861e0c0d1802480130024018852b070a01940c0400980a2042400c809b000a01dc19b8003077a157c3a1804f0e1e002437c401d803a1242030c01d0922006400185090d3d01463068002804b0dcc07b400786c6075c0d180fb07f206fc080860b0b2213a42cb8021055a16d4303862b102616142fc828b004a044414b8006803b13c400e80318062018400c8003068214ac2af80d8803b026c00e845f01ae014404d82b103ba095c07c40518136014426184c5001a059c07c4051803a117c06b809a803b026c002817100c2000c00c812309e214ac2af801c8033006404d805100f201d4034854080f304a40a040758986131400684290ce101a607e82bb01220d7a030c0030abe013a00cc01900a3026c0ee825303ee00a629f863703fd006602884ed0136001403b851b066e000c1de83410a56182400c8061070a07bc03f81310bf2165c0d2810700520602030c09b00c20a8c034809b00c2023c1f5814101fa07240f8818280d314ac0e1406186b60fac1f680fd1085014604d81fd0712022c20388bf039a0fac05a404d80d202f4056400983be0404092400389da13c41a08009009a11740018077066e1ee43dd83f905fa14ac08a84690e1610d43df8493123a1c84028873b0a1202ca026c7bf0f72124c004891d068214ac02680030f76045403b82fd07f210dc19b80750e7614240ee84f10e4202cc030870b0412019437986b110a901d603b834105fa13c4028c7bf0926002448e872100f2014433085610a5e1da4114807480a31c8431082c100a21c2a03cc3370f7e2474295879f0a0e018435880e30de501861fc84930bf217fc2fe8597102619840af81b10a5d01363df87b90926002448e8341025e01dc17e8337009a0e1442a838f0de6018439d84f10e421ac42fe86610ac214bc3b48229118a01d6014810680c300c4278817e809b14ac38d87bf009a15843b481f70a2901361a0812f05fa01343cf8077066e1efc004891d0e76018403a815909e202e203ac031001213c4104817e80c3055c030404d824600261a084ed03161ee402680750efe1efc2258493025e0bf42a387c5001218241b5807909fa055c2ff88d10e1501e61a080030f760bf4042404d89da04643dc87bd00ea24741a087bf009a01e430e88130c62198c40e814502a21f1400284f105fa1c842978229023a09340834029902e07dc01486dd108a0c9c288407580ea1efa042c79f0062))) (q (q (ReplayFast.packedGroup 6 0x50c326861f0012094c33b8034801303cc3548001003a0474002800900321f2c38787bf0fba007c27a8794803f0dd400f40398286193430f80358aca0702004c03501e61aa4000801d023a030427a804f00a2002410987cb00720fe43ea403581e61aa4000801d023a030400280650112004c01a812b09ea02dc2b287cb0e1e007c3ee4035823a00ec3a187dd0a4a00d201dc01d007d004e06080610d3a001425c823500260dbc006400181e60004014c0c103e600a2001c5890181000607980050032000c35487430346000404887cb0faa0fe401c87dd0a4a02343df84f50f2a0dd419b8112807303cc06080050a6a023427a804f00a6022402881730eb61a0c326400181e61aa400c874303461f2c00180c1000a0234032806100361efc044803b0f4e1f7419d852507f6182c45680770c9a0a9403e81730df210d4084803d0002019a00cc4f5007200262b28091000603cc06086a9000a02343dc873b0d0e1e343dd80af03460cdc1fc8009018e182c2cb859b069e013c315861d0b7a18cc09587bd0d5602541b880e701e200642478891095e037c2f185b902fa23940a7403989ea000c07980c10d52001429a806500a61594004401b81820184032869d0972051c028823508c20034191801b049d002604487b90e761a1c3c680af00721e7c2248473001100fe2b28039811202343dc873b0f7a1e7c057844903460fec01f400b8f2a1f743ea875b0e4e1c3c19b81a5003a002a004c1730c96181404b864d0bf6010c02085c70bb616fc30f81a3011a182c08683fd011e040c24b81b50372044420a8225068a065401c85a10be20f7c0044047820a11da008c495051600440204045825e188c11540398bf623c42fd8337068e0a1c48d816f066e17ec2ed8349009a244a00fc1010a4a0cdc1fd8173007219340d381a90c3e17ec1b38411003e010e19b83b902a9010619b828b076900fe19d811280631d6c0e287dc804f02ec07780cf034622b200dc20b0972047c04d842a80331ef405787bb10d61efa007c55300e9000e0428041024a000c11d853309ea006c0018125024601ac020805d025a055c05981a303a603cc11d80050272006402280eb0196066c051826f11ba2334006824d06c20e1c03d800f020e057405d80ef023614a40cb810b00ed006e0ab852b085d000e0ab8125024601ac02e803d03a6000c1d683cb060e0c24076801b08c2009c02182d7007e02ec077811b01720a94006828301d201bc46680b100c203ca00dc003079603b40188337008e055c09280d9019a04b405981a301ae03e4055801b0092041c29480f309e6013c09480910176046c05c83f900ee06fc0dd82ad00fd01260928041040203ca00dc157015603e41e580ed00620cdc1d682f9008e036409680b30346010409280a5006e129c20085250b36165c309863303a2005c1008141024d005e1728525006e11dc2fc833701ae041c0a6814902c201a400d83d70692016c1fa8227017d000e27a8125008214cc1198049008e048c035805d007a055c0e980ed00060a1402582ff0252005c07c80ab0122022c04f84830daa04cc41d813f027a0b3c13588dc81170fe40ab812d0166068c01b8117123e0cdc02fc00501e5005e09480ed02ae041c091806b008200f409680b30346074c2308027017603bc05c8335012600dc08b810b0482165c2c1861d01160d2a001c0ed0006055c09280410a6608cc083812300d6017406c803d061a0b7c00b8461004e0b5c05d80ef023602e4152833511ee181c2ed805f026a14a409b405f8a5604b40ab80b3034602940c38762802f0104001830d05be03b40ab81250a6608cc083812300d6017401e80cd025a02cc0d180f90156005c0528037022e10040e886330c5a03f41c3815305aa024406a401785be036429581350ec614a419b83af07f209042d7839707aa046c027807480070124092806b00820174111833109ea03b400b805f01d2003409080f902ae049402e82c30166000c096405f80ba0cc4092812300d60104111815700920b0c059812d03a603b400b80f90142000e05280ab0802033401b80d90a5613cc3b180910aa601d400280fb000614fc29e834f0436017a050c53304660124023803d013e120c36a81331076028409f4017824a048c035804100ba088c2998233007a074c2308043001a005c049c09f0906079409f401781da055c035812300ba009c05d8335024a010408d80ef0a6608cc083822101b2033409680b30346029401b811701e600142798017075e04a408581930152165c0a4810302c901c62a980cc80bb03cc02e8157019a0104035812503a6024c0558071049a080411988d88127049427a80ed000a14ac0ab8065022a03bc0528037085e055c05e812d0166068c09480ff104101c60028157020e14a402e84f501da03641d780bd06e60cdc295812d0166068c038876280bb055c02e4041808201aa045c1b3082501ae0968093018602ca020c0f3010a13d4092806b01de00140a880410212055c05e812d0166068c094848701da208406881150156022c1d780d880d700140a880410212055c05e812d0166068c0948487024a092c076806501f2208402780d080bb0334064855f01b101060ab80b302a204a4243812d024a0b0c079800501b20564052849f021603941a7806501f202440af8003819a) (ReplayFast.packedGroup 4 0x78c043802d0232182c03b82ad00e618742fc862b0106020405980e7008600ba007c009015602ec06680bd09ea02d406c811b058d0036006802901e50036004800f001a034408584f508c20024067800b0236036405d80c1016a02e419a801700ea001427b86a9075e14940d180270066182c2d28021054a02b430386170b060a14101803d02ee056a00bc07101b1003e00480d9014e033405e800d01a2003c002804502bd003600d80f2801703cc00580c10052019407c400b89ee13cc00480cd018203cc03280ab009e034425380050a4a10040598029019e068c01b80d9014e024427a80b5066e0ebc023859b0b2e247c0a286130c660a2c0e884d5002d002627b800189e6006406080f3001a002403682530a7a086c42880010d5200140f3807909ea0274005801d013a00e200cc001001a026406080f300122144129853d064e1294354801d023a001429a808d03de13d4268808900a601640a1802b01a6194c317801f00320c6401882a500ce015a00cc7b90f1e006437a4031823a007c069802b0132023418c82a500ce1594031401f8f761e4437b8019875e07e2006c0c101e6002442882530a7a0c9c3548001003a0014046869d00ca19dc006808901ba050c098864b00321f2c3d3833b0061006607986a90002007406080650112)) (q (ReplayFast.packedGroup 3 0x13c02880ab0176046c0838529000d00360028001014e02cc00480cf0346000c07080d10a4a008c066400989e6002406c800301c2030408e80a701e6001442884f701660404005803701a2042c207861d0c4a160c00680bb00f213d405681b701690036002834f0676009409d80dd0262041a005c0c110a2094c29e8327000a14d406c800301c2134427a804f00b2014c05a8051015a0ebc08381eb034a20e2001c00b001a03bc07a800301c500362798009001a052c0148074801b002406780a7001a02ac1fc8091001602ec06b80cd0182003c0a58075000a13d4028833b01b2046c05c80b5020e031400883af0a52) (q (ReplayFast.packedGroup 2 0x30407b80f901c6002c03c40078002023400280ad0006030407980650d3a03bc0fa8253004a03a402a4005800202340af8001011a02cc00180e1014e0404000808d0166000c07081eb09ba036400a805e800313dc27a84f3000202d405980d90006038400480cf01ae030405380f3000a0ebc19b800d0026) (ReplayFast.packedGroup 0 0x4284f709e6000404680b3000603840538101000a02b40038001011a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h64 h112 h120 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2223141 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1414,(R u57 Z2499 57),Z3713⟩,⟨Z490,(R u65 Z1679 65),(R Z2750 u125 125),Z3918⟩,⟨Z860,(R u70 Z1940 70),(R u57 Z3010 57),Z4033⟩,⟨(R u71 Z1144 71),Z2242,Z3335,Z4106⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1481,Z2615,Z3778⟩,⟨Z579,Z1744,(R Z2801 u120 120),Z3944⟩,⟨Z929,(R u71 Z2000 71),(R u57 Z3117 57),(R Z4055 u112 112)⟩,⟨(R Z1214 u120 120),Z2317,Z3445,Z4125⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1532,Z2653,Z3837⟩,⟨(R u70 Z661 70),Z1798,Z2847,(R Z3971 u120 120)⟩,⟨Z1002,Z2117,(R (R Z3261 u125 125) u128 128),Z4072⟩,⟨Z1345,Z2360,Z3568,(R Z4144 u112 112)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1578,Z2683,Z3876⟩,⟨(R u71 Z730 71),Z1860,(R u57 Z2924 57),Z4010⟩,⟨(R u6 Z1076 6),Z2223,(R u64 Z3279 64),Z4089⟩,⟨Z1384,Z2395,Z3642,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1421,(R u57 Z2506 57),Z3721⟩,⟨Z507,Z1707,Z2754,(R Z3924 u112 112)⟩,⟨Z895,(R u70 Z1949 70),(R u57 Z3014 57),Z4038⟩,⟨(R u71 Z1152 71),Z2259,Z3352,Z4113⟩⟩,⟨⟨Z88,Z1488,Z2639,Z3784⟩,⟨Z596,Z1757,Z2808,Z3951⟩,⟨Z939,Z2005,(R u57 Z3124 57),Z4060⟩,⟨(R u57 Z1226 57),(R (R Z2327 u105 105) u125 125),Z3470,Z4129⟩⟩,⟨⟨(R u70 Z279 70),Z1561,Z2658,Z3854⟩,⟨(R u70 Z674 70),Z1828,(R Z2854 u120 120),Z3975⟩,⟨Z1013,(R Z2140 u58 58),(R u64 Z3267 64),Z4076⟩,⟨(R (R Z1370 u89 89) u123 123),Z2365,Z3574,Z4148⟩⟩,⟨⟨(R u1 Z373 1),Z1614,Z2693,Z3896⟩,⟨Z771,(R Z1875 u5 5),(R (R u57 Z2929 57) u58 58),Z4016⟩,⟨(R u70 Z1091 70),Z2227,(R u64 Z3283 64),(R Z4094 u112 112)⟩,⟨Z1388,Z2424,Z3652,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1451,(R Z2565 u58 58),Z3735⟩,⟨Z521,Z1721,Z2760,(R Z3931 u120 120)⟩,⟨Z902,(R u7 Z1965 7),(R u122 Z3093 122),Z4045⟩,⟨Z1158,(R Z2270 u112 112),Z3380,Z4117⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1510,(R (R Z2644 u113 113) u123 123),Z3801⟩,⟨Z616,Z1769,Z2813,Z3958⟩,⟨Z949,Z2038,(R u122 Z3203 122),Z4064⟩,⟨Z1274,Z2332,Z3496,Z4135⟩⟩,⟨⟨(R u71 Z309 71),Z1566,Z2662,Z3861⟩,⟨(R u7 Z701 7),Z1841,Z2863,Z3984⟩,⟨Z1032,Z2191,(R u64 Z3271 64),Z4081⟩,⟨(R (R Z1374 u89 89) u123 123),Z2382,Z3593,Z4152⟩⟩,⟨⟨Z431,(R Z1637 u128 128),(R Z2699 u120 120),Z3902⟩,⟨Z814,Z1892,(R u122 (R u121 Z2976 121) 122),Z4022⟩,⟨(R u70 Z1102 70),Z2232,Z3319,(R Z4098 u120 120)⟩,⟨Z1405,(R Z2433 u112 112),Z3665,Z1405⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1476 u89 89) u125 125),(R u122 Z2581 122),Z3760⟩,⟨Z574,Z1731,Z2784,Z3935⟩,⟨Z911,(R u71 Z1988 71),(R u57 Z3110 57),Z4049⟩,⟨Z1191,Z2299,Z3390,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1520,Z2649,Z3828⟩,⟨(R Z628 u69 69),Z1786,Z2843,(R Z3964 u112 112)⟩,⟨Z977,(R u57 Z2074 57),Z3257,Z4068⟩,⟨(R Z1293 u58 58),Z2336,Z3519,(R Z4140 u112 112)⟩⟩,⟨⟨(R u71 Z313 71),Z1571,Z2675,Z3866⟩,⟨(R u71 Z723 71),Z1849,(R u57 Z2920 57),(R Z4000 u112 112)⟩,⟨Z1045,(R (R Z2217 u105 105) u123 123),(R u64 Z3275 64),Z4085⟩,⟨Z1378,Z2387,Z3615,Z4156⟩⟩,⟨⟨Z472,(R u1 Z1647 1),Z2730,Z3910⟩,⟨Z845,Z1905,(R u57 Z3000 57),(R Z4028 u120 120)⟩,⟨(R u7 Z1120 7),Z2237,Z3327,Z4102⟩,⟨Z1409,(R u57 Z2490 57),Z3707,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1418,(R u57 Z2502 57),Z3715⟩,⟨Z493,(R (R Z1687 u105 105) u113 113),(R (R Z2751 u113 113) u125 125),Z3920⟩,⟨Z863,(R u70 Z1941 70),(R u57 Z3011 57),Z4034⟩,⟨(R u71 Z1146 71),Z2253,Z3337,(R Z4109 u120 120)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1482,Z2616,Z3780⟩,⟨Z580,Z1745,(R Z2805 u120 120),Z3946⟩,⟨Z931,(R u71 Z2002 71),(R u57 Z3118 57),Z4056⟩,⟨(R u57 Z1220 57),(R (R Z2323 u105 105) u125 125),Z3446,Z4126⟩⟩,⟨⟨(R u70 Z274 70),Z1534,Z2654,Z3839⟩,⟨(R u70 Z667 70),Z1799,Z2849,(R Z3972 u120 120)⟩,⟨Z1003,Z2126,(R (R Z3263 u123 123) u125 125),(R Z4073 u120 120)⟩,⟨Z1346,Z2361,Z3569,(R Z4145 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1579,Z2687,Z3877⟩,⟨(R u71 Z732 71),Z1866,(R u57 Z2926 57),Z4011⟩,⟨(R u6 Z1077 6),Z2224,(R u64 Z3280 64),Z4090⟩,⟨Z1385,Z2419,Z3644,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1427,Z2541,Z3722⟩,⟨Z510,Z1710,Z2755,Z3926⟩,⟨Z896,(R u70 Z1951 70),(R u57 Z3015 57),(R Z4040 u112 112)⟩,⟨(R u71 Z1153 71),Z2264,Z3372,Z4114⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1494,(R (R Z2641 u113 113) u123 123),Z3786⟩,⟨Z599,Z1760,Z2810,Z3952⟩,⟨Z942,Z2011,Z3158,Z4061⟩,⟨(R u57 Z1229 57),(R (R Z2328 u105 105) u125 125),Z3472,Z4130⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1562,Z2659,Z3858⟩,⟨(R u70 Z677 70),Z1833,(R Z2855 u120 120),Z3976⟩,⟨Z1019,(R Z2141 u58 58),(R u64 Z3268 64),Z4078⟩,⟨(R (R Z1371 u89 89) u123 123),Z2372,Z3577,(R Z4149 u120 120)⟩⟩,⟨⟨Z391,Z1627,(R Z2694 u120 120),Z3897⟩,⟨Z777,Z1881,(R u122 (R u121 Z2973 121) 122),Z4017⟩,⟨(R u70 Z1093 70),Z2228,(R u64 Z3284 64),Z4095⟩,⟨Z1389,Z2425,Z3653,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1457,(R Z2566 u58 58),Z3737⟩,⟨Z522,Z1725,Z2764,(R Z3932 u120 120)⟩,⟨Z905,(R u7 Z1971 7),(R u122 Z3094 122),Z4046⟩,⟨Z1163,(R Z2272 u112 112),Z3382,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1511,(R (R Z2646 u113 113) u123 123),Z3805⟩,⟨Z622,Z1775,Z2817,Z3960⟩,⟨Z950,(R (R Z2061 u112 112) u120 120),(R (R Z3208 u125 125) u128 128),Z4065⟩,⟨Z1283,Z2333,Z3508,(R Z4136 u120 120)⟩⟩,⟨⟨(R u71 Z310 71),Z1567,Z2663,Z3862⟩,⟨(R u7 Z703 7),Z1842,(R u64 Z2876 64),Z3986⟩,⟨Z1037,Z2193,(R u64 Z3272 64),(R Z4082 u112 112)⟩,⟨Z1375,Z2383,Z3596,Z4153⟩⟩,⟨⟨Z437,(R Z1638 u128 128),Z2700,Z3904⟩,⟨(R u65 Z824 65),Z1895,(R u122 (R u121 Z2977 121) 122),(R Z4024 u112 112)⟩,⟨(R u70 Z1103 70),Z2234,Z3320,Z4099⟩,⟨Z1406,(R u64 Z2438 64),Z3670,Z1406⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1477 u89 89) u125 125),Z2583,Z3763⟩,⟨Z575,Z1741,Z2787,Z3936⟩,⟨Z913,(R u71 Z1993 71),(R u57 Z3111 57),Z4050⟩,⟨Z1194,Z2301,Z3410,Z4122⟩⟩,⟨⟨Z163,Z1522,Z2650,Z3830⟩,⟨(R u6 Z635 6),Z1789,Z2844,Z3966⟩,⟨Z981,(R u57 Z2076 57),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4069 u112 112)⟩,⟨Z1328,Z2340,Z3527,(R Z4141 u112 112)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1573,Z2676,Z3868⟩,⟨(R u71 Z726 71),Z1850,(R u57 Z2921 57),(R Z4007 u120 120)⟩,⟨Z1048,(R (R Z2219 u105 105) u123 123),(R u64 Z3276 64),(R Z4086 u120 120)⟩,⟨Z1379,Z2388,Z3620,Z4157⟩⟩,⟨⟨Z474,(R u1 Z1653 1),Z2742,Z3912⟩,⟨Z849,(R u6 Z1912 6),(R u57 Z3001 57),Z4029⟩,⟨(R u7 Z1127 7),Z2238,Z3328,Z4103⟩,⟨Z1410,(R u57 Z2493 57),Z3708,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1419,(R u57 Z2503 57),Z3716⟩,⟨Z503,Z1693,(R (R Z2752 u113 113) u125 125),Z3922⟩,⟨Z866,(R u70 Z1944 70),(R u57 Z3012 57),Z4035⟩,⟨(R u71 Z1148 71),Z2257,Z3339,Z4110⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1486,Z2618,Z3782⟩,⟨Z587,Z1746,Z2806,Z3948⟩,⟨Z933,(R u71 Z2003 71),(R u57 Z3122 57),Z4058⟩,⟨(R u57 Z1223 57),(R Z2324 u105 105),Z3451,Z4127⟩⟩,⟨⟨(R u70 Z277 70),Z1535,Z2656,Z3840⟩,⟨(R u70 Z668 70),Z1800,Z2850,Z3973⟩,⟨Z1004,Z2135,(R u64 Z3265 64),Z4074⟩,⟨Z1353,Z2362,Z3570,(R Z4146 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1587,Z2688,Z3881⟩,⟨Z739,Z1869,(R u57 Z2927 57),Z4012⟩,⟨Z1079,Z2225,(R u64 Z3281 64),Z4091⟩,⟨Z1386,Z2420,Z3645,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1428,(R Z2562 u58 58),Z3724⟩,⟨Z516,Z1716,Z2758,Z3928⟩,⟨Z897,Z1952,Z3052,Z4041⟩,⟨(R u71 Z1155 71),Z2265,Z3373,(R Z4115 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1508,(R (R Z2642 u113 113) u123 123),Z3787⟩,⟨(R Z601 u5 5),Z1763,Z2811,Z3954⟩,⟨Z945,Z2028,(R u64 Z3173 64),Z4062⟩,⟨(R u57 Z1231 57),Z2329,Z3481,Z4131⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1564,Z2660,Z3859⟩,⟨(R u70 Z679 70),Z1837,(R Z2856 u120 120),Z3978⟩,⟨Z1022,(R u122 Z2160 122),(R u64 Z3269 64),Z4079⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2377 u112 112),Z3579,Z4150⟩⟩,⟨⟨(R u65 Z405 65),(R Z1635 u128 128),(R Z2695 u120 120),Z3898⟩,⟨(R Z787 u112 112),Z1886,(R u122 (R u121 Z2974 121) 122),Z4020⟩,⟨(R u70 Z1097 70),Z2229,Z3317,Z4096⟩,⟨Z1390,Z2427,Z3656,Z4166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1462,(R Z2567 u58 58),Z3739⟩,⟨Z526,Z1727,Z2765,Z3933⟩,⟨Z907,(R u7 Z1976 7),(R (R Z3103 u123 123) u128 128),Z4047⟩,⟨Z1181,Z2276,Z3384,(R Z4119 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1516,Z2647,Z3806⟩,⟨Z625,Z1778,Z2818,Z3962⟩,⟨Z951,(R u57 Z2067 57),Z3211,Z4066⟩,⟨(R Z1291 u58 58),Z2334,Z3509,Z4137⟩⟩,⟨⟨(R u71 Z311 71),Z1569,Z2664,Z3863⟩,⟨(R u71 Z714 71),Z1847,Z2882,Z3987⟩,⟨Z1039,Z2194,(R u64 Z3273 64),Z4083⟩,⟨Z1376,Z2385,Z3610,(R Z4154 u120 120)⟩⟩,⟨⟨Z440,(R Z1639 u128 128),Z2721,Z3906⟩,⟨(R u65 Z830 65),(R Z1900 u69 69),(R u122 (R u121 Z2978 121) 122),Z4025⟩,⟨Z1105,Z2235,Z3321,Z4100⟩,⟨Z1407,Z2442,Z3689,Z1407⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1479 u89 89) u125 125),Z2594,Z3775⟩,⟨Z577,Z1742,Z2788,Z3938⟩,⟨Z916,(R u71 Z1997 71),(R u57 Z3112 57),Z4052⟩,⟨Z1200,Z2304,Z3412,Z4123⟩⟩,⟨⟨Z187,Z1523,Z2651,Z3833⟩,⟨(R u6 Z638 6),Z1794,Z2845,Z3968⟩,⟨Z998,(R u57 Z2078 57),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4070⟩,⟨Z1330,Z2341,Z3563,(R Z4142 u112 112)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1575,Z2681,Z3873⟩,⟨(R u71 Z727 71),Z1851,(R u57 Z2922 57),(R Z4008 u120 120)⟩,⟨(R Z1051 u69 69),(R (R Z2220 u105 105) u123 123),(R u64 Z3277 64),Z4087⟩,⟨Z1382,Z2389,Z3633,(R Z4158 u120 120)⟩⟩,⟨⟨Z484,(R u65 Z1670 65),(R (R Z2747 u113 113) u125 125),Z3914⟩,⟨Z854,(R u70 Z1935 70),(R u57 Z3002 57),Z4030⟩,⟨(R u7 Z1129 7),Z2239,Z3331,Z4104⟩,⟨Z1411,(R u57 Z2496 57),Z3710,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1420,(R u57 Z2505 57),Z3718⟩,⟨Z506,Z1701,Z2753,(R Z3923 u112 112)⟩,⟨Z884,(R u70 Z1946 70),(R u57 Z3013 57),Z4037⟩,⟨(R u71 Z1150 71),Z2258,Z3341,Z4111⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1487,Z2627,Z3783⟩,⟨Z590,Z1754,Z2807,Z3950⟩,⟨Z937,(R u71 Z2004 71),(R u57 Z3123 57),(R Z4059 u120 120)⟩,⟨(R u57 Z1225 57),(R (R Z2325 u105 105) u125 125),Z3469,(R Z4128 u120 120)⟩⟩,⟨⟨(R u70 Z278 70),Z1558,Z2657,Z3841⟩,⟨(R u70 Z670 70),Z1820,(R Z2853 u120 120),Z3974⟩,⟨Z1005,(R Z2138 u58 58),(R u64 Z3266 64),Z4075⟩,⟨Z1365,Z2363,Z3572,Z4147⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1608,Z2689,Z3882⟩,⟨Z760,(R Z1874 u5 5),(R u57 Z2928 57),Z4015⟩,⟨(R u70 Z1089 70),Z2226,(R u64 Z3282 64),Z4092⟩,⟨Z1387,Z2422,Z3651,(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1450,(R Z2563 u58 58),Z3733⟩,⟨Z519,Z1720,Z2759,Z3930⟩,⟨Z898,Z1958,(R Z3076 u58 58),(R Z4044 u120 120)⟩,⟨(R u71 Z1156 71),Z2269,Z3375,Z4116⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1509,(R Z2643 u113 113),Z3789⟩,⟨Z612,Z1768,Z2812,Z3956⟩,⟨Z947,Z2034,(R Z3183 u58 58),Z4063⟩,⟨Z1269,Z2330,Z3486,(R Z4132 u112 112)⟩⟩,⟨⟨(R u71 Z308 71),Z1565,Z2661,Z3860⟩,⟨Z686,Z1839,(R Z2857 u120 120),Z3980⟩,⟨(R Z1025 u5 5),Z2170,(R u64 Z3270 64),Z4080⟩,⟨(R Z1373 u123 123),(R Z2381 u112 112),Z3589,Z4151⟩⟩,⟨⟨Z421,(R Z1636 u128 128),(R Z2696 u120 120),Z3901⟩,⟨(R Z789 u112 112),Z1890,(R u122 (R u121 Z2975 121) 122),Z4021⟩,⟨(R u70 Z1100 70),Z2230,Z3318,Z4097⟩,⟨Z1391,(R Z2430 u112 112),Z3663,Z4167⟩⟩⟩,⟨⟨⟨Z35,Z1468,Z2579,Z3759⟩,⟨Z527,Z1730,Z2766,Z3934⟩,⟨Z909,(R u7 Z1978 7),(R u57 Z3106 57),Z4048⟩,⟨Z1190,Z2297,Z3386,Z4120⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1517,Z2648,Z3823⟩,⟨(R Z627 u69 69),Z1780,Z2819,(R Z3963 u112 112)⟩,⟨Z973,(R u57 Z2070 57),Z3237,Z4067⟩,⟨(R Z1292 u58 58),Z2335,Z3512,Z4138⟩⟩,⟨⟨(R u71 Z312 71),Z1570,Z2665,Z3864⟩,⟨(R u71 Z721 71),Z1848,(R u57 Z2919 57),(R Z3999 u112 112)⟩,⟨Z1041,Z2214,(R u64 Z3274 64),Z4084⟩,⟨Z1377,Z2386,Z3613,Z4155⟩⟩,⟨⟨Z442,(R u1 Z1644 1),Z2722,Z3908⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1901 u69 69),(R u122 (R u121 Z2979 121) 122),Z4026⟩,⟨Z1110,Z2236,Z3323,Z4101⟩,⟨Z1408,Z2457,Z3690,Z1408⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1480 u89 89) u125 125),Z2604,Z3776⟩,⟨Z578,Z1743,(R Z2800 u120 120),Z3941⟩,⟨Z928,(R u71 Z1999 71),(R u57 Z3116 57),Z4053⟩,⟨(R Z1212 u120 120),Z2306,Z3413,(R Z4124 u112 112)⟩⟩,⟨⟨Z188,Z1528,Z2652,Z3835⟩,⟨Z656,Z1795,Z2846,Z3970⟩,⟨Z1001,(R u57 Z2081 57),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4071⟩,⟨Z1344,Z2342,Z3564,(R (R Z4143 u112 112) u120 120)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1576,Z2682,Z3875⟩,⟨(R u71 Z729 71),Z1852,(R u57 Z2923 57),Z4009⟩,⟨(R u6 Z1073 6),(R (R Z2222 u105 105) u123 123),(R u64 Z3278 64),Z4088⟩,⟨Z1383,Z2393,Z3641,Z4159⟩⟩,⟨⟨Z487,(R u65 Z1673 65),(R (R Z2748 u113 113) u125 125),Z3916⟩,⟨Z858,(R u70 Z1938 70),(R u57 Z3003 57),Z4032⟩,⟨(R u71 Z1139 71),Z2241,Z3333,(R Z4105 u112 112)⟩,⟨Z1413,(R u57 Z2497 57),Z3712,Z1413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223141 ok2223141)
