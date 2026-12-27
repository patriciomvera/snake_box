import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 70926889590849) (lf 155653) (lf 155653)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 1679437) (lf 13134568226422339960868)) (node (node (lf 927837191354318982) (lf 3522841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1396146674501730326) (lf 125355600674856) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 8855446076609772716176) (lf 136905372803241)) (node (node (lf 10671595675) (lf 3473751) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956079) (lf 136353669906516) (lf 69823350956079) (lf 69823350956079)) (lf 123709622395033) (lf 69826572574799)) (node (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 56630687899719) (lf 69825498701911) (lf 1024085))) (node (node (node (lf 73735) (lf 141304358904001) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 13422362641) (lf 7449468967) (lf 7449468967)) (lf 15906513101) (lf 1612345848116068390)) (node (node (lf 46732801155093) (lf 3162411) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 15704342580) (lf 66524816023605) (lf 66524816023605)) (lf 12617996333166656798742) (lf 131407546245291)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268288241696) (lf 131956025983066) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1558297154224209946) (lf 140203773485287)) (node (node (lf 127005338443943) (lf 14630821978) (lf 127005338443943) (lf 127005338443943)) (lf 8486430125394151096454) (lf 123710025162911) (lf 140754200232120))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446959) (lf 16107044881) (lf 62126769446959) (lf 62126769446959)) (lf 14027448523) (lf 66528037642343)) (node (node (lf 117657945956486) (lf 3375425) (lf 117657945956486) (lf 117657945956486)) (node (lf 1564861) (lf 16912449590) (lf 1564861) (lf 1564861)) (lf 48934106603545) (lf 68727060930605)) (node (node (lf 10671579287) (lf 3482023) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 139653278580836) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 68725987057749) (lf 62129856946257)) (node (node (lf 92919941079177) (lf 17046741118) (lf 92919941079177) (lf 92919941079177)) (lf 128107668906183) (lf 1843297) (lf 1153060608667254972))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 132503030833321) (lf 123155503644696) (lf 132503030833321) (lf 132503030833321)) (lf 62128917192781) (lf 136904835916005)) (node (node (lf 101715631349911) (lf 3539273) (lf 101715631349911) (lf 101715631349911)) (node (lf 68723839311901) (lf 119860189937736) (lf 68723839311901) (lf 68723839311901)) (lf 123709622509781) (lf 139104396091565)) (node (node (lf 87046200935750735069642768) (lf 3359103) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 117111747289283) (lf 123709890928797) (lf 141303419363561)) (node (node (lf 1400875) (lf 14227767303) (lf 1400875) (lf 1400875)) (lf 58829979639883) (lf 123710025212065) (lf 140754602934462)))) (node (node (node (node (lf 1597575) (lf 70926621089889) (lf 1597575) (lf 1597575)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 401425) (lf 3391773) (lf 401425) (lf 401425)) (node (lf 35737953558581) (lf 136350717116456) (lf 35737953558581) (lf 35737953558581)) (lf 121510599237781) (lf 8855486620552901755048)) (node (node (lf 119857371906203) (lf 3440987) (lf 119857371906203) (lf 119857371906203)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (lf 8265118743802991411352) (lf 61030076833839)) (node (node (lf 94569275629700) (lf 1089588) (lf 94569275629700) (lf 94569275629700)) (lf 98531217821735768159698950) (lf 52232909938767) (lf 696373))) (node (node (node (lf 1122439) (lf 141304224751809) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 14362001425) (lf 12819243183) (lf 12819243183)) (lf 8707854109071898132676) (lf 128108608413863)) (node (node (lf 116558702747780) (lf 3309873) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953443865) (lf 17046683700) (lf 35737953443865) (lf 35737953443865)) (lf 1540282755446259734) (lf 130857723322538)) (node (node (lf 14832345237) (lf 3506535) (lf 14832345237) (lf 14832345237)) (node (lf 106115691389105) (lf 125359358771296) (lf 106115691389105) (lf 106115691389105)) (lf 122610245001371) (lf 140203773485231)) (node (node (lf 1384489) (lf 15301910628) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 140202699612375) (lf 2072701))) (node (node (node (lf 237573) (lf 3326211) (lf 237573) (lf 237573)) (node (lf 62126769446953) (lf 16912449553) (lf 62126769446953) (lf 62126769446953)) (lf 13893198023) (lf 66527500754985)) (node (node (lf 18143619768329) (lf 3522881) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548443) (lf 117660629778496) (lf 1548443) (lf 1548443)) (lf 66526426882121) (lf 139104396091627)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 138553901154406) (lf 13356277955) (lf 13356277955)) (lf 105181121517887267174711324) (lf 62129722499121)) (node (node (lf 128104447402121) (lf 10200743943) (lf 128104447402121) (lf 128104447402121)) (lf 128107132035269) (lf 53332555800657) (lf 1720445434923434078))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 8855234388183685070992) (lf 131951596797976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 101553901350691461298487312) (lf 132506789404873)) (node (node (lf 119307817394325) (lf 3440975) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953559213) (lf 128656283091016) (lf 12953559213) (lf 12953559213)) (lf 123709622509769) (lf 9298240007368016167084)) (node (node (lf 123708011454621) (lf 3473791) (lf 123708011454621) (lf 123708011454621)) (lf 125907840344261) (lf 139103053717661) (lf 141303419314353)) (node (node (lf 15772000427) (lf 14630469639) (lf 15772000427) (lf 15772000427)) (lf 113813212455107) (lf 141302345490641) (lf 70927023841401)))) (node (node (node (node (lf 172037) (lf 141304359002361) (lf 172037) (lf 172037)) (node (lf 15906349229) (lf 11274616849) (lf 15906349229) (lf 15906349229)) (lf 7315628109) (lf 127558718357668)) (node (node (lf 1450129) (lf 3178789) (lf 1450129) (lf 1450129)) (node (lf 35737953558569) (lf 12885426228) (lf 35737953558569) (lf 35737953558569)) (lf 990910679573102740) (lf 61030211084363)) (node (node (lf 4093911069) (lf 3375457) (lf 4093911069) (lf 4093911069)) (node (lf 140200686117023) (lf 131955757547606) (lf 140200686117023) (lf 140200686117023)) (lf 52233044189259) (lf 140203907735787)) (node (node (lf 30239321546787) (lf 12885991488) (lf 30239321546787) (lf 30239321546787)) (lf 118211393167559) (lf 69825364451359) (lf 8121032793))) (node (node (node (lf 1122313) (lf 141303956250849) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 15033171985) (lf 16040452267) (lf 16040452267)) (lf 6376005711) (lf 127558852591782)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288604825) (lf 14362001462) (lf 106115288604825) (lf 106115288604825)) (lf 122060287959190) (lf 1941613)) (node (node (lf 2214846491) (lf 3457387) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 136354475212896) (lf 141300197744801) (lf 141300197744801)) (lf 120960977551514) (lf 9372026984762366017710)) (node (node (lf 89462576903014139050622984) (lf 15704563818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 99135754527527676485877828) (lf 140202699579599) (lf 141304224653533))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (node (lf 91882494649641645356941328) (lf 92369177608216) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 16040714439) (lf 62129454227497)) (node (node (lf 48932092846103) (lf 3342661) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819194011) (lf 126456722931776) (lf 12819194011) (lf 12819194011)) (lf 66526963769429) (lf 130307900350669)) (node (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 138554169589866) (lf 1613893) (lf 1613893)) (lf 123709890977949) (lf 111225344864161882050265136)) (node (node (lf 128104447385737) (lf 425991) (lf 128104447385737) (lf 128104447385737)) (lf 8560262142083443769540) (lf 53332287299617) (lf 14093889002892771967038))) (node (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 4094074917) (lf 11274715176) (lf 4094074917) (lf 4094074917)) (lf 123709085556937) (lf 128108608430249)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 139651399532616) (lf 16980091037) (lf 16980091037)) (lf 136903762043033) (lf 1957999)) (node (node (lf 8265006124671624773776) (lf 1105925) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8412634141899923931268) (lf 9298167940976811278492) (lf 9445818464107209818288)) (node (node (lf 3288703019) (lf 15301640199) (lf 3288703019) (lf 3288703019)) (lf 120410416439491) (lf 9445746397716005191888) (lf 70927023808625)))) (node (node (node (node (lf 1220741) (lf 141304358969585) (lf 1220741) (lf 1220741)) (node (lf 4228259887) (lf 442385) (lf 4228259887) (lf 4228259887)) (lf 14832738507) (lf 61029942616103)) (node (node (lf 29138736029715) (lf 3424553) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279136297) (lf 14630469684) (lf 66524279136297) (lf 66524279136297)) (lf 990910679573102740) (lf 13355938164705535279146)) (node (node (lf 10805813403) (lf 3490145) (lf 10805813403) (lf 10805813403)) (node (lf 1581121) (lf 123159932829786) (lf 1581121) (lf 1581121)) (lf 12765570287955624935450) (lf 132507192058063)) (node (node (lf 56628540153895) (lf 14228168788) (lf 56628540153895) (lf 56628540153895)) (lf 127007486173379) (lf 140202833862875) (lf 141303956054201))) (node (node (node (lf 79791760605864921497911300) (lf 9482770506746634698944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 15435874321) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989319) (lf 62129454243941)) (node (node (lf 47832447049751) (lf 3522871) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532782744) (lf 15435874358) (lf 105565532782744) (lf 105565532782744)) (lf 1777753) (lf 62129722712109)) (node (node (lf 4228112407) (lf 3375473) (lf 4228112407) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 128658162139236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 53332555817037) (lf 9372022478413690945710)) (node (node (lf 89464347826477860678582280) (lf 16644087928) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527527676485861384) (lf 9371954918371161194654) (lf 140754468831452))) (node (node (node (lf 1417349) (lf 3178761) (lf 1417349) (lf 1417349)) (node (lf 106114751783081) (lf 109961363914776) (lf 106114751783081) (lf 106114751783081)) (lf 53331750412361) (lf 66528037642281)) (node (node (lf 84628054252200188107194376) (lf 3408201) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738221977645) (lf 138551351017536) (lf 35738221977645) (lf 35738221977645)) (lf 66526963769417) (lf 139104396091621)) (node (node (lf 53328528777241) (lf 3187075) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 139654083887216) (lf 55531042054213) (lf 55531042054213)) (lf 139103053766861) (lf 132507192107241)) (node (node (lf 8560081976655523119240) (lf 12885426183) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560262142083443769480) (lf 106390194929471084095471648) (lf 141304358756543))) (node (node (node (lf 1695879) (lf 3408153) (lf 1695879) (lf 1695879)) (node (lf 31339772698647) (lf 116559507521576) (lf 31339772698647) (lf 31339772698647)) (lf 8265082710607389065360) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (lf 136903762026697) (lf 62129856929839)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 47833655337027) (lf 53332690034767) (lf 991333)) (node (node (lf 4094009381) (lf 15704342535) (lf 4094009381) (lf 4094009381)) (lf 981897982156300482) (lf 9445746397715736690848) (lf 70927023743041))))) (node (node (node (node (node (lf 548869) (lf 70926889525345) (lf 548869) (lf 548869)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 5436448843) (lf 130307766132933)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 11437260579666835849238) (lf 126455112319016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1744981) (lf 132506789159081)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956063) (lf 138552693194836) (lf 69823350956063) (lf 69823350956063)) (lf 136904298930329) (lf 69826572574767)) (node (node (lf 55528894308389) (lf 11274616837) (lf 55528894308389) (lf 55528894308389)) (lf 56630687883331) (lf 53332690001951) (lf 1024053))) (node (node (node (lf 188423) (lf 141304358772929) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 13422960712) (lf 7449600047) (lf 7449600047)) (lf 14832738501) (lf 13208364209916567142438)) (node (node (lf 117108525703317) (lf 3326251) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638497305) (lf 16107044916) (lf 31339638497305) (lf 31339638497305)) (lf 1540282755513507862) (lf 130307900137643)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (node (lf 96718788228421268019740704) (lf 136354072559706) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 122610379350219) (lf 131407411994831)) (node (node (lf 95668787273862) (lf 15033171973) (lf 95668787273862) (lf 95668787273862)) (lf 8486466154191170060422) (lf 140202833862863) (lf 136904768684216))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 35737416605737) (lf 16107315312) (lf 35737416605737) (lf 35737416605737)) (lf 14027448519) (lf 62129454243913)) (node (node (lf 117658348609670) (lf 3408193) (lf 117658348609670) (lf 117658348609670)) (node (lf 12819341483) (lf 17046683702) (lf 12819341483) (lf 12819341483)) (lf 53332287348809) (lf 110016824868412175078228012)) (node (node (lf 12819095707) (lf 3506545) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 128658296356966) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 53332555767837) (lf 62129856946225)) (node (node (lf 128104447402149) (lf 1187847) (lf 128104447402149) (lf 128104447402149)) (lf 119310502125705) (lf 70925010329693) (lf 2089087))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132504104607917) (lf 125354526933016) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192777) (lf 128108608659657)) (node (node (lf 119309428007063) (lf 3195211) (lf 119309428007063) (lf 119309428007063)) (node (lf 11658630518499183001628) (lf 123158724870216) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 119311441764553) (lf 139104127590605)) (node (node (lf 106113677910173) (lf 3383707) (lf 106113677910173) (lf 106113677910173)) (lf 125907840311491) (lf 139103322218701) (lf 141303419347177)) (node (node (lf 1342097980676988962) (lf 14228185172) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 58829979607107) (lf 123710025179345) (lf 1153061708313116862)))) (node (node (node (node (lf 13020217476) (lf 70926621089857) (lf 13020217476) (lf 13020217476)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 6241787981) (lf 129757943210180)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 31339772813353) (lf 138549740404776) (lf 31339772813353) (lf 31339772813353)) (lf 119311307415701) (lf 9150666052579047833768)) (node (node (lf 1286173) (lf 3490139) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 125358687682646) (lf 12953575583) (lf 12953575583)) (lf 9150593986187843240088) (lf 69826438291535)) (node (node (lf 125355601207428) (lf 442373) (lf 125355601207428) (lf 125355601207428)) (lf 113812943986883) (lf 69825364451415) (lf 13724936103171109584948))) (node (node (node (lf 1237127) (lf 141304224686305) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 14362484822) (lf 16040468655) (lf 16040468655)) (lf 1695823) (lf 130857454854342)) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 12885426230) (lf 66524816023593) (lf 66524816023593)) (lf 122610110881991) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 3539303) (lf 14832607389) (lf 14832607389)) (node (lf 106115691389089) (lf 126458870415456) (lf 106115691389089) (lf 106115691389089)) (lf 122060556427466) (lf 140203773452495)) (node (node (lf 26940786663433) (lf 15435874309) (lf 26940786663433) (lf 26940786663433)) (lf 40136939708425) (lf 122610245099679) (lf 8389369917))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 91880723694654925561987088) (lf 16912621692) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14966972619) (lf 57731273269289)) (node (node (lf 31338296188951) (lf 3547567) (lf 31338296188951) (lf 31338296188951)) (node (lf 12684976283) (lf 119859653066816) (lf 12684976283) (lf 12684976283)) (lf 48934106505241) (lf 132507057873101)) (node (node (lf 14966841503) (lf 3375481) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 139653412798566) (lf 13624713411) (lf 13624713411)) (lf 123709890978005) (lf 62129454063665)) (node (node (lf 101716705222821) (lf 10201653272) (lf 101716705222821) (lf 101716705222821)) (lf 128107668906181) (lf 53332555800609) (lf 1720445434923434046))) (node (node (node (lf 385055) (lf 3211535) (lf 385055) (lf 385055)) (node (lf 8855301943827497320592) (lf 136349643374616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912858317001) (lf 132506789404841)) (node (node (lf 101715094446217) (lf 3457359) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 131954818023496) (lf 12953559197) (lf 12953559197)) (lf 136904298930391) (lf 8855504637150434525356)) (node (node (lf 123708011454617) (lf 3506559) (lf 123708011454617) (lf 123708011454617)) (lf 125908377215173) (lf 9298167940976811344076) (lf 9445818464107210014928)) (node (node (lf 15772016811) (lf 14630838362) (lf 15772016811) (lf 15772016811)) (lf 120410282221763) (lf 123710025113761) (lf 70927023841393)))) (node (node (node (node (lf 303109) (lf 141304359002353) (lf 303109) (lf 303109)) (node (lf 8707709976289488486564) (lf 11275477032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 100344827939109294114947140) (lf 129757741613220)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 35737953558553) (lf 13422362676) (lf 35737953558553) (lf 35737953558553)) (lf 120960776315028) (lf 61030076604459)) (node (node (lf 6241394717) (lf 3408225) (lf 6241394717) (lf 6241394717)) (node (lf 17114325167) (lf 136353804124246) (lf 17114325167) (lf 17114325167)) (lf 51133398212635) (lf 132507192090831)) (node (node (lf 56627600613411) (lf 13422362629) (lf 56627600613411) (lf 56627600613411)) (lf 127007486189767) (lf 69825364418639) (lf 13872528070709319761976))) (node (node (node (lf 40134926082057) (lf 141303956250817) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 15033573472) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (node (lf 136902151184553) (lf 14630469686) (lf 136902151184553) (lf 136902151184553)) (lf 118761685827734) (lf 62129722712165)) (node (node (lf 4228128799) (lf 3342701) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 138553498501216) (lf 106115557171361) (lf 106115557171361)) (lf 122060489179290) (lf 8855513644349823500462)) (node (node (lf 89464347826477860678582308) (lf 16107044869) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135164195684672269221896) (lf 140202699579551) (lf 141304224653501))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 97318524526761) (lf 10200973336) (lf 97318524526761) (lf 97318524526761)) (lf 16040845519) (lf 66527500738601)) (node (node (lf 84628054252200188107210772) (lf 3227975) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1400987) (lf 128655746220096) (lf 1400987) (lf 1400987)) (lf 53332287332377) (lf 130307900350637)) (node (node (lf 53328528793625) (lf 3473785) (lf 53328528793625) (lf 53328528793625)) (node (lf 42336097181763) (lf 139653681234026) (lf 42336097181763) (lf 42336097181763)) (lf 121510733455565) (lf 111225898279995991998988336)) (node (node (lf 101716705222793) (lf 1105972) (lf 101716705222793) (lf 101716705222793)) (lf 7969930299079227113608) (lf 106390194929471084095537232) (lf 1720444884026638398))) (node (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 11274731560) (lf 3557072917) (lf 3557072917)) (lf 132505178579145) (lf 136905372803301)) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139101174472877) (lf 117661971955796) (lf 139101174472877) (lf 139101174472877)) (lf 123709622493385) (lf 62129856929895)) (node (node (lf 8265006124671624741008) (lf 1089543) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8412670172895966150788) (lf 9298167940976408625308) (lf 9445818464106941382832)) (node (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 129206509461699) (lf 8302034753247350751392) (lf 70927023808609)))) (node (node (node (node (lf 1351813) (lf 141304358969569) (lf 1351813) (lf 1351813)) (node (lf 7449485359) (lf 1187894) (lf 7449485359) (lf 7449485359)) (lf 15906480331) (lf 61029808136231)) (node (node (lf 29139004465171) (lf 3457321) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136281) (lf 15033172020) (lf 66524279136281) (lf 66524279136281)) (lf 1761367) (lf 13355938164705535279146)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (node (lf 35738356162593) (lf 125358956118106) (lf 35738356162593) (lf 35738356162593)) (lf 1558297154291458074) (lf 132507192058031)) (node (node (lf 56628003266595) (lf 14362001413) (lf 56628003266595) (lf 56628003266595)) (lf 127008023044291) (lf 123710025195679) (lf 136904835801273))) (node (node (node (lf 110512261243017) (lf 9482770504547611443392) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 15436226662) (lf 1450033) (lf 1450033)) (lf 7449731143) (lf 66527500755045)) (node (node (lf 84023517546408279781031942) (lf 3178813) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261800) (lf 15704342582) (lf 136352328261800) (lf 136352328261800)) (lf 53332287348821) (lf 68726792478821)) (node (node (lf 10805829787) (lf 3408241) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 131956697071716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68725987057755) (lf 1974385)) (node (node (lf 89464347826477860678565896) (lf 16912449541) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 114912455614661) (lf 9371954918371161129118) (lf 140754468831420))) (node (node (node (lf 1679493) (lf 3211529) (lf 1679493) (lf 1679493)) (node (lf 132503030849705) (lf 116558433779736) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192783) (lf 62129453998121)) (node (node (lf 88520954929301) (lf 3424585) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221977629) (lf 139650862661696) (lf 35738221977629) (lf 35738221977629)) (lf 53332287234073) (lf 132507057823949)) (node (node (lf 53330676293661) (lf 3219847) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115943859833552900) (lf 138555109113976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139103053766813) (lf 141303419363565)) (node (node (lf 8560118005452542083208) (lf 12886007872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262142083443753096) (lf 106390194929471083827036192) (lf 140203773386943))) (node (node (node (lf 1433759) (lf 3424537) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 117659019165736) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 136904835899561)) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 126458065109076) (lf 35738356211759) (lf 35738356211759)) (lf 119311307448473) (lf 69826572574823)) (node (node (lf 1306066984232058915) (lf 1089553) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 56629748359235) (lf 69825498701915) (lf 991317)) (node (node (lf 7315234853) (lf 15704580202) (lf 7315234853) (lf 7315234853)) (lf 1053955576194228418) (lf 9445746396616225063072) (lf 70927023611969))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70926889525313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 6241755211) (lf 130307766132901)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 1396149973036613654) (lf 128654135607336) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 12544200349672429617172) (lf 136904835670185)) (node (node (lf 14698127515) (lf 3539287) (lf 14698127515) (lf 14698127515)) (node (lf 69823216672815) (lf 139652204838996) (lf 69823216672815) (lf 69823216672815)) (lf 136903761928345) (lf 69826438324327)) (node (node (lf 88255274414894044026257412) (lf 11275378728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 56630687948871) (lf 69825498701903) (lf 827477))) (node (node (node (lf 319495) (lf 141304224751857) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 14227767313) (lf 11879702699) (lf 11879702699)) (lf 15906480325) (lf 1612349146650951718)) (node (node (lf 85772108734596) (lf 3178801) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524279119913) (lf 16643981364) (lf 66524279119913) (lf 66524279119913)) (lf 1540279456911376406) (lf 131407411765419)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (node (lf 96718788228420168508112928) (lf 138553095848026) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 122610379350171) (lf 131407411994799)) (node (node (lf 126455112851590) (lf 15033475168) (lf 126455112851590) (lf 126455112851590)) (lf 8486466157489772093574) (lf 140202833862815) (lf 1153058409375531192))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 62125695672361) (lf 16643981329) (lf 62125695672361) (lf 62125695672361)) (lf 14966989007) (lf 62129454243881)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 12819341467) (lf 109964048269376) (lf 12819341467) (lf 12819341467)) (lf 66526963769431) (lf 110016824881924623227781164)) (node (node (lf 14966579355) (lf 3539313) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 131956831289446) (lf 4765294659) (lf 4765294659)) (lf 68725987057741) (lf 62129856913457)) (node (node (lf 101716705222823) (lf 1105937) (lf 101716705222823) (lf 101716705222823)) (lf 128106595147913) (lf 53332690018385) (lf 70927023726655))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 132504104607913) (lf 126454038577176) (lf 132504104607913) (lf 132504104607913)) (lf 101553310987325458780586000) (lf 128108608659625)) (node (node (lf 88520954912905) (lf 3342667) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900736126696652828) (lf 125357748158536) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 136903762043093) (lf 139104127590573)) (node (node (lf 106113677910169) (lf 3408255) (lf 106113677910169) (lf 106113677910169)) (lf 125908377182403) (lf 139103322218653) (lf 132507057856689)) (node (node (lf 11745468587) (lf 14362001415) (lf 11745468587) (lf 11745468587)) (lf 12175256455500821782594) (lf 141302345490649) (lf 140203706269886)))) (node (node (node (node (lf 1089541) (lf 70926620958785) (lf 1089541) (lf 1089541)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 7315529805) (lf 129757943210148)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 31339772813337) (lf 139649252048936) (lf 31339772813337) (lf 31339772813337)) (lf 121510330671253) (lf 9150666052578913616040)) (node (node (lf 2214830107) (lf 3342685) (lf 2214830107) (lf 2214830107)) (node (lf 17114341567) (lf 126458199326806) (lf 17114341567) (lf 17114341567)) (lf 9150593986187843141784) (lf 110621361574202983892762670)) (node (node (lf 125355869642884) (lf 1089590) (lf 125355869642884) (lf 125355869642884)) (lf 118210990497987) (lf 52232909938719) (lf 2039929))) (node (node (node (lf 1368199) (lf 141304224686273) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 14630469649) (lf 11745452199) (lf 11745452199)) (lf 5436465227) (lf 130857454854310)) (node (node (lf 30238247673875) (lf 3424565) (lf 30238247673875) (lf 30238247673875)) (node (lf 66524816023577) (lf 13422362678) (lf 66524816023577) (lf 66524816023577)) (lf 122609976533143) (lf 129758144315562)) (node (node (lf 8117414157133615939732) (lf 3359083) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 128657893703776) (lf 106115691323553) (lf 106115691323553)) (lf 999920078253801626) (lf 140203773452463)) (node (node (lf 57727112241161) (lf 15436128358) (lf 57727112241161) (lf 57727112241161)) (lf 57729259986953) (lf 140202699612367) (lf 68726792364093))) (node (node (node (lf 630789) (lf 3416479) (lf 630789) (lf 630789)) (node (lf 91882494582086001678942224) (lf 17046683665) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040714443) (lf 66528037642341)) (node (node (lf 48930482233367) (lf 3178821) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564843) (lf 123158187999296) (lf 1564843) (lf 1564843)) (lf 66526426882073) (lf 132507057873069)) (node (node (lf 8191210140627843104918) (lf 3408249) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 131957099724906) (lf 13624729795) (lf 13624729795)) (lf 123709890977997) (lf 111225898279995991999184976)) (node (node (lf 101716168319113) (lf 11274616839) (lf 101716168319113) (lf 101716168319113)) (lf 119310502109321) (lf 70925010313297) (lf 1720445434923302974))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8855301943827497287824) (lf 138548666662936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 123709085573321) (lf 136904835915977)) (node (node (lf 119307280490633) (lf 3490127) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980123837) (lf 136352864600136) (lf 16980123837) (lf 16980123837)) (lf 136903762043081) (lf 9298240007368015970476)) (node (node (lf 7084274890716363292816) (lf 3539327) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377247941) (lf 8265136760400524181660) (lf 9445818464107210014896)) (node (node (lf 128654538801323) (lf 15033171975) (lf 128654538801323) (lf 128654538801323)) (lf 129206375243971) (lf 141302345441489) (lf 70927023841377)))) (node (node (node (node (lf 565253) (lf 141304359002337) (lf 565253) (lf 565253)) (node (lf 3288719403) (lf 426001) (lf 3288719403) (lf 3288719403)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023607) (lf 14227767348) (lf 66524816023607) (lf 66524816023607)) (lf 118761551593620) (lf 1630363545496281162)) (node (node (lf 6241361941) (lf 3440993) (lf 6241361941) (lf 6241361941)) (node (lf 17114325151) (lf 138552827412566) (lf 17114325151) (lf 17114325151)) (lf 52232909840411) (lf 132507192090799)) (node (node (lf 30239724216359) (lf 13422862408) (lf 30239724216359) (lf 30239724216359)) (lf 127008023060679) (lf 123710025195735) (lf 141303956185305))) (node (node (node (lf 79790579942186610048679940) (lf 141303956119745) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 15301640209) (lf 16040452263) (lf 16040452263)) (lf 6375989323) (lf 130857387475110)) (node (node (lf 47832447000599) (lf 3473719) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184537) (lf 15033172022) (lf 136902151184537) (lf 136902151184537)) (lf 999917878962077846) (lf 68727060930667)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (node (lf 141300197728441) (lf 139653010145376) (lf 141300197728441) (lf 141300197728441)) (lf 1810525) (lf 9372026984762365821102)) (node (node (lf 89464347790445215167578120) (lf 16107217008) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 99135754527523827993837576) (lf 9371954918371161194702) (lf 141304224522429))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 106114751783085) (lf 10200989720) (lf 106114751783085) (lf 106114751783085)) (lf 8781650092566125297862) (lf 57731139051561)) (node (node (lf 84628054252196339615170568) (lf 3342663) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 104466222497946) (lf 131954281152576) (lf 104466222497946) (lf 104466222497946)) (lf 48933972287513) (lf 139104127639757)) (node (node (lf 53330676293663) (lf 3506553) (lf 53330676293663) (lf 53330676293663)) (node (lf 55530236715075) (lf 136355548954736) (lf 55530236715075) (lf 55530236715075)) (lf 139103053766869) (lf 111225898279995991730552880)) (node (node (lf 128104984289417) (lf 442375) (lf 128104984289417) (lf 128104984289417)) (lf 8560226109437932765320) (lf 106389051217826615441096736) (lf 141304358887647))) (node (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 11363464596172608667668) (lf 105564391079976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353741) (lf 132506789388489)) (node (node (lf 7969822186296669536392) (lf 3342673) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139101174472861) (lf 119860995244116) (lf 139101174472861) (lf 139101174472861)) (lf 136904298930389) (lf 69826572574827)) (node (node (lf 8265006124671490523280) (lf 1106053) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8412670172896167501956) (lf 1826911) (lf 9445818463007429755056)) (node (node (lf 4094042157) (lf 15435874311) (lf 4094042157) (lf 4094042157)) (lf 129207314800843) (lf 9445746397716005191840) (lf 70927023808577)))) (node (node (node (node (lf 1613957) (lf 141304358969537) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 12885426193) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 1612349146718330950)) (node (node (lf 29139004497941) (lf 3506473) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542185) (lf 15301640244) (lf 35737953542185) (lf 35737953542185)) (lf 48934106488855) (lf 1630363545428901930)) (node (node (lf 12684861595) (lf 3539297) (lf 12684861595) (lf 12684861595)) (node (lf 35738221944865) (lf 126458467762266) (lf 35738221944865) (lf 35738221944865)) (lf 12765570287955624935450) (lf 140203907735759)) (node (node (lf 56628540137507) (lf 14362386518) (lf 56628540137507) (lf 56628540137507)) (lf 127008023109831) (lf 123710025162959) (lf 140754200363224))) (node (node (node (lf 6198790635083801870468) (lf 9482761497348356702400) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62125695688749) (lf 15704342545) (lf 62125695688749) (lf 62125695688749)) (lf 7449862223) (lf 57731273498697)) (node (node (lf 118208171548823) (lf 3277117) (lf 118208171548823) (lf 118208171548823)) (node (lf 136352328261784) (lf 16107044918) (lf 136352328261784) (lf 136352328261784)) (lf 48934106603593) (lf 68727060930661)) (node (node (lf 12819112095) (lf 3441009) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 136354743648356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 53332555816989) (lf 62129856946281)) (node (node (lf 97318121824421) (lf 16912523388) (lf 97318121824421) (lf 97318121824421)) (lf 119310502125765) (lf 9371954918370892693662) (lf 140754468700348))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 132504104607919) (lf 117657945423896) (lf 132504104607919) (lf 132504104607919)) (lf 53331750395977) (lf 66527500509225)) (node (node (lf 84122774184073) (lf 3457353) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311925) (lf 116561655005256) (lf 68723839311925) (lf 68723839311925)) (lf 66526963769369) (lf 132507057823917)) (node (node (lf 53330676293657) (lf 3416479) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853827) (lf 139654620758136) (lf 117111478853827) (lf 117111478853827)) (lf 123709890928845) (lf 132507192107217)) (node (node (lf 8560118009301034123400) (lf 13422362631) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1663051) (lf 106390194929469984315408416) (lf 140754603065566))) (node (node (node (lf 1695903) (lf 3473689) (lf 1695903) (lf 1695903)) (node (lf 1396149973103861798) (lf 119858042454056) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8855446076609906966672) (lf 128108474212521)) (node (node (lf 1270031589472165906) (lf 3408215) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 35738356211743) (lf 128657088397396) (lf 35738356211743) (lf 35738356211743)) (lf 136903762026649) (lf 62129856897103)) (node (node (lf 1351717) (lf 1187973) (lf 1351717) (lf 1351717)) (lf 47834058006599) (lf 53332690034719) (lf 991285)) (node (node (lf 7315365933) (lf 16107044871) (lf 7315365933) (lf 7315365933)) (lf 1053962173398221003) (lf 1876069) (lf 70926889590897))))) (node (node (node (node (node (lf 1597573) (lf 70926889394241) (lf 1597573) (lf 1597573)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 7315497035) (lf 128108474179749)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (lf 121510599237829) (lf 9150666052579048063144)) (node (node (lf 14698143899) (lf 3391835) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672799) (lf 119861129461846) (lf 69823216672799) (lf 69823216672799)) (lf 9150593986187843240136) (lf 61030076833871)) (node (node (lf 125905692598437) (lf 425989) (lf 125905692598437) (lf 125905692598437)) (lf 98531217785703672605851654) (lf 69825498701855) (lf 827445))) (node (node (node (lf 581639) (lf 141304224751841) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 14228267092) (lf 11879702695) (lf 11879702695)) (lf 15906611405) (lf 131407277777095)) (node (node (lf 116558434312324) (lf 3211569) (lf 116558434312324) (lf 116558434312324)) (node (lf 66524279119897) (lf 16912449588) (lf 66524279119897) (lf 66524279119897)) (lf 12617996333166656798742) (lf 130857723322570)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (node (lf 106115691421881) (lf 139652607492186) (lf 106115691421881) (lf 106115691421881)) (lf 121510733373595) (lf 140203773485263)) (node (node (lf 126455515504774) (lf 15301640197) (lf 126455515504774) (lf 126455515504774)) (lf 8486466157489704943750) (lf 122610245099727) (lf 1153058409375531192))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 62126769446957) (lf 16644186232) (lf 62126769446957) (lf 62126769446957)) (lf 16040730831) (lf 66527500755017)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548459) (lf 116561118134336) (lf 1548459) (lf 1548459)) (lf 53332287348761) (lf 132507057873125)) (node (node (lf 12819095703) (lf 3277173) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (lf 68725987057693) (lf 62129722695729)) (node (node (lf 101716168335497) (lf 1187975) (lf 101716168335497) (lf 101716168335497)) (lf 119311039013061) (lf 70925010329633) (lf 69826438225983))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 7084346957107568115856) (lf 128653061865496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 101553901283135817486237712) (lf 136905372803303)) (node (node (lf 101715631349909) (lf 3490125) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900734476825231388) (lf 126457259802696) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 119311441764505) (lf 9298240007368016167116)) (node (node (lf 123708011454623) (lf 3441023) (lf 123708011454623) (lf 123708011454623)) (lf 117111747322053) (lf 139103053717709) (lf 141303419314385)) (node (node (lf 129204361732267) (lf 14362402902) (lf 129204361732267) (lf 129204361732267)) (lf 12175328513094859710530) (lf 123710025179297) (lf 2105473)))) (node (node (node (node (lf 73733) (lf 70926084087873) (lf 73733) (lf 73733)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 1319057) (lf 3391779) (lf 1319057) (lf 1319057)) (node (lf 66524279136309) (lf 442420) (lf 66524279136309) (lf 66524279136309)) (lf 120960776315076) (lf 1925227)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (node (lf 140200686117039) (lf 128657222615126) (lf 140200686117039) (lf 140200686117039)) (lf 1794139) (lf 132507192090855)) (node (node (lf 1368103) (lf 12885426181) (lf 1368103) (lf 1368103)) (lf 127007083520195) (lf 69825364451407) (lf 8658034777))) (node (node (node (lf 1630343) (lf 141304224555201) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 14630920282) (lf 12819226795) (lf 12819226795)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 47830433718291) (lf 3359031) (lf 47830433718291) (lf 47830433718291)) (node (lf 66524279021593) (lf 14227767350) (lf 66524279021593) (lf 66524279021593)) (lf 122060287959238) (lf 130857655943338)) (node (node (lf 1302559) (lf 3391851) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 131956428636256) (lf 141300197744817) (lf 141300197744817)) (lf 122060556427418) (lf 9372026984762366017742)) (node (node (lf 31339370061833) (lf 15704342533) (lf 31339370061833) (lf 31339370061833)) (lf 57729796874249) (lf 140202699612319) (lf 14020102025498287898684))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 91882494649641645491191824) (lf 17046839422) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14966972615) (lf 62129454227529)) (node (node (lf 48929945346057) (lf 3260741) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 125357211287616) (lf 1564827) (lf 1564827)) (lf 53332287332425) (lf 139104127639781)) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (node (lf 111063963566275) (lf 136355146301546) (lf 111063963566275) (lf 111063963566275)) (lf 139103322218715) (lf 111225898279995991999184944)) (node (node (lf 128105521160357) (lf 11275395112) (lf 128105521160357) (lf 128105521160357)) (lf 128107668971721) (lf 53332555735073) (lf 14093889002892771967038))) (node (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 33538661720085) (lf 139648178307096) (lf 33538661720085) (lf 33538661720085)) (lf 132506252353743) (lf 136904835915945)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 138551887888456) (lf 16980091053) (lf 16980091053)) (lf 119311441666201) (lf 9298240007367613317292)) (node (node (lf 8264866511433774596240) (lf 57349) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7822338331541218279556) (lf 9298167940976811344028) (lf 8892402629997261095088)) (node (node (lf 1417261) (lf 15033491552) (lf 1417261) (lf 1417261)) (lf 129207314784459) (lf 123709622460577) (lf 70927023841345)))) (node (node (node (node (lf 1122437) (lf 141304359002305) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 1187892) (lf 3288719399) (lf 3288719399)) (lf 13758980293) (lf 1892455)) (node (node (lf 1220629) (lf 3408169) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 14362001460) (lf 31339772715033) (lf 31339772715033)) (lf 120960574849172) (lf 1630363545496281130)) (node (node (lf 85837127663781805736280084) (lf 3473761) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1144019871287591070) (lf 139652339056726) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1558297154291458122) (lf 140203907735783)) (node (node (lf 56628003282983) (lf 14227767301) (lf 56628003282983) (lf 56628003282983)) (lf 118211393151171) (lf 123710025195727) (lf 141303956185273))) (node (node (node (lf 79791760533807327459983364) (lf 141303419248833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 15302008932) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 1908841)) (node (node (lf 47832446984211) (lf 3506487) (lf 47832446984211) (lf 47832446984211)) (node (lf 136901614182553) (lf 15301640246) (lf 136901614182553) (lf 136901614182553)) (lf 122060220711062) (lf 62129722712141)) (node (node (lf 4228112411) (lf 3342703) (lf 4228112411) (lf 4228112411)) (node (lf 141300197728433) (lf 126459138850916) (lf 141300197728433) (lf 141300197728433)) (lf 53332555817045) (lf 9372026984762097385646)) (node (node (lf 89464347826474012186542088) (lf 16643981317) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135754527527676485877768) (lf 8265145767599913156766) (lf 139104127525053))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (node (lf 132503030849709) (lf 105563317338136) (lf 132503030849709) (lf 132503030849709)) (lf 1712209) (lf 66528037642313)) (node (node (lf 84628054252200188107210760) (lf 3375433) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 136352327729216) (lf 1548349) (lf 1548349)) (lf 66526426865689) (lf 139104127639725)) (node (node (lf 35736342732825) (lf 3539321) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 138554572243056) (lf 55530505183301) (lf 55530505183301)) (lf 121510733455517) (lf 111225898279994892218925104)) (node (node (lf 6789194545579406164104) (lf 1105974) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8560262138234951729288) (lf 106390194929471084095537184) (lf 141304358887615))) (node (node (node (lf 1433735) (lf 3375385) (lf 1433735) (lf 1433735)) (node (lf 34638441930775) (lf 109962437656616) (lf 34638441930775) (lf 34638441930775)) (lf 132506252353737) (lf 132506789388457)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1135012671898615964) (lf 123159530176596) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 123709622493337) (lf 62129856929871)) (node (node (lf 2885984291) (lf 139269) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 53332690034775) (lf 1024121)) (node (node (lf 7315267629) (lf 15436144742) (lf 7315267629) (lf 7315267629)) (lf 129207314768067) (lf 9445746397716005126304) (lf 70927023743073)))) (node (node (node (node (lf 1105927) (lf 141304358904033) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 12886089792) (lf 4228243495) (lf 4228243495)) (lf 14832771277) (lf 1612349146718330918)) (node (node (lf 46731190542357) (lf 3522857) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 15435874356) (lf 35737953542169) (lf 35737953542169)) (lf 1540282755513507910) (lf 131407546245323)) (node (node (lf 14832345243) (lf 3375461) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268288241712) (lf 128657491050586) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1558296054712582170) (lf 140203907735727)) (node (node (lf 56628540203047) (lf 14630469637) (lf 56628540203047) (lf 56628540203047)) (lf 7896134315035445444742) (lf 140202833862871) (lf 140754200363192))) (node (node (node (lf 7379382255801213173892) (lf 3162371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695688745) (lf 15704662122) (lf 62125695688745) (lf 62125695688745)) (lf 100949364644900102929465414) (lf 57731273498665)) (node (node (lf 86871620378758) (lf 3350935) (lf 86871620378758) (lf 86871620378758)) (node (lf 136351858360472) (lf 16643981366) (lf 136351858360472) (lf 136351858360472)) (lf 66526426882133) (lf 62129722662989)) (node (node (lf 14966595743) (lf 3457393) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 138553766936676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68725718605909) (lf 70926084202605)) (node (node (lf 101716168335525) (lf 17046683653) (lf 101716168335525) (lf 101716168335525)) (lf 128106595147973) (lf 9371950412022486253726) (lf 139104060407996))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 106114751766697) (lf 119856968712216) (lf 106114751766697) (lf 106114751766697)) (lf 62127843418185) (lf 132506789404901)) (node (node (lf 101715094462613) (lf 3490121) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311917) (lf 117661166649416) (lf 68723839311917) (lf 68723839311917)) (lf 66526426767385) (lf 139104396091597)) (node (node (lf 87045020344130017658339344) (lf 3441021) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 139654889193596) (lf 125907571876035) (lf 125907571876035)) (lf 139103322218709) (lf 132507192107185)) (node (node (lf 8560118009301034107016) (lf 13422878792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979623499) (lf 141302345490653) (lf 140754603065534))) (node (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 1396149973103861782) (lf 123156577386536) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8855446076609906933904) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 69823350956087) (lf 131955623329876) (lf 69823350956087) (lf 69823350956087)) (lf 136904298930377) (lf 62129856897071)) (node (node (lf 29139809902627) (lf 10200743941) (lf 29139809902627) (lf 29139809902627)) (lf 56630151028807) (lf 53332690001999) (lf 1024101)) (node (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (lf 1053962173398212802) (lf 59930162274341) (lf 70926889590881))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26cc40783230bb6175c3a485130d2931ce3f38323042e31b44df8c71902231be5fa89b698db1f9c0248977000225bc3e687cb087a01b44358845110a03fc2bd89a3104e20ac4db89b30e8a1e4a001cc0d000531ae34089b298d30fdc2984c6790ae25843e64c65836e260a631c851118d3186428889a98bb169c1fa853290eb1654297400380062fd44db8875131e25e400689870f0e1e0c3c489a71376265c41482ed18b9317e4bc800d102e31763de87bb0ace15a462dc6e500c530fe3f388330f921c044d94c27903a2fbe33782b30f3d21d64cd80ab02ba268c05d8c4b137d02ee09a8049000225bc17f80fd017622144ad887497bb1c5c3ef46018ace1ee22e3c84d11562fea001c99b0006032c5fa89b70c0226ac2e3827d1315171e5f789830026003c45788b310ae213c44a8967036206dc11d8bdd0c6e263c61389bf0b8e1bc43a2898713661e1c3c188330eda269c36c89ba984f2fbc4c18013001e06c45ee898f036e18dc40e8c12984713ac610c8350f392fbe3378c23134605744c782b30f3e1e8c41484e51376247e3c089968e83209c610460197ea26dc4cd8003019a032c4c58013001e09f44578857112a18044c18bef036d180613e88b510a2249c4578857123e235c00a8013001e30fc30f8c5b131e0acc61386850cf61a044c989a713660ee43a0860098b730cc6124c5989ca1e8a62bc4e50f413156272879c989713ac6254bef8c6e191432589b3132613b43ce883110662fba629c6370c8a192c4d98993103213b43ce4c518fe615ec3e64c4f8aea12c2626c4e11897167c2584c4990ae22bc13e4c478b5612da622c6f10c59000e6068002985b0fdc2994c298a9614ba001cc2d1336000c4c180fb01562fd44db8637031e30fc61489aa98870acc13281dc988313ac5ec4c29818a25c44bc800d17aa00fc0a78c25131e0acc6144c3f8c6e30944c782b30f3e1e8c41984ed1366190c4c94c3d8b521f8261dc7170fb930e62d9871f010130de36c8774986b0bcc0314c2d9316266c0018983031e033407d80ab04f62fd44db8c2d186719ec617cc2f134d30c641487a0985f1e1c4c34c2d829e03144bc8971001a30944c782b3184e26ac5ea803f1853077412c8c289857257447b4c2992f225c43d1879f0c620cbc1ce84ab029a0202613c015001e1e8c3cf84eb09da207441989a3132626fc4d984630df60ee42e38beb11ad30960ae89a3184713ac3ce8827130e30863c189ba983f0d942474c1d89d21dec3bb89971376306e1b5855f091d30661bb84b6982f1fc437d87930f9630564a58beb92c625825f4c94f12a224f2026c37f0c39000e6068003026a266c4c5818f17d226dc31b80cd029e25e44b8804d12ee0054007896f04f606640ca89ab17aa264c32d89b30c6218b41bb839d0de21c5c38d89bf0102171c4b0885711ae0ecc5f5806d10d22104477846902ba263c4198c138f3a30462728c0f930e1e244cb4be98c922fa44d540038006303605a898a9817205c3dc40038006262a604c997180f264c602c39517c1300e1bb8be098030dac1ed4bff876a0c765fb889c8007266c0c780cd019604d4055827b033206544d5800317ea26dc5ea8993133626ac0248977000225bc18e8bd780da21ac422888501f90c76009801117ae235c46c8857109a2584455831d17f709d44c3431d863a263c5fd89870f121e1c4cb89a709ca2ff6330879c97f71f9c40e8833137e26cc38087ca97f30ed45fbc85311bd2fd63be898697e71b3c3dd4bf189f21e725f7c98f02ba268a5f6c8ff12a2259a2e3c7cb0fa61f9c2e3879d09d6268a5f5c45708b2268c27588310b4217e25f4c6370cba264c5f3c3950c61000e4cd89ab12ee0054009800f000625bc0dd889d10a6237c5f3899317ae0ed4036838910da234e4a488d297cf0e545ea8be1136e1dec4cb45898b120e1424f4be5893e2f8e1bb863097c3138c2594bdf8cc618c25ebc015001e2f5a5eec15d0492268c4d984eb17b7199c5ecc8310f392f5e1da842f07712f561ca866d0c612f4e4b1892097a304ac2b88419084e1ab25e7c81b0a061e825d8c41917612f3627284b09797184430684250dba018a5e4c6110c1a10941b74bbf88a22efa5e3c72d08a202025e2c6b30d2d2f0e38786ae9783258c4964bbf846e02025dec8190fb92eee3798b2a97731ee420d8bb7859214c25dac1b3176724844b188949763106c3dc4baf859214ba5d6c1e505a92eae18a831301012ea638e88130fb92e9e45a8ba59282249a5d1c19d033e210e4218004974305f43094b9f862a16cc3f24b9d858e1efa5cdc0b504fd2e660cc827c972f184c305867b03112e562ac806297270bc45bd4b9185de018a5c7c8110fc12e36394872701012e2e4358b89809e21864228860970f1bcc30f483f907e00125c2c3f70d592e0e4a58b8192c622ba5bfc8110fbd2df6490861c96f71b5c36a806296f316b42954b77872a12ba1c5c38b16eb0fc41a7484380da210c4ad886a96e721ac0364b7192c6252a5b7c34b0d4d2db654f864115452dae1508aaa96d312e425f848f06d62d9e5b38b0909b22b7a5b3c4c509922b8a5b2cb6315560a845474b63851e0a545484b6196c22cf45a3863916a92d865b08b370c822cea5b0c63b0c9a2d1225fcb61097e2bcc2628af6897f134425f8b0896c32c0458984bb1661) (q (ReplayFast.packedGroup 6 0x9e63f380fb009225dc008800f000225bc41a8829103a20cc4d189bb137e26cc18280fd110a2114435806d0b0a1c0422d8c3f12c225a442b885110ee244447580d90bb21d1428985350a76264c4cb899f17c20ddc29883dd087d03fe00181350156004400788c30f1e09e460e80d910ee21e443e8857109a21444b088f711ba03fc4df8c6f002a003c6388993182618dc30c83b513460ddc2cf84eb0969186600a800f0c6e321c1dc8463136503fe07f8c6e8b87165425840ff831e0054008800f18e2264c07f8b8d09d613944d189970fee12144d985cd0b86321c1dc83b30fa618641bb86f10c6626aa07fc015001e03fc3e689a30aea13ac61184b50c6e0ddc1da4c7189da326260ecc71136e137426f89a313261de460e89a698e312e45c6c7a10f3a0acc4c38983033226ac3308b8c989312e465084b9189a12cc4d18395192d1e3e0018c49118602ac25c80d1191626dc3c78c71137d1e3e25c8c8b136e1e3c63a4ca58dc2018a645c013001e1e843ce82b30c6e260c0db827d190b2e0444a48c3800604d40558011001e1f9c4618279190a036443b885712c232944d180ff137e205c40e8c8a81ff01244bb800112de1f343e585850af6088407f4ca5905e20d4645c9bb0eee26da642c513132e1d144c984b9191226dc26e89a3105e3212644cbe1072a26ac0cc898319120acc3d148c38006230c624487f923621fa624cc49051a261a624c011001e03646248876918702ac06888c3137e207463889b6918712e43f38c748a27135c26985128e8b136c26f8513934620d44db40bb9336000c0558971001a144c461874505f202ec4df8ca50fc2167c6454ca598e226dc4b8800d1947206c6454c8d97a624423a2c98b13361d146464ca1932e134c26a89a31326167c6394c8d852632344df8c7118c626dc4cb84d31896268a64fc79d0cfe19b464889b313561bec3e54c6398e226dc25c8013001e31343ce89a30c6e136c4c9867f0d0a26cc4c1880f036e092444d8c630645323618c8c9f191a26da64fc4b90526326c4cb84d5132631d43fc89b3193b19fc3ce4c75992231d264dc971179a1e742ba84b3089e32443e68c938fde1fe43fd89bb1366268c33f86670abe0e841a4848e8e8b262c3a2899a9813136c2698c0898e70e5425a492d8e0a18923a2c29318e626dc3a289bb0fce24b41908c4911811d163f38745104e26fc4d184d3132e2f342ba87cd1923259c42788b304f931ce6398c8498f322bc4b188c09187266c28984b913160a4c00180ab04f6230c63c8c91136e324c4dd8c6d137e1fbc619cc33132e13544c98c9999121e72619cbcd0f3a15d46338c3298db12e46364c9789b6264a649c4b9192626fc636c79d1912264c26d84d518d932260c78bd51911324618c8c8d992232163bb89ba9907213c4a74c798972266c3f38c8d137e320c4cd8c8513761f9c4c5829318f1323e4ac8882991b12e43ec84b0990b25c40068c73191a26da639c4b909ae137426f8997134631cc4c948c389720a4c4618c8f137e324c64289ba992b253c4a888c4990b1fbc6424c93831e12e41498319192226dc3ce8c3310ae258464389b30ff21f343e585750df62f344d5899717aa13544c94c878cce1a0464389aa986722546194c91897203144bc84d709ba137c4cb89a31326157c247849317c212c41dd85a10bf604840b64c8f98e226dc25c897912e21f7c3f0879d08a6167c2d989a30102136c3968993191326ac3428c878332260a461c4b905261f9c46189bf191226dc6438971001a32364138c8b9346136c2698993132e2f841c6800a9913230c4df87e709720a4c26b84dd09be265c4d1899318e6321e4dd8c8598f2320e4608c8190ae258463acc4f0f9931ce2af848f06d61de44d348c38fce0a4c00980110b8f1d144dd892d0642171c4614c7189ae1374636c997189a268a3a2c8151022268c26e89b68a27262c14980030022003c06c887710ae22bc289874517f70be413e474585f221ec42788c510ee215c4b081350e8a26ec5fd87e71002201c4db89a309d631d25fdc2f912f225c40248977000225bc191821701fa2214422886b00da10ac5d589bf17eb1f3421e87ca8e8b21fc429895510f6213c4628879109a23dc43b885712c203ec00a801118e62fd44df8745136e31d427584e51346265c3fd8485064214d416b87bc97eb21e442688f7002a00445fa89b718ea13ac27289a3132e121429a8537133e16a4297451390fe214c4aa887b109e231443c884d115621dc42b8961115e04d42898c6d137621e442688ab002600444968bfa98db31b463889bf18ff0bfc13e4c7181f625e44b8801300221f7c3f085b30b62020411882d505ae2fea636c7e718e226fc17f87cb0646086c6364513826a09ec28989bb18f61f9c3f78807137e268c63ec59f0fc131ee43d884f118a31e6190892d85ba261a289c87f10a6255443d884f122a231443b885712c224b40248977000225bc6398513137e1d144db8c7509d6268c3fd83230f9a1f2c10b843d0af603fe03680ff10d631de4ad888498eb21f4428889b0f3a30ce3a48c3313052e363c389a68e9318dc009800f033206ec4d582490cce26ca3a2c7f506461f2c3c9823b0de218dc3a287791366269c36c876c8a2725e44b887df0fc21bc42ba859f0b6616c42d489a3171a02044cf89af0e3e) (ReplayFast.packedGroup 6 0x144e1c0861c8003261c000877d136d0ece60389aa836b01b442588728003303400040cb88c6176a05dc92112c6235a000c99b000202ac0da80cb0176304414387a08177144c27584e509da268c4cb899301760ecc4c740bb8fce00540088829106626ec4d9854108c602ec24245138fce005400883b3131e20d44148833134626ec4d98513132e150424288f7109a244c62785d68a270a1c00a800f179a12cc2ba87a306ee18dc289899308c60ed42ed804b11b5144e3428983052e262a1d9c293131506d64cd800101560054008800f036a171c27584e509da268c4cb899307660be430c898f02ba144c06c889b137d0ece276899309ca265c27589a30766263c30cc015002218cc24288f7109a262c60988d9112e0054009800f0c6e18640db83b91306118c63546338a6a15044dd85cd85da1ef21d9c0150022003c0ae878f01b21fec43c887d137e213442888f711ba121429b85cd133e0ecc2d48c188b8f06d44cd80010156171c4c7898b115609ec00a8013001e18cc25987a10f3a264c1bb82b30c6e260c5ff81b69157262c5c68c8a913721e442688f7090a14dc61e899e8b8f02ac000899b036a171c607478f802a0044007815d01b221e443d884d109e23dc4628485064214d42a082d70f7a26ea2e3c011001e2f342598575089e1e3c428887d01b205744d18c4d137e144c2e3478f8f3a18dc2598377002a003c44d88dd076a264c3c78c711315171e1bb879d12e2324c2e3489f86920e822e3c79d0c6e005400785c7132622ac1da45c78f3a19b434289ab1306262c0cc8c9e836b266c00080ab002a004400787e7036a171c27584e509da268c4cb8993123e263c41488331376227c4d9491f802a0044007815d01b221e442688f7090a15044dd88110a2626fa2e3c99b000202ac60e898f105226ec48f8833136620744df883513461f9c00a800f179a12cc2ba83770b8e264c23183b311b6213c48a85d30a6a123c1a487408b8f2f3425983770aea0e542e389aa983b1f9c4cd800101560054008800f183a26fc40d8811134626ec0ae80d910f221ec426884f11ee24546128bcd132e15042424c258aea16a42eb853b133d307628981b48e8b1c2c3e441b58fce266c00080ab002a00440078745131e20d4414881d1066268c4dd89bf136606d427284ed132e264c44fc54108c6121447b884d11b2244c1d9889f0ba530262ba84b6836b0054008800f036a264c2318c09132e150424288f7109a236448983b30ba60ddc2ba84b49813118c00a800f179a12cc2ba8377076622ae63388d6836b247c5e685750f9a259c42788b3036a262a3a2c7e71336000405580150022003c3a284eb09ca13b44d189971326057406c887910f621f4426884f10a223dc48a88dd090a15044dd88251366118c2ed83b3113f15d460c47458fce0004008800f0e8a26fc40d8811134626ec0ae8c7b01b11d164cd800101561d144cb87e7113e268c41387811375227e008800f02ba03646408876913315d43e647458fce266c00080ab0022003c5e684b30aea0ddc3a289931132036400a800f0f9a258442b88d7076a18dc612489998ce21da3a2c5750fce004400787cd12c2215c43b80d902ba268c41385df1376123c1b5877f134d00066068001136e135c26f89970e8a264a422c6db00c51d16055899b17c20e343a0c971001a002a289c2ff1315034642a889e8003266c06884b90156004c0088001131e144c4c3898b0e8209ec4228895112e215c42689211156304c13a82d70f061e243c389bb132e269c330867318be12cc4d589b3137e0ddc312c6fb0c491d0625c80ab01a2144c60e8c8a8a2712e43f38835103a20cc3a28513134626fc4d98993132e30245f08bcd13560ddc2ba85c78df61f244b0896710ae213c44a892513163224311878f0c8a1e8c1598982836b322413e40018002262a066c951113100064cd84b9015625e44b88001019a0be413d82ff137e31243f087df1356167c2d985b11346020426d84d30e3e264c4cb89b317c20ddc3ce81b50d0a260a066c0d1019a12e405585c7137e31b46248c631356265c26984d51346264c3ce859f0cfe1a1425a89b313060ddc0da45c781a212e4055879d0e821fe44d98c870cfe171a3a0c0d1097202ac61984b9193e171e64d899309aa265a000c99b01a2033400080ab12e200342e382ff194626fa0dac013001e314c12481b5176618822e3c7e7002600443a085c7137d1d063f3898718721d044d14c398972136c2698993132e2f342ba87cd12ca213448387830f0e26ec4d3836b091e14d42aa851b133d30be1ca84b2800330340004bf986d6182a4bbc6db0ee925be36f8ca491d72fe449448c38df6187245dc5810f9922162d888838e561f72435c3950c550b963e4827997d6244209ac7df18721f8207fc233010102ee47c85dd0097213c48a40498a76175a001c6670f3900064cd8003026a02ac4c580bb131e03fc13b827b04f231bc4c7801500260044007800101b221f4428889b11ba304c31b878f036e264c4c183b905661a043d089b309d6118c4d14001931e004c0088987108a225c42688ab04ea1e0c0258049000203f4441884111760b92422c4b90026003c422899309b6268c61187a10c6e0acc63248458f3a1e3e009800f0c6e1a1463246338f3a19e4617427984f231ba182c95d1155))) (q (ReplayFast.packedGroup 6 0x15c447f84fd1a05249e4b08b710f2523fe51984b904e614d45078d01148e13e42728a23145615dc61b8a4f11fe33d44128a4f0972024c0488a3b0702127c48089031282246c493896b1a3e33dc3b886c9197a28fa68fc825149e024c048808f00e201cc37887390f921f4c36487fb05f21dd450f879b068133d641285770972024c048853519ea199c378870f0eea28fc35887b71436332c47e890312ba246c483892f12d6146c34b87d301f633060f082f905a923fe2bb8a43184a118c2e9891512a223fc6604c3789ca28ac27c8a23097220443ee87e1186e290c69784e5145612e450d880f1a3d30de378809301221c5c51d8381093e24044a089270c3a18dc31e8c369a630c343f04d2f861a287a696c65d0f2534ae13c85d69a53337413f4d27922a1772692c15d101a175c025c04b0f25246648d89189a470fdc5c282d30a6534863058627069d347e27e84f5141e28cc68ec15d1996346e68b85d69a330b1c3564d179096244268ac2f910a1341e0cc828084e7344c1398ccf00e601bc2aa855f0b6d22ce1b2800a909f259c42788b3050109ce1398d071a27292c688c783142d343e3a68d0d92c2342e4b189389a131cdc3534d07999e01cc03785550abe16ea67ec6f30c39332633e82be915f202423184d90ba509ce67e8a4300a201542cf85a90ae2333c5198d01148e204427287a10f3a09cc67d485390a6246242bc2f919fe1d3a139c637050e204433086790cf628ec5118a1308c6285c6648a1f056a286c507819909b600cc457885710ee225446b81b7076e09cc1bb80d5015612ca664c463050e20444078249199224e442b8a1b033222ba664c8110eae1d5435886f10de6332451f48af915e248413e861f1a0b0be467fc6f10fbd33f602880550b3e16a42b880930122204c67f877519fa340e5238d018efa285a67fc05100aa167c2d485710db228dc67f8779148d33fe02880550b3e16a42b88813199e13943ce8cfd8ce633ee63d8a3690a3249c42888b504f933e618687de99ef024c04887730f621dba67ac09301222094333877299e71bc43e44cf18cc21cda677c3950cda13b41ec4ced89da1e8a675c4d319d305742eb4ce7942633960cc861e99c7133c670c4630ba5337e3fc82ff192222aa66ec96719b725444594cd992ce335e4a88924986f30dc51b48539952214c4a14cd580a625f40c44cd39206334648d88b68097012c4a74ccf944e1e2450b4ccd849206e2660ccc10945332e05a84a299931f7c3dd82c30d51331e124874e998b1bd43e448d98ff62362661c5550a55330605a8a1a997f0b5c3df4cbd8c6e199c6598a3a9977153c3de4cb982ba032a65bc8130f7532d640987b8919325b4190885590aa2322659c38119631c1430e4caf8b021f22656c46310061d5a655c4630e9932a640784630ead329e382861e86ab0d541bc83b4994b14d41a8849697072e0c13f4ca3915e258c43b409d82ae02740694ca182b62e2e5c5806c993f07e40f98324993702d41404c9985da1eea64bc0bb0761324e1c084630e9a322e49c8b7d92c62df2644c2fd017209fa643c70511ed32060aa82fd064531ee3c38a1690bf05742ed484190be013a41fc841107d31d61c0849e98e30d2c20b837298df20b46358c3518db1b7c3004c6b8f7a1eec2b4896e92ef11d44bb4c3585ea30d2632c421083a182a62fcc5f18c7158c37187b898bf316c3dc87bb0aca30d2629cbb107f1262e1ce898a989b108c1b74c4988460dca606cc0d187e29dc3288ae4987f196c3278a80987b1c6c3b94c39805600bc25b89e698671f9c3cf4c0d981a2cea60ccc110dc61b9460c4c2594861fdc5274c1d98221b8436f8c19972a018c609c2f50f7930463dc87bb05e62e52607cb1709ca2c12606caeb0caa2a1a603cc0715ce19545414c078c7a18fc53b4b958ab62e525ffc30f0fc71c7c3f14b8d872618aa4d9c4e70965268e09284271949263e31b863091bb250446e498b8e3218aa4c1c6b10c1525c61bb8634923f063c13e48fb841a018a47bc2ff0f9500364db800d11f623da475c8eb0c3923de143800112fe23dc3d048fb801a26dc47d89870f0e1e0c4d389bb0cf620a44c1829d131d23ee143800112fe1e8c47bc4fd181d06c627887a2801b26dc000897f130e00343c48787132e269c27e87a1000225fc27e80ab056a0adc4c5898f130623ec4cd879d0c6e19e433081b1132626ac44a838111ed23ee3ce84b30c6e19840d883771356225447bc1990e93215c49086208ba31c445de41b18026003c31b8748801b26dc4c3800112fe1f9c3c487870f06265c4d389bb09fa20944088827105226cc4df89a3131e00344cd8581036217443d1478f8c161ec424745d18cf219ec3308993130626ac26183810f1e127c4258894836316043f38013001e0adc3cb898b1306236417f824912c2259c42b884f112a230449c88ff03761e3c0d883230cb626ac0c7899317ca18b41b585d10de2182c1d9c6b10ea500364c7800112fe13f4055897912e200345e683b30f4619e433d804101ee03d4090813f02e10ece0558bcd0aea00044bf8013001e0adc4c58983115609244b08857112a06ec3c7865b076523662c088ab85fe1f3244dc581117621e65f6849e909b254447f484b92c623ea3a4c749036d1e3e009800f0c8a18ce12481ba8c33053c07b45c78c82) (q (ReplayFast.packedGroup 6 0xbc1d143a5805e0e921d0c02f0741010601480408903024c2404479812611e223ec09308f911ee049847a814b006405240a78032029a054c019015109a6048826884cf0244133426d812209b20b6c08f02d905ce0478172807b00a401e4175811e05d201fc029007d05be047816e977f00bc5df40bf805602fa060c02b0181068e01681a2818700ac061436f803a0dba135c09104d505c60478170834b00b40d241a7805a069a1b9c01d06e50dc600e837086eb00741ba418d803606320c5c01b0315062600d81889b23023c6c84db9803236e26b6c4171ad931c600e8c709bfb13346654dfb83fe09aa6fcc15d053e0c826fbc12b0ae6018417b4df585da32ea6f9cd0d0f95371e1598dc69be31b243dd49a385da268c1a14def88a611143b94ded8eda111c3ba4d859b0a2a526f5c3f50a5537a61fa87230d4d0e461c884ae928307a43564931928224c26f3c1c107a92f8e0c78be29bcb061c0ef49518566363a456c951115924be4ae892e9bc71b4435384170c15268e3dd89a30f791b2e36586cd00c537865bd87ba90d321a40364ddf8b321f826eec4570bb5376e1db83b9068a0d6a6ecc223044209f26ebc5870f99375635887be9ba7162c24f4dd18a762bd22f7c5ef0ee9373e3b684210ee537361a883b0927f24fc4a089169b9704fc1a04dc9816a0a341408cd3094d371e340879e9b8b13c43d04db78cf61e8a6c4cdb7056636226e1c595095d2186125804f10c2229a6e0c1a10c6136ee10c821704f936de6db8dbb1b1e36226dfc6b315f936f628287a49b7735c454a4db9823602a26dbcd89152a20a46d64db586ee18aa6d9cd0d0e9d36c601d850501ed36be05a8a5a9b5b1e0c5814dab871e18aa6d4c7210fc9369e0f682d49b4b106c3764da38d0a13b43d24da18e0a1f226cfc1e905a93676100818c9b370e342594d998efe2c0a6cbc6850f4536561af860a9b1336245804d938b521f92676c68519d9364609d811902dd363e33d879e9a171d34490cd0b1241363634287a49b170fcc1a74d898efa2a526c3c3690c152116036886910b11ba636e88448dcf1b9c03086e89b0b0a3c5574d838ca2331a6c0c05f00ba1baa6bfc52b042204745d8806299eb02d467a8d769afb051c0a58bcc9aef02d426584a4987333443e545638ad2159c03141cf8ac6159403141cd839e07341ed4bc988c61bcc32186b50e992eae5e4894f803a18420e5c42108f104d60e589d3026921460cc861590a218720e5cd771032253c24d81cb0b521f8461c8baa839720646b98787026a00244ba89f30ce61b643cf879d0f7232dc27284eb02563134177856d0c2a107c0c481cb0ee904d66bb894f103204d46bb894f175503fe01680fe9af71c7c6bcc3130fbd35de2d88ba89aeb006400e84949ae713b464e46158ce618526b8c7890f0e2be267dc4e50925253e4a78cfa9adf280c040486992b221a26b6c34b07f535ae59184f915c135a600c812712dd359e00c801d092d35963f287dd061a20f26b1c2cf0a6535866a2849e9abf20443ee4d5d90321e726adc2490ead3546309860b19ab19ec66a48b389f222ca47cc95111f121ce50b88731a261554513c789144d21ee4a8887a99a335444b448df99a2237a6acc81d0f41355e41980029aab0ae43d148db92a2236a6a9c4e316ed22e646588b89aa32e9430e4d4f8d9e348a6a6c39b017e12da6a5c7210fb9352615883389877204c61d4d47893e18746a2cba5120121ce4398cfa918f35044634ce18986338269fccd90f9134f637886a69a1f0e6c4e34ce785fe09fa4e3c97d138e002a600c6610c59249626f8792916719e445948739a2621cc68148ff8dea343c66248b381260234600487390e623fc51782730126023c4a78a43116628fc69e86370cf2198433d8a231476284c3798d3f1466118c6a287dd0cc228ec5278c250af61f244b38951124a339c50d4d458fce20444148a4f143e15ec3e482491a8725a43aa8d41928224fa69fc8270bf134f643988b3147e253c52188ff145e09cc029805112fa01543d1879d0fce20443d88827149e28cc2b6857b0c1634f4316860d037e062269ec36b138e01cc51d889f095e331469e8a2a99cf18dc33d8ce69a7b259c1a8836b12a2288c46d8d3b8c8634e626183811a6f118c1d848b380a625f403980550d9e1a9c1fc834b172d21ce47f827300e201444be89c700e601544398d01148e34dc69c87370cc2182c3ce8827116615b269cc8110f760b043f04d3780e201cc3d886cf17fa1cca69ac66317f12dc640b8c9892c325f44e388b290e71bc447f8a2f04e6024c047805100aa14d436c8b710d1e1c443878a4f1476253c5238961146615b443984d91446258e33a8bf892c320ac2fc494f8db2024c04888250ce61dd2439c57b1386024404680830fe61f244b3896512c225444ae8963124a253c48389110ba6175c69a8793050e187c30e85170a36063c2178347080604c41f388e5117e21cc0368197142619dc0ee4d358c6e191c305836b14452dc636c809301222dc432f8775104a340a5b8c6d90126024403880730e72204c3ba86731a0523fe5b88a4711fe34ce27a8cce9a5f1bec1c08d1f90f21f2267bc0b50526332c17f8cf599a609fa5b8cb7111fd32f6332860a90db21b40364c378cbe182a5b8c7770ef6292c2af8a2691ff28bc02880550ada) (ReplayFast.packedGroup 6 0x1c145a34eb791162dcc0af8eb588b2176a759c4e509fa2972008c011001e000406a4eb186d6183a757c36b091d025604a84a29d5b2a8c37d8a9e9d572a8437a8aa29d53027c06c4ea78f7a1eec3728b949d4b06645474ea386b20ed2750c66910d53a7e2c084a29d3b2cbc37a8b2c9d37390c1cd8baa916322c44b2827f0f9a02ac6274e8b9d162dec6084e998a0a3a32617c4ef185d3a5e042808903753a562768e369d271bec56849b193521b3c36c89b10dea26d2748cb3b0dea2ce2747cad30dea2b52746c6790f393a2e2ad8c129b8b0ad46e24e898a0a38da743c00900593a1634b84070d393a0e36986129d0300cc1dc4e7f8cbe1832486c39b0a191afe35f84610e991526027890d0a9135fe3de87b91afe14ba73ec44b1ad939ee387862a9cf32b3c3308ad09cef118c26d85d29ceb0d141c348ff8d66118c47f4e7388c61bd43a64e71947227d45c54e6f82ba035a736c1970326210a735c4e7091d39a629c8e6788ba174a732c6110c16083c0c44e638db21daa730cc6508f1397e12489ac98a71b3c62985630f7139760cc8ca69cb72d342318ae898a71b943dd820d0406184c35486ad06ca11346294e5986a205f43084e578d9e1ee43dd860b084604ac2b64e55893e394e68b8ce09ca3394457b84bd15c5394625d84c315b9393e5f687c89c9b21544b64e4b8702351a724c6730c19391e330867915cd1e9e15a87a69c8b25943e44e438cc218aa720c249195138fe1b2834e9c7b08fc3aa4e3b8cce1e7a716c4fd1c5938e623183b69c6f19b43ce4e358116021c2ed4e339c5615a42b38b7b1c6330d43dd4e2f96522c2c2bb8b1a945f28bc00488be800b00144684e2d856a1e82715c7b90f7a0bd45bd4e2997620d3c21284230f71389e0af884911193896013843306b6235600288d49c472a642bb8a9698ef31dc5b948a196e622841f342a19c460aac1508a709c4729d41528a908533388c14c82a5151d388e538828f14e538867108e231632162c5844e238af616045834e21966a2c5c2bb8b269c3f12541a484b29c3b16c42d980089c37111422783d89c3329d43288ad49c2f118422d8b8a9c2b02d425342af9c2a29cc1578a549c2b0a6c14c8a509c2704fc0b74e118d961a9a707c07500f216da706c02f005612ca705c44508fd38260ae85d89c0f113c1d34e058de61a5262fcc5f169a1aec59d4e0380f616ea4a7c01b129d38062318033076d189e2da84530b7601ec0a487370c4e12ca6ffc4530e6e16e603d85bc8b6b16e403e85b49b6301e403a85bc9b3b334c14049ff93fe367426c84df14c1367657184dd14b127fe5988a6b09b62bb24f7c9ff13dd35360a480c297772eec5964041811a0102657c2a90522295262fc6b50d7a2ce24dcc9b9148e018a60bca5f016a2aca4ffc9ff161213345304a0b940e15c42474a07892a04a42474a0384d2082c0ff86a893ff131426e8a5c93f722fc29d891a93ef0d2c1b089e293e71af454e49ef96622c4c2638a6a93d72a6c54b84c51549279e017802d0c69278e35389bd0ddd277e31c8a8293b70fdc1f7852306e2123a4ebc4f913a719b43d149cf87ee0d3a4e5c4f9138b19e43d149bd8d4e081435749ad82ba0aa419249a3840206224d0cc79063d261641689a2930320bc62f497d8c82305a4aec7ed195d230e31c88c2801726d4005495b933a25724acc99912b525264c88958928f26344a44935937a251a48dc9a51269243e4dc891a9217270448749079362242a481c995120d23b64c4890291d3260447648e7935a23a2471c9a911cd233e4c288e2917f2684467408192fa0202014c97b117d005e00b8028803f25cc00f497580363672048c2250121010600b8040807b005c01e403f802e00fa01bc085006d00d604280348073021401c4037804200da01ac021006900e60108038810325d4040400980120202005c9ff001525764f3800a92b7278c005495993b6002a4a4c9d70015251e503800a926b27bc005491b9406002a487ca0b0015242e4fd800a920f277c005490393a6002a476c9cb001523a64fb800a91cf27cc00548e3939e002a467c9eb001522fe4e2800a80ef01dc005407580ea002a017c02f001500b6016800a805300a4005401f803e002a03cc079001500ae015800a809f22fc0274005917e0012451c8bf114501b6487806c90cb24d44324849926a2122465c935119d211e4a4884690bb252442e48a192b6238a447c959114105ee4ae817a822f257408b488992ba241a440c8cb110110fe48d843e8827246c20948719236242a437c91b12051e2e4a3878a887f23b421f486791d210fa209c8e7082505ee447817a822f222408b406d90e201b2432c86f00d9013e433804e90c7218c027484990ca013a002c8490009211e4238004974700945d14c878012353260ec82d18392da63c68b689793200c5e4409d853e02725ffc7f5190d171e37985c6978f0adc6d8438990422ffa128c02f178d093e044824e849b0224126424b811209420afc08702bd05860438160830b02241254013802606121c3c02707110d6e0138386802b00541ad44658116119201bc00f006d00d6007803488d3022c23444678116119a01cc00f007137ee4148c98812302446fd41cb8126072a44fc02f113d313600e8c4c98930074624447f812611fa1d3c02f074d0e7e017839e8747)))) (q (q (ReplayFast.packedGroup 6 0x8ac134499d921e26663be88ec822315dc67040198646044418f4007800e23b400380190efa243a4cac2b11c25263640b87ba92e725cc48745938b26347a4c4c30d1046377a4bdc5771ec125ce3bb8934929f07ac35448bb8aaa125a450c22d034d0d5e0a5814505a9006600c898886ab18ac318871b03450206278805b856e1e8200cc0191eca3df202bc0bf00fa0e8200dc22d034500660038019003624d402b87811331015e27a8d74803b0e0467e401b9ace00642af8f6c8033007400c80070036359c7ba8935129e015c3d084950f623dec4cc4057933a02044e080071eea24d402b89a5133212e47bc89b11f05016663a8d1719c5015e25c894f010227044ce89a5000e3dd449a8f791ace14d42aa84f909fa22fc4ca88e900ae0164473838118ea23f4480884d11122e9448a89670a2e0f741aa87f7136a30cc00386371a8e32c4378805a86ab001c67087c9136a1bc4382805b920e1b2435340599ef225ec4b9800700b218dc33086670cde26a400588cf0fee118c6708d1f00662454489891111b621344448beb1d020d54251851711761f2466283570166088c45040599ef2001c3cf862b0fce2094378800b0f9209e46704057933a001c7ba893501022704474894f134a3de402b839f074601f403f845102de0164003805b131a33dc4a4882917de0bb43cf87bb068619843338a030dd5253e4ce80811382001c7ba89351ace3e046ba879b129e26a47c3c78711d93e0600e801b13323e043d88f7b8c263dea7c2c3d71dca0f6a7c0c9991f021e6c7c1c94f1ef53e064d2899909763de43ce89b193623dee3c289a89363001c02d801b0bfa334433c89b11329020600388ed1efa3dec143899d131a001c7ba8935010220444d28f791aea13e427e84b90f362654474894f016a332c4d4890511720a0413f818f05f21f7c3788453073e18c447383810c7a351a7bdc99d131a001c7ba893511da20444d28f790f3e1e8431b84b91ef6239c7b684f909fa2654474838118ea0a3405a8905117209fc7bfc2f90fbe1bc46a34f7d8f1226627bdc0071eea24d4408879f11da19843c389a893231c843ef408190221f8418689911abe08dc17c86f100b20074003805b00360c5416088ed131a02043dd82890e561c7439388e70dd6184433c867b0c6e2654467838110a13de600385750b0215dc4e088bf1022357c3f08237062a0b3c040844d0a653dd66b38535134a267402b800700b61ea42b98d7509f213f44ca88e91eea1dfc4d44f77861a20743f04f7589720074003801b0c22184c330867b0c6e19cc3ca86b111ce233c00583810066200c23183b711ba236c48b893d1cee1d342ba85810de21f744e04f738d7a002a7b8c78112693dbe41485cc9acf359c7b6c999000e3dae3c488ec9ed305c409d8f630a5d26c631b8007135226c43308e4b11cd3d9e22585309ecb13946ba4f63827e05c27b0c80f19c13d7e27084929ebb1b4c36880629eb712947accd450c413d5e05d83b69eab066405a83810c9600cc6bb8901120a318444088b90372035c18d82829ea70e0c1c2884291f71eec3dc860d025623ea7a8c2ef05e2158c03184250f713d3e2aa87bd0f720bbc178842500c53d3608285309e9711dc1ec43a786920e9a0bcc21d02f2078a7a4c2490cb21d527a3c2e102ae0c927a2c27f1e7a0bf443449db9e42152c766852f13b614c2199c55f0f721ef41088f4500c610842f885fb066604fc0b64f45824e3c3a7a1c4e5095d3d06490874e9e7f050405f4f3d84fe087c1404f3b8cfa3ce601d83d68c0b181430384289e6f157c2f84f35801200aa799c70f0c593cc6259844f113d3cbe26f84cb16253cb6228889e986f0db461b4f2b811602141dc8a209e53098c3b84d1f8e020df468f4f27906a38b2792c88112093c8e1df834906e13c862a584929e3f0d34224839e9e3b15943de4f1b8bea17ec222847a9e33335c2894f17906a38ae27f8e8c85e738ac2b282f29e2b115c2fc4f13804200944f88f11830606da786c08b01121d52785c7030f95316e3718c5a84e73c2c367801b003a184a049cf0d011e024c13985fa9e1f157c24942f39c56378417981ce9e1b023c04985f89e172fcc17a8980854b0a9414e8ad69e1313cc2a58eae9e0f199c3d14e7589b639d265fc535197d3c16154815d06453c0e1a5841706e13c0676684969dff19e41b586109dfb0e041d84efb90ba218a77cc461081e1d321bcc379093d3bde1b58ef589c6123a779c4e709253bc610c81b89ddf155424948658aaa3aba0b0c86502c13bb628289c49dd7105c2984cd18c1a184c33c836e8e8b1c2c1bf8cd10e891b0612286c10e9d385e0458e169dd3129c42588d69dcf03d407b812102e1274e28289d296ef13b45bb461981561862772c44308f93b8e27c8eae9dc33b342974ecf9d9e14aa76fc6c70c153b763098edb93461ab276cc65f0db2183276bc4c31dab118c67081130bb53b4e3678b4e88bf117c35b874c9da33b342984ecf828a14c2446c15f10cb2194446440b8bb6102c2eb4ecd82360292765c11b092d39d601983b71cea0ee271cc027004238e44ee4ec98cc621aa763c6cf0f7d3b1636786129d8700d41db4ec1827e16f275fc4fb1d5d194e31b86530cba2a745fc8a929d7b285c00488ec9ba315046e84ebb86d61252733c8dd076115162a28e669d73) (q (ReplayFast.packedGroup 6 0x20cc3d35045903a38b2424c7871d790b9e42482e6908b211401a50439112145a820c6f119f124de4e1808312f202c405688428e1b24dc386503f902e173281ec8170f7940ee1408c85036d40e66e280be8bff195401982a902ba092423185db122a245c06688db1a8206ec74085ff195140de0fb81fd06491046208840d0bb940d62bd87c89d3f12ec74f5033852218fc0cc861f206324ac45c8c7e973b2e743544df38dea37cc6c1502f8ff615ec455502d869a0e82815c6c90f7140a6426896711b1409e48885daa04b16042638b9b19a63852811c7831d7940862c58c7493ef0d944fb501f8e6e1aa2049c0931a253d3e1208f4ea03b063c7eb49838cc21e7a319c65b00660aa4319443d86a2260a218c431087a1d32049c093104e340a80dc2ff173540661fb852a9a671df475e485790ae0c7a049cd031a66024a80bc0a5092d40565c08b9aa02707dc18f5011902a1ef23a1c6b10e861efc16b831ea01f063c0ec500d9e9209242e783249c971324725500b974a25a44ae50098f320772803c15d1a5540163218caaa00733643e550018c863fca6dacdb5093d3ffe2958a2e9ffb030c07b43a787b20e9c1ed4ffb8da20d8c3538451069d3fe635986949fef1fc43e44937836a24da785c2191e153fd6082812c90e321c44b54ff38996392a7f8c4e5091d3fbe213812b00c53fb67f48565039e25bc7f5c2ef0f752f5e2908517026e043c5eb4fe98f7a1ee4178896e9fcf1adc1ef86949fcb06843164fe386221f827f0c72d061e1f7a7efca1b0012251a7eecd53180a3f6e0a480be9fb30fb43564f679ece14ba474ca0f001223a27ebc28904f9150e0ad85430bad3f565498aa3152e190c1c08d471fa71bcc5504fd183b21e6c0eb4f4f848e2e2a003c0071e9d3d460038f509e6b001c79a4c5b800e316a7aec0071eb937860038de09c67001c71948fb800e23ea199c007066535fe0038d7e9d4f001c7534e8b800e3a2a608c00718213a1e0038e8698a7001c6294077800e01da6d8c0071b6138460038e1080eb001c03a402b800e00aa03cc00700f100b6003802c9c1b001c706402f800e00ba4f3c00713cd261600389848ac7001c2b146e9800e1ba20e7c007039d1b2e00386ca98d7001c635496f800e25ba637c00718dd30660038c189303001c4c04c35800e30d260ec00718392e560038b949797001c5e54b97800e2e5a031c00700c52dee0038b7a9727001c5c949b980aa014c028877d13713efe095811f05a9383e24b8b91824e02924e3c42506e116fe7c380071f7e2e44016802f00f2271c36c86cf18b61b8c005890707f626644878fc71dc6256c481847b1c1e124c24785bf01460484301852b0be623a431888bf1236131c47385770c863f363798e4a9c1f001c7df8999121e3b8c4818fc712b62e4436789070db2002c4e38c5b0dca00b40178077002e12e427a891b08c6383c24b83510c0618c447386430702325c67e4e0f8916049c3de88290f321e5413581dd1cc916fe003807917221b3c37183fb138e316c7df80751c1a124c08d81270a621ef470788150b7d3f2e2c587c89f930d9c7e2c48f092e13ec0524fbf800e2e444e385630dca3e1e7c388e297232e444ce4e3189f603ca5c8cb910abe246c2b38fc50016271c71889491f8e203c7df895a9f8f001c7e34fbf800e2e442b480750abe271c2b38e3102e2252448d80791f8a11f42aa88bf0a6a002c015802f002e15dc7e589031f7e13e41ec8685119e092407988e902ba131c15485d7123a21541928f0505ae3f243dd8811121538c600388291c613f2e0038b910aaa22fc2af891b0aee14d47e2800b005a00bc4e384c308c6338448a8917109a350463a88e70c6218d431b86610cde1bc43aa874d11c6233c3598249120e25244148e329723001c7e2800b005600bc3dc87bf0fce0bb44a48fcd117e2674408882712163f2c48d8fb71f9212dc2bd87cf12b6259c4b5884d12322e4448184c31fa2127a5c8c007138e13e4249848f024e0d9c5c84fd1800e1f9c016802b005e005c1c0846311ce176c318814f02ba1e543cb80f711d13f3e20b83f89f9b1ee47e6882713393f363df8baf0f720bb47e28fcb102226727e5c00700ea01e441d85bd1f8f13947064fc59f8a3f1c3dc4fc985fe251a7e2c007138e3f146358fc7904a26727e2c007138e0bbc2b14fc38abe3f0641587b89f7f04a42b6848d09120f4a7dbc0071f6d3ef6090833e9f7704940b74fb98e4218d27dbc6f10df6279c47342f3800e0bca7dac5810ba53ece40a87b89f63129421c84a285e720bc1794faf816a034a7d6c67f1f5713fc3ce4fa989fe38da7d3c6810f49253e392894e9f4b162c6624fa38b5612c27d0c3a1096d3e7e2c584a29f3b05740694f9b89ea206c3d04f998b161f327cbc8130fc13e562bb84a29f2720a43cf4f918a56114c3534f8f8e4e16b43f24f8d8fca1d843f04f8b8156063c1414f899032000a7c1c4c119953e0641280029efb09247bdc4630ea93de60f9831e9eeb19ac3164efb9df600d27b6c237062d32261448c889ecb1bd43e54eb58cde1e8a2bfc57f1d6935d63d0879d0cf60ae26b3c0d519460a0268fc19907023722619c8330cfe1e92501c1a30c6922f618380b104fd212642488bc938322e414049b5856a2f3a4d8c0b9094526a65c0828085c7212445e82e2934b) (ReplayFast.packedGroup 6 0x3fa2179c05105e5001e02880069ea301447a84c5b80a2316a7aec0511eb937860288de09c670144719427380a209ca47dc05111f50cce02883329aff01446bf4ea780a23a9a745c0511d1530460288c1098a701446294e1180a23842004c051001138760288e1c930b01444c2456380a2158a374c0510dd1073e02881ce8d9701443654d6980a235a2635c05118d525be028896e98df01446374c1980a230624c0c051130130d60288c34983b014460e4b9580a22e52128c05104a12f2e0288bca807b014401e403f80a200fa5dfc051177d018e028806296f701445bd4b9380a22e4a848c3930c5d423e5928f9916bd42360288a2b001200bc317508b80a2155c2a98062a11315dc63a508789ce1252842c2ad099a1e4a841c20d031935be0288d6ea10301442d685af1add41fe02885630dd941f65ac82ff15a941ee55a8199165530e637d8643187117d62fa85f9083e11ea83cc0510cda0f541e88505007941de17c87e4a0eb01445bd86a8a0e7014400488cea0e341c43fe87ff165d41c6598880316a941be3fe880115a941b61bf8459076d41ae318862b20d308d40d1506780a215742b08062a0cb130c63a50638fa2418666c861ea0bf154c29850538ff240b617f87d0a037014436c8d8711f53ffe028836b1d5e182c3088a07084e083c0314ffb85661e846db88291c493f4e494886f0986160463a4fa78332192c3104f9d856620cc7d34f558702132c00e8f539a8a129a7a4c449069a0fe279ac3f303d9040e02883ef00c61544081852e9dab19bc3164be78ce22f9a75bc72d0fc93a6e35a8aa09cdb052c7364e878cbe18b2738c6630c5939b60a1852e9c971c145504e25953a37463bf8aa69aa30a6c5474d378e3a1f72692c2570ee1344e0aa8e169a23078434b4d0f89d612ba681c41907f5340625d85770ba5335602e8572946f01443f08a370fb90d663278359099e34da667c63d0c722baa651c0511e6932865518fd3153d31ee30e863f0c722a1a29fcdd115ee14fc58c44158882105423e4c3798e214cc295811f084615ca612c14f178d2fee050829f1f392fa60b88173024200ec07a4b8d8b62293e39387dc94971ca43ef4a47846e1cca521c289097602d4050815d1736328c0694a3f80a2002449a4a3b87ae0f6420e8372946f051c5df4a33846a28ae0288e86944f132c5134a138526406a4e1c661142526e626e89c28e871fdc4dc4731851a2e6a397c0510236018a2b7c72f00fe1cc22b5c56b00be15ba39fc73f0e85289e1488f549447009c7a94a1f804a39b2049c4c90125286e3238e4a942f1bcc80043e987d23fea446c0871119284e7648e9a935726ac73849c3855a34922bfc4c30afd1b6e36d8c3692f3202c7a44961868e389200ec643003924de38287ca916713847874873889240b22e3c0510012239a207c0510012252207fcb8d00e7014400489e680e3014407f406f8312184a028c07300e201bc75e8c7b146e01445118d01148e22cc513432786d6125a0d7c2ff03323f5a099c1551941024e32b85c70702325a028cc7b146e01444b08cce811b09e47da40838af614ec2e9405597d21e4a029cd6d0a5501466818093146631ec51b80510c160234521846300a6015449b86ed147e1ac40388073010628ec399864310e604cc40887bd05821f7a099ca430de6024c519807100de01cc5278c250e9a24ec49c892f17d61a5466283dd0aea15ec7ff4083810628ac029805518f628dc028860b011a24dc3768611035e343c09941af98f6399451b408380a2020c51d8c7b146e340c038806f00e63af47329053144d04ce63d8a3700e201cc3188e43037e1cd44088d8e8107185c0288c7b146e024c519807100a601cc02a860b0d62023449b8a43147e1bb439984630c861bcc00e8cd7127a1d343f38809101e30945238a1f10e61e7c3ef83270f7901466808a470c6e01445158c7b146e19cc521867b1426198451d8083149e0e040498a3308c6130c038805300e6015409986130d6224dc51f86ed0e661bcc00e8811125224ac66b87df17ee22e449e82f9076e1d4450d81ab035e09f2099cc7b19aa28da041c381012628cc23184c31386020c4bc87f70b021bec5be89111272235c76a85db0eaa1d341db83b1047e0924122840f006606ac5c486231d6e2e9409989690fa1283e4d186a893731604662493798f628dc3678d12811f2e943104051942e014463d8a37148619cc4dc408d98f628dc36c8d1280a318dc63d8a37012628cc038806f00a601cc2318d01148e19ec3308a1300a224f475e905f1436023450f880f1ab61ac45cb408d947606640398071012628cc231873b18f628dc04686b11a22292c3678829147e1ccc379874d0c3e309449588b917f61f7a046cc7b1aa228da028c8731a02291c7f88c7b146e198433d863719b628ec509808f011a01c4037805100e63af482f8a1b033224dc1408a0f015613c405480f2a0bf0a2c50d505d8b0a1c047fb4e738cb639ca82dc38d07a541661b28496a0af19ec828505398f628dc439905312c2125a829c05120a6415627e80a4a0a731ec51b805120920adc052505189fa413e15b87a2a09b0bfc7eb504b83f207d40d94c45831e31124e0c9c11255412633087a2926f06640498a3308c6136c01980cd19b6236c0dc81b705023a041db823f02fe0d141bf8936a08f))) (q (ReplayFast.packedGroup 6 0x19e41af91b699e3470c0a59199058a459c77591a50d4e114c0048cf112e5470e8cc82c522ce181c80c852b00ea256403c83ef19a21dec6b74eeba3323bac8e0c7db1ee30b343544eeba33240647b88958858b47043df82ef05e20b147758062a383470c8cc91c123970d74471877f1269470678191c0a3932124471510ba21628fa8e3c78315454716167852ea387466463891c18d5a0b442984cf18ce633c28dfc77d221d46f64a389351216241c00588cf11ce1fac8ddcb6b2373336449b4f418492201437986b51e8146de48791b58ef62562475cb4f15da2d1c5448b1314d61c141c0803311d546ce5a88ac11692397454551b196be1e0458251afa33a46b65818789154d46763c1919ca35712dc25784f11e7d46a62408454a34f1cd403951a3a3462c123f4c7e916be2d6c3f88b569d573aac55451a5882e0d2c1b75171965e2cac5968ab516d629fa892d12522e2201456d51a395e212f458b4fcd96a62bc45ac8b171f9a2d2a4bfcb5d169e2bb45898b47126e0e0466c8cb0802300444bf51a196a61ad45ac519f95922b14568801d15a946763c08a94a337465c2955199859e440a8cbcd6d069601e2725ce4b153d4656561828f1551454688e9150a3270d241cf519196a21c145a45117a22e2b544038b2ea2ef2b9455b8b39166e2c2c8bb8a62a31f0f2420e8478a31b19bc501518b899e2c225b5c199170d2d8e5b18abf05122b5a5b1cb6316d546263f98b2ea30f2d6459a880916b946163c2877b16791fa63f48b5d0fd62d528c1cb5715b2203c5995181a24e2d7c5ab87f7166545fe3bf8b5ea2fb2d7c5ab87f915b145ee849913ca2f32bbc5a88b49162a2d5c536917715811ff65a28a8715d62af45348d1f16211fa63f487fca2ef02d47aa5173a2e645d63bb8783154945ce5ad877d154d45be1248ace98bf317c8b78b3ea2e31fac892516f96a21acc5ab516d95022cdc59c8ab7126e336472e516b95fa2abc5638af915fe2bec53c86f5206545a63e687cb22661bec89c5167846e08bc35451658eee1e045805115a22a2cfc3c28b02a2c72a7c54b8a9b15522a8c5498fd322b92d9e5b38aed1626130c598516196be2d4469f8b488127118c049515f92422f228aeca9f152e2a8400e8a92a2b703d407b8121015145665ad877b160541ee83d8a7ea2af30d43df515587960efc2575141a2822d7a8a9cb3916162cdc6598ae4a23b1ddc88e5151967a1dfc5ad4eb99d722d3a8a7cb390e0a2cda8a6c81f0be1452e1508792a2931dec57d514796ba1de45a05145833234fa897caef225e2d5a8a1cb0b166e007457251418efe2d0289fc77f167544f659f8787154d44ee5af8b150b022cca88fd11f161544e65958581161944de5a091358f0e2aa2899cb5916221604597513187022c3a726cb4b15a22cac5868a83168629943a18e4d1e0944be5af8b1516a22ccc5a48fd3003944b65888b59168a2d3489487051a8d44ae5ac8b451a7e2d32894cb4507022baa893d12716b21fb459751278fd6200c59a512596b21fbc56a51239626160459851218f7e1ee4176883aa23f1604594511d8ef22cfa88dcaf90ef22c0288ccb130ef22c2a88bc80510062b3288ac77f0f022be2889d113222a296c2638af6a22b12ec2608a60a2272c2457984d314b941c68388b5716b6202459951118e622c4a887c779153944365d1827ca2171dfc4714e1180c60fbc708510981f236dc0204f1d83060a740db4981905e3c744c05107832e1c2430f5105883a108c2fd51039ece35b429851018aaa3a9c3dc86cf18b6047409390ff9ece14c46b68496a1fb15dc262849ea1f713cc87350db86a2436a87ccbc110ed0aae32b82ab0492015221ecd4111ba1d3421e83b0a1ef18d43158665034543d625784b1073a02f46514efb82b6057477d50f38f0e2a3a878c2990f25344e689832280ab202c26c8055195143be332862ca1db08cc0d150eb8b6616c451550e98b3e30ea873c6631ffd43965368b571c022cca871c65d1249438660587bd21bf0bd462d439189c60e420b7c16f0681437624a8a07014942462f29090a1b714d424750918bbe123a338c6710e5642427bac7171ee9436616e8320a1af28cc31850d5873618d2869c47b0bf51ff63fe8b588487002448541f983f2090c0dd4ea982ae3aa2868cadb10162d62867c7730ed6082c13350cd873600ba865c00912b5375629a8dd4a193216401c4c9589ba196464a8f04a18f07740ed820704d54316031836d091d430e27b90670925325664a87928207166c08150c185ca176285fc427105242fc19f833b024a0ad4031820505aa364409d854f021142fe213820b00c63efc11282690d9207b285ec2b306760cf412f812500c51da63b48763042542ee67d8ff1024e109403150b98a5e14ac08283ef00c542de4198d7299ef15ec2638cf6a023157c80850b5902a31f2859cc5b0c06049c24c50b189f219fc6ae4f05901e3c1269fc7051a7e329a857c8291c653c161248f04a15b20d43d050ab8abe3eca854c72d0fbd0bae17582e900c5429e33180fea14b0bc4851c2ef00c542863de87b9213f0bc462d509d87be2e2a84dd09718d642661778562a12f204c7f44fed90563fb2809c3810b162b827bcc1fd202507e60fc8f78a12b0a440c88c7ea1271dfc7f7c783153901460288fee9fdb01447f64fe980a2) (q (ReplayFast.packedGroup 6 0x66491e528f86ca45ea946c78715414a2e303836324630bac9188062a51316b42d787df0e3e0022794cf2916be2cd44038adaa4eb1f243829274a50f2abc64d8a5aa50b43445ae91db96aa1fe456b50d1a3b643423f9c7f316ba2b5c3fd8b308fe74a143fa87f315994a1659a880d15b54a0e1c084bd1a8d4a0617f8a8ea1471efc1b090a2a4ff089c109527d85d248c293dc7cd24ea3314923523183ca48c293ccabf05fe2b5a0e1c1e50386084a928c1a324a11dc622284530ee149de5f5927595a622ac55d4f919d9e3e4490e8008a3471e2457f4fcda3463f326a1cd430f9149ce5858ae51682454c7e98b28a4e33f4c289526d903235ea935caa9153e34fc550499da4da2ebc4ce926b0f7220443ca882724df38346d8526d8f7e49ae4768783126949a63c388e2a4cf0d4431b867b0cf2233c481894708c6130c1c0819907621d263a488d6a4cb1fa42cc9070a03f0b1c03b901e859714c416586aca4c748643e4526195760bfc569525f85de1efa92ec2d30d59496e75e92598f12256292bcebd24ab1e0c51f5253902645426d9ccc50dea36ca928c44f08a618d2927c5bf22a139367268b4a992f066464b4e4d968a4914726524d96962a345788b1715862b6c5138a6ea4972d143f58b4a8387070c11c524980ee01e403a91a6a48f41f455e524595a20bfc55c48eb91d62d728b6cab7159e0bfc8b65177a2ee2cea296c1070b3614b291ecad315d22d0c5428b0f15760e04148923c92ff2afc56b82ff12fd45362cc914ca48701e4920c6a7243a1cda2dcc07f0b7148fe5a48b3f16ae2a2c56c8ac122631bec8194efd99ba3f5a653c8db19ae45c48988cb1194e3bf48948b109dfb335c46d8efd231606641c08a7a99171e0c5498aa3153e2a6c5508c8b179148f617f86148ffb2bac5888aa314d2132c3fe523b94e233945474d09a43a3e44684521f95d62cbc5888aa309861ff28c5cae916d629da8c1d117230539467288adf23162bca797d21f1691377e40d8dde874347d46c9845107410cbe1978f2f099a2b7a91cc6b50e9d3a6e74d8aa2a46f2fdc4a1523591ba3a02891d12316b948ce05184929f230fd47c8523184aa084a749ce9315a944c65a18ae91cb644c41d8522f9656144c571522d807e0af40eb522b961a332c53241f78eaa07dc3a64c97992e188a77ecaad156a2ac42318efca4530aec0785227955a31d455c4efd955a3bf455c5225816a29827dec1271f79459657d8aaf1a0e29e271ace35146145668b29158a2df45bc5405223833e02dc5115221956e1de455f521f8a822caa90ec6a704621ab2153c28f054e295290dc07b0e6d485e3bf8ab6a42b096419d5211967a46f63c38aa49ee32c545a48c7515dd0cbe52e84c914b10c5e5988a6b09a62c02161cf0306e2108c295426d8586108c197826d06963dc467891bd0c0e0d94909921100ba485400483171bf6485c2b95219a4321bec37a8b42a4332d143828b4ca42b08a48f75211972a46ba8dec2c3230a46f28f6d093225d46f61368f7119e20d2c19782c308460dd43429213237a44546fd82ef062e062c90a51bd972a4452136c32f0586108c3eb91bd23da181c330867b19a2422c13691faa37b0b0c211832f0fae0be431b91ed0c0e198433d8cd10aaa422c13691bca40b3d0c90284b2a3db0b0c2118373230b15548bd47d78ce619fc1b8432f8586108c8f6834b06923dc467891850c0e0d7c9088b950a9e0bbc753921500124864240832f241a1f5c22a5219a3da3dc467891850c0e0b0c9088b9505de485460e8cb7062d485e2cb8d62a42b08bc1148212a42748346b15211a30a47b41b291aea41f14cc08f8572a30b0b0c8fe911a9ee30d2c356916716de0b44299814b1ee1446e8c2911aa41b0c4c2d68008a4172adc1478a9ca41311540045207961e160459652058b4e328a678c14b19e147b616191ed240715548b947ff8ffe2ccc5ad880d15b1480658a8aa715821cc453651ff817e12c28fec55522a109b6186831304da47ba8fcc7110d511ffe3ff8ad7100e2cc23ffc7ff10022b328fac5a9095d47b61618c49189a181c33a91ed23f247d28fdd16703d21aa435683f50e6d47e62a791aea3eb47d462451f7828e328a8fad1af172a0bbc753832f90760cbc8f751bb96ba2d3c5448b4716aa46ec55f51f395761ad455e51f1972a0bbc75351ed8586312462686750cfa181c8f651ef859a0b0410951ed86260c3413691af172a0bbc166821298732aa45518a9f152630e454b51eb8a461a9c2298736a38b471458051e9905230628f2d1e523ce2cbc3fc8acca3cf1fdc3fd8ad4a3cb2cd45ac880f15b5478e73b8a5aa3c32c148efc789155147765aa87f71661476e3fa87f115a947662a88062a2fb052c2d38071001208dc31a5125a24a45f261cc3811871475e57e8b05126e2bea8ead15d1545474e5a88aef162a2d2400e8b56a3a308dc3ee51cf8efa47363bd8a94a38b1e2455251c3902e30628e0cb3116aa203c56b519995fe2bdc4078ac6992b0ab464a506fa33241bc5aa880515ad466656c8b5b10162d5a7b8c45300113ca67948b330ff62b62794c7ef0fda2b32775c8331e5133c603e81431ada14ca162c8291b890b0e8cc82c522ce0b0c67883651dd601e44b986730cc21cdc7b84eeba3824712161cec705de0bc41618063082e1ab2678c2c519e2) (ReplayFast.packedGroup 6 0x329c2c0896724f511567268b1716122b7c5648a5d194e118c0ae8d26879344cc90f43bf8ece181c1d08373133a108c1368c97172a156c2a782ef1d4e20ec9188455077e0f241af8eeb0ade12fc1af876888ab46941b7848112820d242b7853308aa041c00444bf88aa149c25f476980ea46d46b747678ce6181c1d08373133a108c33a91a506de0d24299811f020e018c64b82ef1d4e1d9c3b08d250ed1325e1d091588d0f29e40cc8aae87471e0c55043a1933a46141b983a304da4a843f286f11f1a26742a5848706a218dc33d867906ca0e844a3800b12b6240c473891b119e130c2318381192d0e8e9508373133a108c1d18f231e86152c8c4855504da1a1c8e591ec8d0f422c343901e87474a844ce854b2312422c2438373084609b431b867906ca120477584bf0a4e041c39c80770ade0e8c22a82430b8e246c865921924e2240a8c4d2a1133a19cc8c250398e222dba80fd08b1dd725040f4852707ea407c16a4bff95b22d245a88bff158134960f292088e7300bc01584b48aa30d2c4a044bfa32e14ca1b9c99d084612fc39c837307971984336837486e7267421184bf0e721dc41e5852504da15446ef85ad0b5e3bac1ba83730d0a3492775c5510b5a16bc136899d079612fc6ef84230e721dc429286070cf63344692c009236e34926a6cb2d101e2b4a692c57323060174092812b253515464ce8423097e1ce43b883cb04da1784692837506e61a142a84d25897e0f2c4ce84230e721dc42f0826d0c0e19ec2a88cd08bc3460460891e48aa31f9c291854f0aa2165c2f09293224a018c920856f23111dc6339867f06e91ce61e587e7097e2674211826d090e12342aa854b0ee21ce42d485ab1e5246043eb90391c3d1dc63f386610cda199c1b8899523011ce64ce854b0aaa422c2ab84bf07961f9c292842304da1ce43b89183208a384c7e682eb03fe0cfa3b8d2890fad1ce64ce854b0aaa422c1e587e7097e148c1368f29230216e41318771231e16f4775813f0e720cfc475c2030d590f2e25f899d0a4a09b469285a70b56353447583cb077e19e42598ca3236e4452475cd4d1a4a16ac2d385a9097e23ac4ce85250a4615d4211826d06ea0dbc3308009248246748dbc683172946c657b91e315b944ae5438b45157a0664895519d8cf619848d8863724c6259c66b919d2365353669285a90b2a26742438d4d06ba49ba6a6c99d0aaa34946a6917a9fab44fc5ab4fcd85d60b526a6c5a7097e19841b2889f00ee4a5a692c4bf133a34946a68b9510223faa7a9cfd5153d391e28983811ea535368d788eb1a4a45ec13684bf1bbe19841b2891b0016256c93388e69a4b23ac25f899d084634942a785550b7235341ba86850cda47ac7234d719ae22a543c28a9c982320a46084e478c6e37ec6d8d13722da1e148b54d4d933a34942aa88eb097e19842ba86790c6e153c5ca85b923d63f34728867b0082156c1a882ef1bf63a9c0548d4d0f2a1e5c07a8e4d194e259c9314d2591d612fc4ce842304da349472385b91b620dd42b9866d00ba47ac0f68fbe9b63391c2dc899d0846349479188eb097e46dc6d89295231936c6723899d21161a1c6d8523d867e1e5c19c51b79c8e26748458db106ba349447586371bfe46dc897877f24e62cda8dbc99d0a4607a43554e479a4a26742a591149a4b23ac25f899d0a4615d421186610cf234946ff85b90d4e46dc723836ea36f0d946d84d25897e19e433088eb133a148c2ba842304da152c2a885970b360dbc9208d250011462612a833f034a080c11c4d258cf64a2c91e48eb933a12fc33984230cfe46141ba468783d22e1225fc4bf04da267429292a3172a23ac8db4507846208b431a44bf8a0e2674951854f0ab62e548db8525084609b425f87e71a4a1a1c4ca8c110fe526562d685af21520022343c7e70d0e46245988b55101e2b5c12f8994a3133b048c385ad0b5e1a0c0044995986a0cfc4ca833a9d831fc48c44d258fce47c44ce4bad90122b5225fd2a12236141c4ce92a30a9e2e54950929f236e0d242ba853504da0d44303835f175a16b42d78009097e1cb485486350f6a08b493f44bf897e34945988b0116262d1c5aa805915d934963bd8aff15fa2b7457b8af301262bea5d6d1b706be267495192a10a0e4a7c1a4826d0a9e2e5429282ef0d063a9c94a883b21ee1a2c8b187891b11141e136899d0a4a4a8c5ca91b70a0e23ae94c868385de2eb2283c683133a4a8c2a7855b172a4a8494f91b7084609b428387e70fe630d4131833f0ee23b02341c99d2546153c5ca91b70b5a16bc409918f00121c7c69245078c6e141c1ba86690d06451c60e91cf237a45b2283c4bf06a218dc1af86770cbe30742838f63008202a415d91cf01f223aa951d159254326742aa91b706ca454294fd1b7133a2e1494f81e9172a456294fd1b7133a2e14948c1e9211546de4ce91730aaa46da4cec99d06964a4494ecbb70f7d4a6e40e833f134a1f7a94cc5a70b56002294bc5ab240b1394902529588a61cd2949c5970b3600228cfd19f15a54a464ce928f235d391e33d8e469e5f1dfc5724e47869246348d8926312ce25ac48c91150c6e335c8b8835106be39446538b451c8e2bec7978ce2a47b18dc1af866106c615bc7e681a500c649ec90c81e512ce25a411c8cd71a8208ec8e991c70e9e1ad45a18a851576))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0298ccacf101e2ca298bca91101e2a6a98acb0b0f0e2a5a989ca9d0d662a82988ca9d14e2360c548530f96fa24e43aa530d95ba1e245494e8b90523a2a985cb0515ee1fec56353098f0e1e1454a53078522337a8afcaa315362a4c8ea915f15414c1614582a314a926864d08fd6a60714bc295887323554c065ab86fb16bd4bfe59d86fb1681486e03e921aa5fb109c37752ab805e01e495552fba4321bcc5a952f98a9613d42474f579eae187297bccd70a262bca97accdd050543fe6bb80b5052e43fc48252f3897a132c52d489b8702226a978c15d01b14bbe7258aa8a29f453c5a052ed95fa1c145824d7f8aaa35fa975c80b101a2cba5d6cbad15994abe37192aea5d30a2c55252e7816a0a5c1404bc1978224e2972cac725c71e2454852e1961e2e6c53352df965a057453352dd961a1bcc588411d823a018a96dcaaf25b31e2454752d788a211341a78078a5ab01f403d8732a5a7208c7f14e83830e3a0a968c55721163d7474182010d5126f61fa89bca59f04f40a380f69ee73dcc47152c7861e0c4451f4605a58e06943029172a59b281c24b80a30a19181636c88130c094b1e0d292c722a14aa61fa92a8a4cf0a445cc4a399472499c51052cb8012238a963d097172a1b841778cb6a36b16a48da92c6a3ef2b645998ac1162a4b2453651b5a58a46d47758f8d0e3e47da963c5a9258a3bac7c6871f182216a40a38143258e14ca964c15d1f5d4b1e8da8c709f230fdc7c852c58b521f72961c315258300244ac52bda57a4ace95987b8834b069495fd1bd237e2cf28dec779237923264648936a57b2dec2ad8b930f794aee249848f1d9a440a95cc4dd09ae2bda95bc83b0f714ad654d84dd14a54ace2ac90a50f754ac61808e16a55f15643dc52ad96f61efa39bc6d70122094c83a86ad089a1cda955c47d07a54aa64de920ea54f2af41478aa2a54b0bfc56052a38efe2c52950cb5f253f1e0c55450ff91720a0a6b4c55518d640ac3dc896f1ad2047487f529b8012246a94bc2eb06120cfa945d0a50f7d4a265ca8523128149fe247849709ce3b3293cc555091d49ce3c28afaa4d712e42475267811602145148381076d493601a83b885630ac40b58342a43f0fdc4de48f191e2487a069c09f01a548c638583850c3948a6184830b1add487e5b9846702aa1762907d08b2171482604380890645481e92287cca3e311cc21451ed8412099a8f5c2ff155d478e0cc8ac0a3b702ac06951d9804e009431051cb87de10a24cec4f3133946de0ad85dca2b320ac3e04fc1827604640b64c19891e125c27d8ecc834b45648b981a50fce30643f98fc121a2476a8c7cb950f7d34465a68b2d1cb61d32660c3bf0e9925fe14d8a5290eb166c29741a5a2e6069462d82f10ab604148db86cf0d6218dc688867d1d4e48648c78b5515da2d3c43a89811662118c3a6893b127224bc5f5869719821f2a43ac83b10ea25fa8c7d2190efa472c5508965231e14c28e5d1cb24c534468b981a518b604148db86cf24321b9437186b10c6e476468851bb926225a2688cb47169e2a245aa8abf23762dac17c918912463f344978d10a3b3473c3be901f153e29c45478575033249aa8e5c5750a5d46de8b986d903493f0636c854f1f8110e62188439127a335c65851b5896e0f042584ec390ba3b0a47ad01f21163c02204ca93051e2ab20dac1b511ea1022778c099143d11a60cb8ef088130ed41db840908d1047e301811ea33b1f343e492470df649128c7c3dd125e1a528c4d27916b9407e845852e8ee31dc45bc4eeb8b5a34da60ecaef07022c523b0c2cf07e214ca0d2c26d22e6069430986050ec23e844cc8b951d8e0bc403183ef2485266610691fb1dd63b1a3b0c6770ec2283a302d1f10f71069660e917304da184c4cc81a5030e2e543dc91210f7e0bc40318605121d06964cc917304da184c60e856f0d16407c8908b95041a3a9c41d81a5121d407e2a787bf05de06224ccd17304da184c60e901f030e2e543dc91210f7e0bc403189990c0b34941f585e90c0906961c581a506160c240044c1d983a45665ae91398efa2aa260ed173183a19dc31b9159168e2d3c5448ad7154a0a9455f9031833240c472e4c6797d6319c89c8937240d456633b901fa2e609b43098189041a1efc2aa91ce834b062410389a30742041c0d24fa187ee0d3c3538e4d88a249026d8c2350e6d349e0c386129a4b14bc295810507d6018a66ad08b1f8906960d2823900110e2e1c580788743268c1d08188994f3efc2b94c978a9a4762638c873096d30460048ca31f412e3e1fa87130d4d26762a5848e849f21a4452824e8ee30fc403c476987e200222f0c06119a9120610682f68743083416a426d823e09b44ce8423079619848c243738012041c299426d933a4a8c2aa83c8823f0dcc136876909022e3c1d0899d0846047c1ba84810ee21da42a785e118221a146388b950c6e25046d847698742047c88a4767808248a225fca7b161a3394558411f87420dcc4ce842304da047c24086791bbe1f848d28811241d12061d083c888ab1dec57f43c9a39e47121dfcaf708c62b7208fc7670c0e0e841b9899d084614d41a88637077e19ec33c8cd1008246941a48533023e041c0318941235e153c60882ef0bc205c475387950f2e46ac7fe8e5122c639341e48455249a12043c48af68903) (q (ReplayFast.packedGroup 6 0xfa68d783e90d9e42948fd87bea7b73dec4a04c9199221f2a6e3c8331b8d4f665a092ff12b92fa65f48d70a7af0c3440e82ed0b9a15649ead0bd0f6d4f4e1fa8530a7a30ad428453cf8d0e34fa9e6cebd27971e249604be997d247a48d753c9856a3bb29e3cb3716762d04540864522d91f4690c87d0a78b3ca43e4523fa47e2d7a9e0c05f27814f0e5ab8aef272e2d429e0c05d0dd94efe2a08d1ca77b09246d953bba5f6490e4908cc687d31b441f7924107d2490a6dec6791b794ede309826d0c192fa65f48af327631e2454b53a3a4da206477592f721954e869c38f8f271e432a0f1c1e31d0947ee5ca81e9128247ec7bdc52705a936b63218f7a97d336b45f493398f122a7a2e7d3871f1e4e3c2e343b38a6a0c7c19182d70b9e0ecc3df4be99ae22fa44cc91ae9d872374761886c93331bc499c93a927422d6490c86cf13314e869d493390de217f437986fb21764dc44ccc9990d4e1aa48d281e9172d2fa66d68be925c54d1693688191dd64e349d1840ea31f4e1c7c7938f081d266636793a90cf24d3c305835f06d22664852918e97d32fa44b38d71268a2a6c9d087e727624ea48c1926d276d4e869d08b3527524ed63c18b32a7434e843e553b19e524ce48f253ad8f062d7a9a2cd71275a4d129d2c2fb04820c8a9a2d3b117d2259c99d8aa90b024a043e84f3b88c63cea816c58120593cee7a7875497d336b49718dad1ae24ed49d293b115521cec66d8be914e22a3c148819918fd2fa64268a9b0b02419454986790976127c1bb8e9f01564d1415b803b0a0a2f1c79d83d917d20da403e847ca7730e0c30e4e0187023802864d0c901ad4ede77592f725354ed66d68d7127622a8c99c8781154d4ece3398edea7631e246d653a5a75a35c29cecaa324da20647758ebd25ef16bc958c3150fc136b66b88afb152a4e9497b896725621bec58293a91b594ac656393a515ee4e749d68b048e97203c14f815d0bb61d2c192832305b20b6c18192b0a73b16049ce52f79ae22bec9d68b0519b62b1c54a92f7275f29e414e8aaf0d0e31fa97bcd7115f64e949d68b0525ee2b7457b8581109a4e2c52d911319962aba9d6d3a9235d4eae3a788c706494ea640893a79d4e4abe95790a4a74b2bfc99c91aea74716bc3f0415982b2175a9d0c2ff15692fee25d8bfb1e4a128a9cfc2ff051244329ced053155d4e6e57c93998f122a729cbc6f308c600743218d0aa72b09043a75393a71e4e1c965539186260c54965538f80f616bc9c48074a71b0c4c18a840ea7171414827c685209d4e261fb8372a70f1ca40f58077270b0fdc35752c386264b0a9c1c5e125f925be4128fe90ab2156c852896f0f75488e1448cdb109a32247eb827f2446127a3d2c4ff0cf21e92951d2a316154e0690b8ac0a6ff140c7fe41db83be076c11381a6a6fb02d46ce537b9e0a294a9bcc967109a3a7a9bbca7525f62aaa9bac6391b0624846724e6792020d447335373906a25426c6c2b31b194dc65a086cf16a54dbe5f69350a6db190c289536b962e1fac58845ef856617bc7ce5369856a1e7a6e5ccd30e611db641982b304ca37bc2de814b1b95072e3b981cb0ed9292e1878a4a98670ad42828c32a6cf29bc6658ac2a6cb0c3c40c871f0fbd4d8e0048902a6c30adc6c7535f8de62bf29aec785156d4ce6412867326714c96412868126494d6e210847ca6b3385c2ed51698f8645a26f9c6b31be517fe26d85fe8667209c1994efb810e3bea64ac80919291ede3db8dfaa03719d480d53578dae25029aac63d0a2545f61cd917ca5f719145b550bb8e764bea631c0512175314e8808c52845f1c849628991110a1f742d9822e930320bc4c08c6318694aae3428505265508be038863500e608bc357916708363d22886c27f017202dc88645ef906e17ba93dc7c324f5457e30b915e93430a244d0489b8986226a909c0172555442e18a92128bff203c2ff433389ea0cca02cc4cf00b130662aa8c18849f02241275031853a40c2884c00922153bee0078efa80ab195c02a50bf9dda44223dbc7b7217d39ce3fb8e72a6a706644d44f7380123dca859c7b721652fee2698bfa81071fb40414d018a6e340272bcc531cad4d4625e8c74a5a7169496952fb8c2e4bea994c4e11b8548360a5920ca177084485d507f884e41fa844c4c321114bae18c9328975b4bac5d6432f8f1a0cba79ac07f1e6909ce41782729f9f0d2c7e74051842201420cdcb8910822dcc0cd883ea69f1b3c306534d8b0605542eb419b8dfe066c30f47098e124d2e0cf861ea69316046d04f9785f23e5a5c7c6c7171d4d1e9398b36a68b2a6c5298a8f016a3a7a915d22b15714d0e20d86eaa68345ac582533f8f122a8a99ec7751bda11e299dca9b15221fec5545317a62e2a8a99cd2af0db223ea6d7cdaf15e531c63ee87e11dd61c7c6384da58c1636941a75337a66e192c3218a86a66f2bac3228a76a5ef1bec32192f6a66b108c3055333903a1e7a998c50326554cbe3c18a52a65b469476d532b856e1e92994d31f0526294a993c6b10e994c9615b879e99e34b543f2814319e214bc29985e108321bb43055323824a0532990c2b71dd91e9e41a85030f4d420e1bb845707a117be13281df210606341a1820f0bdd4c7e144828d14ad31c62768c110286051c6388532a63b2ccc3bf8b289b33366457c531b8c96) (ReplayFast.packedGroup 6 0x4d1c2d493a926061784678900927de31749c78c10a7df2fa49a385a927524c0c2f093ee98bb3e3c1678c5ca0134ea49c393ee99e32fa49a385a9275219ec6cc83e9007e33c4804807f034e431c3cc92c5089a11448d550098b5230441898d930fc228cc115900899e301f49c78cf0947b2d245458ac1033245824d7c9af13f228f45c553f1934e27c451a8b8aa7df4fb40c4860d023e2e5a9f6c4270dd94fa601793e5805612da9ddc38d0e714d1e8d7809123d235c29a0c07d00f6041c03a837303da10647e6533790521edc2e65313833229d294cc6811b3106be5a48aa715b22a2c0d78ac0a4e7107c3ba876b0456099a048c091240f25bc8d74d9b9c1a02fc6cd51aba35614ca8dccb49166629b456c8ac116a2057414991b8a3f72a7c8f7c783169146e617f88c8a31749d4903516b81420362267c4cf15ba134c52c44cf899e136c52d43e9895e12c443983e8a28b294c3c18a6ca0f72b04819c783151d400e1ec83d7083a11f27e8c6851b330adc0d84ccf999e2b4a6cacefb0bb5340e51590c6938b4cdc5a28a830cb62b9a0edc2ff1921070e2998d030a5d024604891ae814f109c5cb409183b6479405381c3198202444e2934081232fa4276934709e212e404885750fa225ac48c8c8d1fa2333c3c28af715fe296c1df815d04f1333e59692df1cb6176a646cacf16522cec59c8a6315ca0574231827881232fa427684f109724c0c29a8559191a42941bb8090998336545824c8d9b3248644ba8fd124e6333c30e8c8d19813f463c28ac69983330417f8ea69b334d745574cc1965a4b7c72d85dc92eb486459b8acf16762adc57282ff0c863302048c4f109da00fc8d584b7017e01ec0a382d512ea02440d38fd08387076c0538be9038636642ba85ab017e12cc1bb900298f748643e8896712d2335c6a08c7b15a240cc5a15003a3ca47843e8896712d625b466b891910aa400c57d8af911862bfa801d2190f0a2cdc4d389f1159e2ca459d8a9d14c61874269874a9b3312c46cc8f3f017e14cc297807d1a053a9e8dc8cb099832cdc59c90031961070e05381db23ca2fa40e18afb158e2be457f8b0515fa4bb43598639155e45ac17f82b723ae06c44b486851a8233020e1c1db014e070c7535033968a2a0c3598d829feb2d0c8198a849ed712bc1c68e0c9ed30a241488a709d4f47944e2c785278d15be66d89670f95070e8f281db014e36542b781c284a71efc21490a483ab4c4c55141d1851209fa0e4cab715761acc55e41c3a4322fa415b81b10d0a18dc02d8e0d038615d42d592990fa225944b4892f1a8207443588d810f62271468880a91ed20f7434b80f90a6207840ea81c9059e08e20e8c2b7253a156c5ca8525015205c4341825323de074407c4d958f0a2d024e2d2190fa225944b4892f1a821a5468841c39c1a12bc25893dd069a0e5c05e8ca30ab22e5485287b10a66094c16781c29333061c30742798bb609e46d049498066242e0508d668fa31f4492287d11b424982053c1db23ca2fa40538afb132e278457b8ac7152a2bfc582895925da2abc17f82890f9632444b4896b12da1a1c6a0891910aa19ec8fd93e127c612e427884ed26061ac452d83bf0aea1d2c3a640a797d2076c7b5899909e213b405389c50b5605cc48592991292316c2ad8ff4929315d48f2929d0a6a2e54292868305f2477c3e8907b12d64cdc48c8b2b168a338c573490b920e23b44a3800b119e242c4a488e70c8a40c24e2c4ed260615648528ea70f2a39948cb836f0a660d248d549999ed62fa40ed91e51c1a4f942ba85a72532266429a8b950a4a1a0c6ca82f9057227143d1863723be41ee3e8896712d6335c48c917125b245149f68ce323162b9a6cacbe923ca076c7b593e50aea169c4cc855b18b6383483d86791b29266670685fd253a1ac462d81050a6235b41a68e65096618dc05593e916962b6c5ac8ac3151a4dc44cc93baa7d7248497d53e9a4324fa48a293eb27db2d145518a8720622d328a2cad114ea451456953eba0a60bfc4b3896919b6350413f8cc7051229c29f4cabb15562af49de8a72a0f73dac0208be91c1a4f9494c857503b6479429a85590ab62e54852852501523d8c0f282d5217e03cc17c828701564fa45978b3517762ad483d8c90a7d34fa43e88b4b15b62d645618a8d15e2266499b827f1efa350445a53e992ce25ac66d891904fe2af46718aaca53b4a743df93e787d642929f2ce0d095e12c46cc8349069a02f4732852b0a6615642ad90a51b7205c47538797217d3dae5f4867b23f613c427680a71ed64f8498185ab02e64f8c62d8ff585e23fd29f1c60b0f7e0d8c85253e18ab62e5462d93df830e18328fdc67b1b6e1e7470682b7014e36642d58173017e12cc1a4860b18b61ecc3d88ff49b3312bc258834d07d33cfc29941db97d20fa48fd8afb158e2be457f8d99160a1bec9ef81db14f240cc55753dd895e21cc29551fb8f0247ea91fc22b03b90bde10882f686eb10941ba51fb87d24f7491f92bd267e477c8fd8947119e252447388e31f6e40ca9efd2bd09e24a229eec3e917d24f740ed93de9b6313b439bc6850f39076e95e8be907d24a243ca879909da00fc0ed8975031a017436b89410e6e41d41fa8db103b94f769ee93df8f0a2cfa9eec4f100b64a2670691fb87ee47ec5bd87b11e9947ee7c892891a45))) (q (ReplayFast.packedGroup 6 0x47945f4807500f615d439a82350c5a0ddc1c7834d0346394476793e10a6a1564852835703c20d6458b8b3516b2395457843599ca249ec9cd896712ca236c426892f0a9e0d6437a8bc486b30d6457e454f893e2c421e5cbe904664e0c1e593f7257a16f43ca928887972fa411993832492469c2a785bd219a45f428383cb0d060b545ca93db21490f2e5f485250a524a741a784250795153e413854f1976429416493db87d614c29c1c02d26820e2c413854f069a2edc65d53418b7a43341c55293a52600b2943c22b044e18b22f1c5e30bd21e728ddc22d046218b280ccbe90466113c229862b00fe46326fbcaa31bd71e1c59d4ca7a7b62bfa616d28715e51b363c48b048a5b07a436686a8846714b41194bbf9d222d023b0c76116052d366fb852e8ec32ccc25d8b148ab72b3455a8fd7153508ce903823286d30ad44e942d18dea15ca119c36904661d8403c423386d20b3c5f48369177e0b445a685330a5e10641fd834d0466507a168cbe90cc2156c1b48c2d020e0b44a12901927062e12616cbe90ab614cc1fb807528492efe1b48be900e233c411a810717d214cc1a6924880e30e2c0388bbf0c59156e1b4855b17d12d3611b8734939f1bd435985738d2a46ec3e5455b8ae60b3c29785330ab6273c924834d283e08dc119c2330c69273e1668e8b139e41d403a8f6c8ae700b465382cf0ab614cc4e7834d04690da61b48be90cce15cc38c94350c5525be89d8b33162a2b645609029093d15ce2b9883312de2fa43338c2d005a329c2f09341071600241c7825d0e36072a2b9c96f17d2199c616802d194e2d341a683730a661c6c082862d0ae6089c213841f0edd00b6016802f0c61329e295852f020e0e2c1a6802e985b50bc38786cb13ce04146164b4d92de17845f486670c6218ac38d8a3303da041c4a7cdf705a90d665968b4d06b22ce21b4cbe906d250ec6f5894f194e50cca165079872641e2a16cbe9249230dc5bac39916e9329e03f85e10cc250b49f6860b084607b4653542d8e46390c1cc89e6929f253c5f48369287637ac2f093ed222a19843058235069249224a7cdeb17d20da4a1d8cf1287a4e0c4a7942ca87b1984a178f5d020a3efc3518532a8774cdca14c82917dd37ae5f48deb285150e656f8ae315d61d0c574542986d22fa4295852f020e50a48d392491ede34941a682351b8219840c586e724f950a6297810706d23dbca148be8a86f4bac0ed49a184922682a1ac399005d50ce6f4902d270537ae6f5924900fe01f43b4852aa8631e1c5a0542f99e2253ca13c009284d50b60049424a8570e3c92442358c6218ac11a87349b8319bc6e05429a0325092a13c02f21ae279aa12c9e70e4a4dfaa11c781147d507e39a918ca7b71bd457e4e9d9d3a2cd28d5ca9b0f0e2ca2816c559214a2e542ad8b7b03d24f6a43cc58110f10da61b48d7090f321e4816435986b22ba24e7cb7b1a450e2e3188a330c550da65f4866106d24fa486686310c5646ac83581a1089a0fdc39a436997d219841b48839139e01fca0e838b17d22ff428493610345273e5f4866106d220e43cf941f1d320ae41b4883917d2507c33094230bc2273c9f68f7b0c15273e678937f00ee0e3c1af89cea8472fa4330852f020e4dfc0d0852b0c620d3403b541f97d219845fe850926c2507c73253e3a032466a1b4cbe90cc20da4a0e807f27c6068aa10c44d089218aaa0ec62d08a218c29f1d3e10a5e14ac08283f5232e4fd21b4cbe90cc24f8ca1083690cc250745ca93031ef70d7c9244369a57a1b3c9a783690f6a268c7bd86aca8434f84a0ec3690a5e041462d919b0c150da63678ec70c160da485253e397d21984a0e93e317d219845ca9303283f464c835532d8d9e4d3c996860aa83b2fa433093e127c7506c69286e527c5506e1cf802d0c61506618a8313271a3f7c00492cb0b8e28fc839800b0d7a20149ba5417889a358aa0ac31506260be475e938d1fbe00242e38a3f20e6002c16e8249033220144d05413888617e2a08c8310d024cc2a07c03b056e456aa06c38d005d502e3228cc6a56744945a48b5f16ae2b645458ac116a24acc66c92faa55f2d2c5ac8adb15862aa454682dd049206644d041af96922d7c5ab8ac1035e2a2c98088b50c8a06645d2861e97d335c45f492af235d50263c18a9e85ef4f0417b438ba8120e2a957c54f255d50261af8078a637066437d8c90980f301c98d8ae4a51b4a3459c45ef90621a042f79331007d4c6e98d8b36a75f4ebc54a54079d7a41cc20780090b8e501c7ef52c1a5961e14960484990924b2aa03d031120d5016107818ca80702d452b5401952e1e0c58a53ff8d022f629bfca3f0f024b0290ac2b3242905ae15a816b26fd4ff60f48f5d0d594fee281805b27f31a243ce53f7904e4af2957c827255e1ef29fad3030c16106c03153f380c2106c5cb53efa4321f2a296c52d235d4d1e3218ea6a6071844107860aa567486447b4875820e21d28facb1516922bbc5368a8b144e2b02678c07518e301ec03e938898bb0adc6db452d904e153c65d92b30b9a0bc48528421176217dc2f8852d0a0605b25f4cbe9268e16a462e84ed23ea0e349f44c5d97d24d1c2d48f7718ba20648da8c710f3931765f4934719e2317488a500980fa2e7c9c792d499e316a44088d5f257a1f8497b8a47177e11348d54c5d97d2) (q (ReplayFast.packedGroup 6 0x3e3a5f8c0531032206c5f85019959e3f963c38a909fc72484a054f8f9e324e1c75e8f778b5a1c9c9544f7382e204847b1c12509253c6603e938e9c271dfc59b4ddf8012002a608ca930f0e2b92519c0530b9f20448bd425b9a0628cc91f40539c26380439b825b00a605bc97b92bd270e30446ef87e10fbe3e3c8c785cf23064a6c2ba85a90de223a49b1800902ba136c865800b0c86118c78c89150bb530460299387257a4bdc7098e010e6e096c0b782f91ec61f7437887271fbe171c47493630012304475e895b0016190c39888b5174a144a7b1c5750b5216b42cc920d271a3f7c2e388e921964d8c94d91830016131c0ae838108c63854775cd170bb5384e12d805302de4bdc95e93871b5618dc7098ddf0fc21f7c7c7918f0b9e460c2d486f1253641cc0048ebd2742002c1248787272623b49b18eb78702118c9874e1380a64af412d816f1c261f7439394149c2716b4a0a4dab8f3a1e7c2e8c4fd0571096e029816f1ad23bac8588dab0e2217443ef85af0b320be470986811aba1e7c0e584fd050e096c4748a3f2196103c94d8ebd1fbe057405a880718f1384e02987110fbe0be42e885af1b5642c4775816f24da4e8c9a28fdf26c6171c8398381011f06643258ebd1fae023c45a4e0f9e061aba029c0530b5a1f84a0b87dc9c0313f402d4d1592423df2029c16f00a6345439987dd0fbe4b142ba85af0012432c4838e0109fa016c6dc94149c033f7c2e3800900161bcc0b788e9197602d47aa890309f223b43ce86852831373e3c392ca9b5746d462a4d159ad21cec02992f7147e1e0c9ce4c7984fe31e486c405380a635ec68a40538a964be42cc80529a2b35e411b87e10b52345427e8dab1b73001c93c4dab89fa1e7402d8dab1d3245ea6d5c3a50d12047c24785231c7e01da68accbb1a2a13e4476879d0dce09b486e4d15846e08c43f085a9074a32ec3f085a91a292fc63c18bf09a2b15d468a80771c7e0d942948523092e35665c882d4997715543de80071c1d1cde27c873697e3457c54f416f903a05bc5f88c378b5a220a5f8c81d02de3f849eb8c37001228fc01686610efe4b2a476c67917e10d06373826c82df05bc2d68f7682df23b461b881d02de38cc52580090b8e28fc7e3800b12b60d0446782b312a235649998f9b1ee613e431b929b26c6200c23190411a16144a1a0cfdf208a23a40048fc712b602d40058645052e066414088b5174a0d0465d8c3d26c532ee33c884898d3131c3228e00868300247e3895b103a1e7427c830d0fbe4d8c378851282df23b461b9045103a05bc1598d591f36139427c8341001223a42e387331fbe432c9b1800b120e1f7405a85751ea90d06159881d061e485412c87e10682048c709416f91da30dc822881d18d20c3c03b8ddf0fc21f7c2ba85a9045632ec1d2816f27ae34541b28e649a2b45e48bb8cc10f0e457a660c787153d05be3448e3f023e148c24b848f1f7a1e6c0b74cbba08a0d7427c90dc98d341cc00488e90b8e1ccc7ef800b120e4bec3ef8199052e3452476cc37208a207477590b126ca371c839800926c623a4017920512b6132c2cd85c7070223b261ec38103320a5c05a89c11f4d23b64a388ed03323ddc2ba8dc88b37199c2cd4c37903a16bc7f14bb78e4a3f925d5c39f07150dbe5d58e65031201841b74b95904e1e725a6d421069a0e2a2f0c6b10c16317a078cbe9031603c42d7831525ee3ddc6d48ddf1022041c18a85af00f614bc5a685e11b4d166e38b908c81e303c40c58be9103a0c349eb8f77215216b49bf40f18316166c5f480f10cc216b496083132152204488a494f83423992078c18b0b3616b45f480f1102217aea1385e7862642a2078c25d0316166c2d48b95018616b45f494270e5a0c4c03b862b0fbe0d3431691bb034201042f580f10bcd17ae4a7853081e304146dc85eb1ec603c25cac18b0b3616b45f4942712df1cb46d580768b37166c5f4866104ba2fa40c5876d2582062c5f4872b00f22dd46af8c368edb0c4c75b40f18f3203c22f5c1051b7205c407945e78a1235522cdc18b17d21536016850700e23adc00445078e560e64315425d83162fa440d85991bbe220c961825d0cc21e149c8425d8316377c5f485991036220c18994268467336c0e8418b97d20d640c5825d00f608cc2cd85ab0cce1db403a88330cce068c318838f00060cfe9e8879e84bb0d645f4818b0cce20cc11983cb26824a4c38d825d187a373c2f59296831708cc0c58be902960d64a1d91ae83170d640c58e8b235d062e1ac823317d2062ca1d8309234e4a54227918d0795062e5f4854d0cc21b9c13683590466062c9248b750012141c86685bc83172fa42a6866f0cc2062c37383590466165c8d3927d2492325c1ac8be90466165c8d38309106a153433086e704da317c31b85750a0e0d34298810500c610a42f582c9067e37dc89e823b251a44dc3f58db28a0f0c24283834f0a520fac7e6454d97d208cc1e58071234e4a1c1c58359005e4d041a688350a9a0cfc2f3879c8a9b0d64175854d176d1d863b0896e8ab34a9456c4359a40e0d622a7caa7209a2b621e5c44f08a618aa1accbe9235e40641198575079601ec2cd85ab020e052c03a91e5172a1cd42a7918d0cc219b41bb834d1d9e1564852835703c20d646604b95a05a31a22a7d1af046640641e585ab0b36) (ReplayFast.packedGroup 6 0x45ca049c0730b5216b41d281430126148c71f80070aaa49942cc8529920e002c48d895b1206239c49a86b5272d024e00391730286166470585a900e6001c294835106ca241c005891b12b6243c481809311cd14a624b848f0a1a028c5a685be8287001c8fe814282cb2eb48e04143800e14a40b287d5028645443edcf510f79050e003852902864542294c5ad06264e443bc908082cb001c8a887df02ca440c08287e7000e01cc2d485990b7e428c35891bf06e72bb45898b4f16622d549cb8b4682cb001c0a18165223a42020b2c0070286166441e85a900e616b41d28077069e14a41f58fcd03ca4b34031414380e616a42d683a50b32001c45d92790a1a16fc0518115069e14a41f5868300c501ce0b281430e4216a43b692a9173e01ca0a1c1650b52280c1b987170cbe364c4c5814300e10dce5018165175e1cac3968b790b5243349f484b706ca0dcc1f58009017a1f6c47a8665132a15544d24baf82ca2de42d480071aca15544ca4b79a19a4ca2501c00723fa05944cac5a90a5e14ac3b681070ed24fa24b9d4211ada182c9e093f48ee3195c572414380fa050a335c64f167918a6301826c84a32d5c5a88ff9167d08e640a8d7e82df204c6b4416582de059438b823904a23e3418a876d0cd601cc3148449140518a60b2823904a2358c7c6425796ea002211cc25102ca197c2d685af0ee2422c2aa8523047201dc88442398e2e483408a8bdd03ca095c3b1823904da18a41a7477182ca425c128865f13290596128800716f21db40b286650ee2422c2a985550a9635943958973134b001c1b2800925ee0c54083883d07423f3410286128ee31db4003919b0a5614bc24b848f0ee22ebc0838105059e029400483fb00e61f8427b80ef01d216fc030883d134a0ce20b2cb7904a205941368f0319861b9a0b2c00716f21db40b2854b185214ac0838769249d059612880070d1a0594003924e82cb2de43b6800716ea0dcc00483eb25ee0c54083852f203e155441e82eb04be05925bcc0070b5a16bc5bc9081022a16fc1e84b7993ce001c2cc8e0b062642a403b82c306ca125c247850d01462d348b9425585d2095419c4b4d98b61efc9f3825293cf001c95f45eb95362a8c6548a928b9f36541db42c3a116154c2aa852503ca3f3441e425184a20d042e7876d05863c0c6bc45cf8bd60946128876d0b9e1c5c3f28315211a141c03c908c8b9f09442e787db8c164c0c83f8d250059173e128876d132a1554297852b020e5084424416582ca143486e416582ca35221e8c777147d094600385ad0b5e09441e8871724a6173a35dcb4f167a1aec5ad42518b5e16b4981861116f20e2c0c4811504a2068487743d187a21f6c81f8995800e45423edc30d0b5a422c2a985251f9a079408a941a87a3001c1e885550b5a16bc2cc800713ce173c3ed899493cf382c3ea908d00ee2d34316825303421ac44b789e715ae1de456749e7a37a2cf45728b2905562a024b7cb550a9b1df455143d18b5a16bc2cc883d0b9e1cb484080538ef24b2a003c00709f2014c336879d103642c42a6876d07a201f439580fe87a30f441ae8017005e400a1e8c48f0aa6484c23e838f07a11536029800709f219b43ce85ad0b5e1f544b7908c800f001c02985a91e860e6c7e34007800e014c0b7c721270e3ddc4f381152711001e0b7854d000d2de62d685af175515360298661275200b41b293030c22182c732908b037e415c24b8f7527820292003c05316f23e242a68f0302de014c0038c370eda0b0c6bcc50706e530de0b7854d000e014c2f5c5ad0b5e17aa003c79704da001c3734b7980a615340b787990f3630dc97b85eba3260e2a2a6c5eb0a9a3c62519c15b06411536029816f0f321e6c97b854c8bd705bc2f58f18932b26547c345eb8b5e16b402987990f3617aa2e7cd79211905be02985cf02de19841a0c365005905be2e78f0300a6340c1a084871d9e13f401f8f9b02de466c5bc8ed5232628ca1a0c7a10f4620441a04a3380a605bc519872d062601dc4ca87950c553dae5668acf158a070e3278caa82871f940a181c30a660d343154d03903238ea2e7c05302de173c330904926061e7c27e8e65211623d440c87d5007e43bc3b885af0342340a2e7c053201216b42d785cf24da166a2e7cf6b201205bc029803f0b5a16bc76a8f9b00a605bc51983130b9e42a2519c5af0b5a15d408a92cb11d2103c94d907314664d8a76ac66f0f3e20643ea8d0303423b5286cc717177940262e780530eda30dc97b88489ed713f478cd27922f52fc67b98ffc946717fc00543e9853a294208ac5ad0b5e0022029c0531032204440d87e702de28cc56c8b3317e204542d484e51e860ddc7b58b5716922d443798aef07d2190c2318cfd19ae24f43a68f7d18be3174545411580a620445198bf1022a13e4816917a97e34e1c78c8f77147d04560298811103628cc599881916ae2bbc2318b490c862c542618381158205bc56c8a05149226ec3f391d327862d44494892b19ae317c35b86b90de621fc48c88b9127a3d5c7be8aa71df62a2c1448c890bba15fc82b91f7022a3cea519ca330b5213947a193bb146616a45e68053102220648048bf11e860ddc272881b07d221cc8bd8c5d1c1a27148858d930de2322a5f8d3871eee328a519ca3317e2410627c902d8cf23ffa5f8cbf10f06)))) (q (q (ReplayFast.packedGroup 6 0x3a9c1688595162648c41c1939f15490f960bc845502f2001c1e483e516be2d445608ad916922ffc17f82950c82259c753897d19b60ddc25c8ce7015612742598b1487cb0f94320865715ce21147849148908b001c41d910122910f962ba82d10b2a1dec1f292190fa2259c4b48cdb19ae35047868847132e2b1c5578afb15e60bfc14a93b9246244321f2c00716962c5c58290bb14363c2457842d1800e20ec9d34179879215d4003850f16c246fc5a78b5d16aa462456b8b3d168e1bcc35987d11d4e418c6d982d112ca25a41238433068e24bc6a08bc50e9a100c1f288e5114605e222acb57108e11521e4c3c922e505867ff8aee803300643aa842f02c10f2642283c9108f001c8808555107642441b691030c5204141874845a23621145aa87791675211642291510a96211c3ed87bd24f222ec85284f717623b42423c5950aea001c84891472442211c294927b12ce320c88c91bd167a2b3c572829509921e4a423c35d249121168a88007107615543de8bb92149208e004890682c309240ca816106451f8e8e88c7c8e5b1cb43ee439f869a0e7a3ecc8c71e091f5668a8ce48ee31b743b746eb8cbe18aa373cad115ce3df4541469986a21212335d2b914b61344530464d833206e22c1c8631082211c2c180b71e7918165608fd7154d17de00c8d128be7067c17d827c8b5f091c35c874e8b5b041462d45a98df238f22ccc027004612944f242458d7209143a7458390d220fc05b8fb08aa7195c32c8a768a5314a43358aec8a5319343b845258b0626c2291c45f1e7512de330838a88db19bc5db42a79656191c5714007800e03c415343c59c322b3a1e0c787159d0b0e231837d1952239c2ed42a7854e2a94003878916010a9e00391ce84ab0efc57f423984aa2b9c32b8b44845b13ec79c4143953a1e0c59f40078286001a112c6bd154d014e23a8062800f001c02982251eee4e3c7c7877d1add08969c3805281cb2d8c5b28aa480e70a9c6a88a5280a701cc00380530fce039493290710a9613cc29585f108da35b44ce40e5a2020b0a029c07300a6152c2cc84f318523c2411c852b0dce08946b6826d00fa11b422485f10be60f64411811902da0394790422580a6267403941159b220ce2074c6632605014e0298073000e279c1b592030a5e04147e2409382ba0a4c7d74053800e024c840831300e6014c1b581152116154c29281e51f9a089407490dc822b024c02980731d5e13ec1b584971d9a14c41ee800714d642041898605045a078404b84b9154a16a45898b3116aa2d3c4878b91069a2f7c55f8b47051a1bcc08a91c30f7e2b5c358815d0d3243e47d740938126001c90142258a46422c039836b00ee4c0c1e08e3e81d301cc27d85230b5e16a400380771ffe38fc33e83c505762fc2049c05300e60dac24b8eaf09f63b3429880e90b52024c25b85f7000e0c4c08ac11506d6181411281e5092e3abc27d8fc5172201dc09083391992369208ac007107a14a2074c5ad00e6045407483fa8a5301cc1b583130c0a08c43ef44b78cc625ca049c0930a9a12dc3be8aa0896f014c2d48b6900e63abc27d836b092e3b3429883dd0b5e44043ea86eb0fb218140f08769044a08b48e18097000e2e443df86b1057a12dc3be8b6c896f2d943c9894d12a625544978ba510fe14a43f1869b25ba1bcc25b47e394ca29545b58a508a53255443f8b650cfa077401885290efa2a5c52980b501a91da63be8a9a8dd7198c738894f214d014e02980072421014e003805300e61f5416191508c0b123c24b84fb07a33b346ac42c38aaa1ee43de83d104221baa029c0530aaa16bc2d6910900a6001c18982c30fbd17de1a68e068aff0e3c1a740e980be3f22029c5af0b5a014c003915101d201cc3df90a505de0bc41b38cd481d31b9c6c080e88a532ad452a92f1155512de55c92c915a103a6189807301d201da1e8c3670836306429840e986ba335460c868280e703a40398007270e3ddc9c78d6e87133c0429740e9871203a4039920f08ea33c47bb83d088eb155436b925e87134e1c0394373902e38ca074c00722e601cc9c38093822a16fa039c3731312024c1b980730fce35fc00380e920dd0dce04980730fce35fc0038d310ffd0956320864715d503a661481070a9614ac40f80e908ea11bc1fd876906261f8a074c81f1852152c8a685f709ee3f02039c007012601cc11c917280e7001c8b980e9012601cc00385551afe204c297895b0a562b5c43984b715da2d1c5aa8643169e1bcc5988463148a28045b38b1306e60e0400e86b90d6e3d5c4948cd717ee246449e83b11b5a3df41a882411df622ec2ed857f1d9a160c062884482df097c6f240e9800e480c049919b012614ac297810500e6001c12a860527ea09540b7809301d214bc0838529059e0e22294c71d22110e2604987e484ab01cc049852b10e614bc25b807304aa03a4049852b0a5e041c3b48528861f316c03187bf041a183212ac09301d214bc29581070ed216fa074c073012614ac439852f096e024c48183890a5601fc6b6807312b614bc1878497091e3b3407780e904aa3494294495b902e35fa25bd3dd096e139c79f49039206024c38f83130fc9240e0038903107a024c48dc3130fc1240e03f847f012614ac6b6852f1176046c8df8b4d00ed239e0aa8f4e8127024c0a1c00702de) (q (ReplayFast.packedGroup 6 0xd943e84d519aba000c6398831166535265368ac11a92001c6ae8717164a12e427284f50c5618b458a8b3306ee063c2bb8dc9154d352604b8ac115160a1c53682b9106631543ce8b15097213e427a80b515de44ec01980d51ace21dc0c7884b0c620ddc70a4d2b89fa413a639c5c1178b2c547948bc48be313a4639454189ee307a133cb050a822d7a0e5c1cb04ce433a256c4ad02920e2a1d3ce4320d218c20b6c3a700fa386c2f885f9024a05b2692c3e10e0e1a5268ac83509fe3632475c051025623aa689c0510256184c475c423069623ac0314d0b945a001c5264d078b0215dc5618007156533a61b6857099ab2ae456187f70df640d2664c90318d1327e124864308c600cc0ae85dd122a245c06688db1a8233341db861b1b5931f637d864318f9327631492f898fb402c289447989ea3c82133c47900c2099a61bc05d0ae130664878a6297ff2d7c2bd8b2497e34b7c5694bdf9e921a9a5e2ca6d15b22f145604bb7976e23625e2cb5f22762edc4554bb99102035a5dbc96719b6284a5dad26f23352356019815d10f6336c46d80d7212a0edc7408e75015a0d1446a4baf86920d525d6ca6d15b22b045818b5f164a0574269857b1a5640ba5a6c7cb0fa6162c5a64b79982e2c1a5b5cab305fe2b2a5b4ca5d161233a45644b4d962a1fbc5644a038dd61c6425b49e78b4213ac258499d96be4c043e4443b919a2344434804f087607da4ccc55f0fb5262e45582ff046708cc4b34975956a15ec55947d1a2f60dc64c58811104e1f446cc89751fba26644ce85670aaa13944f383cb0b7605241b884b293cf13947a1837187360dc486e499d93321f446cc84e512ea3f747f88cfb13620d244ce8370936312cc7ed84ae933b017c052499989ca26641b28e0c93331f444c58ff10ac61ec44cc497589ca1f446cc897521b926261ae85be92eb1f446cc894f06ba3f1a4a7c4e513111f464c5894f0cf61a14337899d039313940e485631fe233ec051806306370d8470641c9902218dc41388290fce139418d84b3095e02ac05e857512ea44dc90c87d112ce25a466d8d4113ce280c54181c9159e2a744d88ab695072a6c56689b11569280e9238ad51546074455e41c9839232aa4f3ca93158a2ab44d8c2ff03a107260ea86b3039249840e88ad292eb01745bd8975134b09b493c49758b76112c9ab431b80c2204431b882710521f9c272837710e63c8c7f892790a6a1ec44a0831b16b22cd45a08af116962d4c23190bb0c3a1acc685431ba43225d44d287c90f960c6c566857b159526964b3896919ae350430e8b4516562b9c5a184630d661d3218dc2ff248e49845598aad03922ad42bd84631b660c6c860499d89ca4374337868512fb25f44bf49959dde1554768497f89ca25fa4c5c4e50e6e3154700866f131343744be897f9e622f324bec0bf12b701f40a4889f1e85253e340882518a9243e05a84c71f291b5e3de86d7039d241e5618d071695240e46b884b2111228e27a8b9491171b644b1486585b21a1414f8325193e091c13a8b5901422c1427c879d104a4eb2423c3771c8521161bd837f10851fa64198c9c82b314f40ac453f8a7e2c94599853716051e462678ae309aa298234dc8270bd31eec3dc82ef039d16de337879e87f70d34a1083fa8b2f0e3c0174595862201c22a4c38f06be0f52255c06318b6361a22ac5b7000e16f21f2c4270ad9069600381a484b3068412c81dc87931ee421085fa860f111c22985f884570f1c305807f04560c1c3b543c78c1637b43ba8307878e398214dc29103322ed46724285856e3ad211ec5c109362c9c710853b1a39085601584b282f340447d9812718b5044e00381130fd205e45ae8b550fee1fe459882d115ad05e608980070fd24344168815f9d82461a089c179257e0a6c55f91c5000e2d745aa8575169e33144b3884d16b626045988319090615542a484b908aa0f2431b84b9000e2d745aa8575169e33144b5891912d235044b2892f12ce336c59886f5148a26dc2878aed0c86118c5a385d30bb6044c1f28753095616e4589850d252a0314142859502be08f410a888b1712101434d4285825e0c1c05c85bd050a113c0c7862e8957001c2d384ab046916565768a010aea001c589850d018a2234215837d0b7a10fc1ee8ece88ab12e4241800716ba33144b5891912d235044b3884d0dea29144db850f08aa118c57683c989c613ec1e48b128a93155400392791dde440c890811b18b511562a485d2853715340bc829b05a245ca14dd1cf22e64afc2ba84550efa2a84547829b198a195c3c88b6d12ce2a4c42690e709c613ec54b8ccb14a50a6e54784830aea143c14d921924c6259c4b4896b1906350448c85951526219425c84fb12fe1e4a2cacf0d1542261c2ca8a9a8537120c2ba80070a1e2a844c38a15151e2a6c7558cc512ce25a44b58c831a8224642ca829b15261e4c25c90e68b2b136423188af0a931d342ed811307c91406358912085370a3c14d840914a613ec873449da1ce2a4a22ac00722710f9635b86b90a910f266658a6a85a320bc6fa41798aea001c1e481a502f20f945a78b5d157e2d6c5aa8b470fa2259c4268cd725f62a2422a864315da0b442ca85971e122c4c5808f8314d6140401d83a70bd24e9a22ac0070aea2d743e8896719ae336c5a78b4715ae462455f8a45136e) (ReplayFast.packedGroup 6 0x42e2141c08d21960024029800b01ea171c321828304861bec93842838012014c00580f50b8e190c231808d0b821154865802d000e28bc2bb9089120221346a089150ba614d44fd89351022357c3dc86f1264d03d675e808f801200bc25b9268811b00247e3925a80a700240298fc70969014e004802f002e023c9b180f5253619fc1aa840f1fbe432c22a808d09f242c41eb824306ce0a0c45f8f7307b2014c5da43d98012005c651848d1c622edc47440538a5e124c08d805324ad0a0e004808d011e4d8c33f8017005e13e407a929b06aa103c85882430ff60f6422b90cb1fbe00b4817896b1232020c7da89350a6a238a046cfdf219600240178017011e4d8c07a845506aa103c619907305224a6c0168959011a141447480b51886090c003859b145e171c29b8577121e066468e8905100e22e449a8f97050502360048959005e005c047936301ea4a6c33f8355081e3f7c0168a3b07b2280c22b8be91aba28bc12185370ff6023481744b5811e4d8c33f8009005e005c07a8ca314562f542768be9096a35742dd4c33801230cc92d4c43816a40a474f4c33801200bc00b808f26c603d494d867f06aa103c7ef802d09f242c47e383d90486432c22b82ff0ff616049c588e90526057480a9026811f00249e68fc72196023c4748c3304864f341aa840f1fbe00b400480b5204624d44128d69145e3e7c42689671fda40bc94d408f811e209492b408f80124f3427e8e0d2196000c2e383811fbe0d542078c3304860bfc700808f20e530ce9e683a906aa002461989351d7a49a440c86730db235743cf87b909ea13f42b185670572098499e4c33800e28bc00493cd1f8e432c1aa840f1fbe00b43bf92cb0ce6357427a84fd253627ec47488070aee3472471c8251fd11fa6281929a86ab20cc1aa88e30fd2432c62a8be1826a46ba3f4c3551d7a00243f49363216249623f4c35511c63f7c2cd85c71456002400b87e920e620cc61e936911d1238e5158009002e1fa48398fdf06aa166c2e38199000e28bc01686370cfe4d8c47190cb070218847ad8929016a21bc474908902d64a6a471c355001219cc09a8fc722290d565158009002e1fa41aa8ebc8fd31a0462147398cce39ea1aac243279641cc7ef883300123f1c71690cb11d2178c9b18355253613d40018c3d0b8d0d562f19363106638b447480091f8e432c8398fdf005a00bc2c08d1f0b8e199c1aa45e389f21fa207ac4ff0e7100b60168ddf001212e431e85e301ea090c6ae86732391178e47188e9005a377c00484b90c7a38348658017186605ac9b184c3253503d600484b90c7a4f3470690cb005a377c01780171d7a03d494d84c326c619fc1eb836b24d103d631e80f511c623a475e82b7001212e49e6802d1bbe178c4188003280e1e0c49a89a18abe40aa07ac8e311d200b46ef863d279a178c25c8009002e328c78380f701ea408c090893502e220ac2af94112056501a471c02d1bbe002425c863d1c1a432c01780170996131c9b18739253500b600484b90c7a383486588e326c600b4261929b104e495a016c02d0c7a12e43d0402d805a238c9b1873b279a12e40048e0d2196130c265929b11d2408c49a855f1e1e123c073910521a500b647193630972002470690cb0986132c94d88e90c7a206c1218797001200b42e38835081e209c51f87e7056e3f7c75e907303320bfc16e89a091c71cec9e6863d09720024017801711c62f843cb83d720062e541b5910897c34f3431e88ed1091238e31e93cd0972272c471840f18624422471c009128e002431e93cd1396238c4eb85c709721e8c3429073052209240cc8cf111d22f84898824297c34f3431e8009005e328c7cd8be12536131c8654cf186324f3431e84b90012005c65180f701ea053c09081711f36090c63f87f905fe336c4628322931f162c66f47398cfe3d2a31ecd331add178e25c8009005e005c31b898f0b8e178c6b7863b0c8e190467845e3931e171c31b84b9001200bc00b8ca30c7a002c31c86430c8a4b2c9b188cf20060f5c1ec836b12b2503c47484c12196178c39c463d8c6e12e4004802f002e328c31e93631a9228ec5f0863d26c612e4004802f002e18dc6a48a3b131e171c471863f119e0f6423b929b219634ac26388e89a9318f49b184b9001200bc31b801707b211dc94d83d7131e328c1b58d5d17d225642dd84bb096a432a31ec98f0b8e0024325863d119e4b2c25c8f9d18ba35d4474883109b64a6a4c7ca2b001200bc4c74cf19bbe4b2c9b183d707b20dac23b895909a24a6a639c6d91969306e2798c1a975b30549a448b180ba07a483a48a7905a37c2452d0a51d8d078e0f1888f8316153e7948b330a7e2eb20f1d17b166631cc56c8a6d02ba2b041498b5f05fe3ca452489bb154e35d441c873b0ce61e8c15c81a91a922d246788cdb0a9e07440ce819f01562f342ba8d6516a246448dc927511620b6416d896d125e2154191824d114a229c44781e31711359633993b31ffe25fa678cb4915820bfc4b3902f126e2c946788b5091870e047e988c299e335942d58cf09acb43746cd8d63817e25fa6a8c495084633ea6a4c6671aa213946a4849506821f426acc575131535465608dc7050e29b458a8d5109ea1e645998c73000e2c94487890511722f7417c8b9a9aa3199c6a84d498cce35242728e0d21ba))) (q (q (ReplayFast.packedGroup 6 0x2a8c5298a9b15324c5c5488a931542190c231857d25d6090c48a891710f6335c6a08cfd0a463aa404f83ab0909361e6c391de9b1b118c1214d8781e235fc2bd8d6e8f2336c425c805b0f211f3e0788d890f9e35fe3c48a988f9f36243e78d6f8f122a6a3e7c0f10ad636244148dfb084e0bb485e830d0f9e15ec8ef47cf9b1235bc07885350ad620a45f78dfb084e0bb485e82f9061a0acc2b681250686099499c87cf12ce477c9848d8c8f9f134c426878925b6332c5548aa31d5a3fec54b87f70f9e13b44b58a93123239da6b7cd891ade35e63c48a529adf3624078856b10522fbc6fd842705da42f417c830d056615b4092834304ca4ce49558dc51ca238846b789671afe361c4808ba51af21e146c69371003a2d626c6c7d325fe2fcc90c4d7995e235e45754d87893e42248948d7915e135fe58b8b111af31fdc3e64d6f909a1e246b6ca9326a22a5a6b4c2eb10524f526b2c4f51ac3307c03b499d933a2d226a4cb0515ee2bd412a808284b7431c03d825a9a670e6c257859d095b12cc25684ae865f0cbc5898a6b09962bb2695d067218919ae53786f514cd0c5e3358316949f4944005438b87960e2a20dc41b1e92293a68fc93f0ea5341612a85d28e4b1c940054cf18616002a651d0cd193718ac96b823498672d74589895916452f8e316941d0e6901e637a8b5480ef01d403c80770015293e34f862a8e37140c5ed47198e361c640054a3f8b162c9251dc783152d28be5518a2b8f062d5a511c4f31d5d280e7cc8bed1f3d27ee56d8007159527062d985b100151fa668787e9096526d61b290dc931f008c012828113a9251e2af87bc926b1f2411187cc91f713142eb48e98cf64cca471c67d17f1233e969881b149622fe00585a3149d221e18693369047162c94147e98b4202fa3f1c8270acb17a462d856505e21ef23a0c65b18c223746668be307691cbe40d879c8daf1b3c3dc860b084623ea31ec4eb1729171e413802c8b374d7c57f4425884a123a2b7ca671576150e2638d1c86b7150c29b8d01269a146c28b85d7085e03f41a3815d110e29a4469897b06b512d657a8aff155e36bc37d8958881f29945a28b2b19722b9a168c48f09261094397428389ca0e543368d5304bb386c801424382ba136c2ee416b8b3e1f8a07acae50d662ba2047cdbf15f102362798f4a80a71bcca05402f8d9e3b72016c02f0bd1006640480ca802f1994318400b8c7a0026016800900a6002c04690cb003203d42e3808f04861fdc3fc87eb0df64a6c2078935002e34549b186430a2624a4437902105a222fa00bc00920e6251c0048053001603d42e386450032023c12187eb126a1fdc94d87f9081e0bcc4118ebd011a432c00b8e5d03320a2c0b5892b11d222e464d408f80123af44a3808f011a432c07a85c700321f9c00480530016373c3ce879f04ba41cc14182b511d230f425a9363147e13fc401929a896b023c00380f500321f9c04680531302115472b87331abd0a0e00c800900a6002c20782b9101e1fa212ec0190fce023c3ce800900a6002c4a8840f101e097494d408f80123af404793630cf249a2047c08f1d7a03d400c800900a6002c1418a3f10064a6c25a84f524b10a0e07a85c7011a432c1c0863700321f9c0048053001600b414188230e661bcc3ee85751a8d0a0e04780190fce023417984551a61097627a93ca811f002400c80530016103c40289351d7a16fc92c402f97261b5a014c86f0945006600c8ebc803f0664648401985064a6c00c882724a900660048947005e103c2cd9073053a0024029800b04920234865808f04860a0c94d802d0052007c17f8fb70ade23a4281879d0c6e0974517858b1f32263c4ac896712d225b405c884d1a82215400c849e84bb002402982832536023c121800b1f6e15bc47485030f3a097464e92688b373f7c047824305064a6c00480530016005c6518fb70ade23a415b8e010a06456a2b7c08f048600bc20782ff011a432c2b78730811f0a0c94d8009011e13d492d408f85064a6c40d802f0012023c4678ebd0012005c651859b11d20adc700915a8b37103c04690cb005a1e7431b86850cde3f7c9b185c7016a0e042528901120a2e9445c85131a0a0742047c009128e0024029800b01ea171c322808d219600bc207824905064a6c40d802d00521d041488199011e02dc05c8ebd0b363f5c17c82fb0fbe1f8437885751092288c0bf829a90933584311459b811a432c0cc800900a6002c322881b116a31845d281b303064b2c715936307023e9a047c0f50b8e0664017840f05220024029800b0c8a0234865824905064a6c40d802d011e21bc2518575050222d466d8d41118a1f843ee82f90de20c8c3aa814f1e29023e0cc8291116e0a02017c2832536166c0178ebd011e12d6610808d2196171c42486790cf626d49b190731fbe30f4474402f8b360a0c94d88350f3a023486582430b360a0c94d88350012014c005802f1f6e42b414382b3056a41cc7ef88e9016a238c9b18c3d096a171a4accf9f0b16393a471c6371c6e171c0cc89c10c3d166e04690cb00120a0c94d84f512b213fc9b1850311d2014c0058fdf01ea171c1c08d7712022e9400e882305e6508a25ac4b710910f662c58d2e85070a0c9b185c100a60024017801707b2400c27c925a87b3002414193630cf247221aac55508ea) (ReplayFast.packedGroup 6 0x39946c8c36500ed35fe1a08e64847b201c263823c9af3507431891931cc91c4e38987150015040e0818ece867f198419f8bfc9adf209c3dc4d098d8e1b248bd43cd856e076401f83c3079a0d3a682cb190fda2c9a675c6a9089a1ab2636c7dd0fbe35ec0a5800a894b127c2528577182d3126852882518d9310e1ce83cb1e85309627e82b50f452da615a8c3093131cec2e08adb23ca3df2479c537164d21966848417061e3c0a3e7ce5321111e4634291df160a13e43d18aa923be2c14561868509f21e744148adb104a2d643f383710ce20adc5378791131249e23c8cb3502ba2c5c05a84c7051228244df8b271c42243c68e88fd120a213429e83051172215448a8f3d191221949ac46bf8a0a00ec8ad4671904e3eaa2eac82710222bdc2bd8b048adb341457b442b9ae210ac04f91af155215ae40890a08857027c2158f6f235d10ae0788a91085615ec54c45199e5e2bba215c42b1545027e07885350ad61f3c04087e7104a204404f8a9515462a6c54c8a91155215ec215c42b12222fac4558a8e8857338c549938b19d6294a04fc789013e03c42b58081102220943f387cf0a6a27845128997158e2bdc57a8aff160a15ec21582b71fa213c40d88add04aa36dc75a863715f22bec37d874521821f240aa815b12d2350435f8f3a88572bdc0788af50ad602044088b05104a2bfc3e78ac70fce14d428c8a5b053e2bdc0ae857b132e28944f08e0908c2116c55782ff205e262c4b680b110aa37e421583228a3303c457a8ac712222fac8178aae813f03c42b5808110221f9c3e785351c42027c88991e1090a1e245638af715e6296c68e8aae890b2a545298a9b15222a5c23ecc43151d027e078856b0102204471088250fce1f3c29a809f152a2a8c54d8a9915222a5c55484bb08ce11ce8178a8e88cf259c4b5884d1232128c7b085d701563094549443f8df63f2a04fc0f10ad602044088e21104a1f3c29a8789158e2bdc57a8aff155e2bcc582902f12d624647b0938b15b9020623e8d6f08fa03c429a856b0f9e027c21f80810d0206a424292d925c64ec4078856b25d6444c39d85350f12294c54c8c43016a243c0ae8aa911fa24144268d5d1112220448a850901ae17541d4847300722a8442e88f30a2e100c1f0846688e71b2438887bb0ed611cc852448581e215ac992843e88fb03c429a856b0f9e027c21f80810d0206a454a8ac715ea2abc9928af305122bdc51289e12226296c6d78ccb02ba23f4482884d0f3a222444088b9122a142404980d7013a322479e85d50752026401c8859191e21a407e842d0a3102063408081026a1e7425c847d158e2bdc57a8aaf14b64c2c5829007205d11f6340879d097204d40408d6f25c64b6423e8789267511f68f088ab12d624642eb815d1af110fe07f92d9087d0d6e4378f9481ff10fc04f87cf0a6a03fc1ad92ab010235bc3c48a9f15464c5c5498059152d0d6e07f843f0f9e03c42b5853506b636c43c88d6f01a735e43c489d1130e285454f8aa3262e2a44549824325d6057423186430f0a245448b891d273221ec66b8d4110aa19ec36b8ca115421d3430f8cfd0d620dfc3dd82d706420bf413d80d30a450d6e21f809f0f9e14d48898d6f1af24ec40e3cb690f124c5a07fc43f013e1f3c07885350c2e19bc2db879d056e12e4242850906b603fc33887df0fc21cac22a856b00ea0e3c3188e29038e15b4852847d0a9236043dd4671862a0c4c005872b0ce2220c22784450a0e43dc0e38c4907a903fe33787211a9611b44c8814b01fd2da63c48d1d15210d6e07891e523c235fc6b792e51156259c4b2896b109a222448c851b16d202541ad849e890b16dc15b843f013e1f3c29a8db11b1a47948f0848505fe4b8a242c7cd12d624642424d8d910a2ea4615c3150626002a5d4c885185510fe04f87cf01e214d45638af715ea2bfc8cc8ba9087e19bc2db879d056e2abc28491b112222fac8178b05110a4b0c615c7e1215216cc005443f81e2027c3e78ac723322ea457f853515f610fc5578c2b15ba2bd457b8af31ca225ec68b8c74985703c404f87cf158e2ea457a8af70a6a02048d8891117d640bc5828b8d25861f843ef87338e52270221fcaaf01e2027c3e78ac723322bec21f82f90b362bfc5d48add0c862bdc4cb8a25152a278429a82ff05fa2c143f087df08a64b543998455046202047df8a5b099e46c42b68915122e100443d8cd71a82187c30e8dad04f60dfc04e8f4e97532bdc29a92ab1b62296c8898aaf1a3a2bca21fc59b15fa2bfc57a8af70a6a2abc5d483e108b610fc56e92ab1b6230ac52d443f8c860dfc21f89290c39361e49f85d297532a545d48a5b26c235c25d4caf70a6a03145d48db118572bcc8898d1c9753031457b8997144a278456e91b10c86245448b891d19b6350442a81d11b5a117c6fc80b108570b6c7a7409f8f9e03c42b585350aea027c4f08a95144a265c5638af715ea15e42bd857d0aee2c1457987dd0fc24b0c6d88081026a22145c686f105f22b7452d8aff23322bec57e86430756245c48e8d4110aa148c16d8df8813f15d43e780f10ad614d46c387dd0fc21bc411b8315001610ac3958ba90e4e027c6b787891c45027e6d887910102027c6158913090b1e2412143ab901e3632121caa314a62a6c98b8a911b1a2a4a04fd2db0f1227444c38a15153e)) (q (ReplayFast.packedGroup 6 0x2c0c0c58d4884ab259c4268b01000a35c400a8af301022c148d7882923d22ff457a84b9155e36bc7cf416d8e86343473940159ae246bc0408b05160200143308c2315ee1fdc2fe84ab15fa1bd44cb8a2513c220a48f48f9317de3a546e28af5050e29e456e83bf14b6133c557857b0cb633144b3896512d225ac66d88db125e350421e8919117a3a047f385a902b210ec1a2801481032c04002881d1ae219840408ba9110a1652040c0051602020409ac81d067e26048d74081800e2bd4580881d000a309c3368fa91d120dec3cf8af7050e35c42b6818f0c620ef4732400596022fa457d8af50102095422d8af7000a05b4582837b09da141409a437b903a1e7433c8d7082db116c57b8afb010229e40b68aff0c8a2fa457a84ab15fa1fdc2bd93ce800b2c0412a845b15ee05b45f48af509562b740028aff15f62bf43f38829103a2c0c5828bc90af624e45f59262800b2c0457d808102da2bfc2558a790c8a2bf40028687170d054e15180d701aa054c7784005960205b40408afb17d22bd457f84ab0b36095422d8af7077e00143cf86890bfa1e8425c8add14f2191457e8997124624a44958cd7125e2fdc43780d1117224f47f3908917922bcc6e28a5b006641b46ed88cd11961e2c1518a7915f628944f08aaf22ca2e64058846910d1001656e8a790c8a12ac57e899713c20a1c15a8a5b099e4c2454a8aaf0d0e00cc7ab92fb06f6248c494892b125e2fdc06888b91fce06dc1408ddb02fe02b4002445b906a116a230c5651ae10956580816d15fe020453c8afb09562bf45638aaf0d0e4bec148892b19ae22e449e93af04fa2c1417c82551036116e6b882798aca46ba12acaff158e092457d86450b362bf48cc92391606204410c8aff049219142cd8afd00a61d540478255049f13b47464219902207ce3f081d38fbe4b540cfc45308a905b60b68825235d05b60b6879d0ce635c20b6c19f010229e457d816d15ba192c2558afd155e074c72e8be11609074e0408a79033e13c452d8aaf052e2bec343816d15ba00cc2758af70c9612e439d89e1125224ac5fb80d1117241b40dc81b717320a0410c81f305f204e41278c7f160a49b44e087e0833f05b456e808114f22fa457a8afb15e60e045578c3d1f4e296c49485031bd905b60408be915ea2bec27f850509da2bdc09aca5b17e629e2040c0811ae103fe6868cc4810304d46e380ff235e04d441292ab1ae61b64557867b17d22bd4563808109fe11dc3d2877503a605b2040ca5b15e6209457b8cf7160a020465a413581fe4e2c8d78a9501fe2bfc09a8ac704f2067c8cc8af7155e0a242558afb0b362fa457a8afd132e28944f08a5b222605746d888110baa4784829898b05fe25944b680b11192027c497885505ae0b6c7f383230f7e3d3c3588d2484f319ec338419fa35e03fc09a8ac7152a2abc5f48af52332067c15b8dbd0d7e20442ea80ab13162c120cfd1af01fe04d48cc8af7155e2a54563828915fe2fa457a8afb09562bf44cb8a2513c2296c0ae845d15e636c440885d523c2337c4c582ff04f2067c05888c908b61184668445d8aee33dc68e8b050a6a15aa09acaff15f62fa415988291e2e23a46768dbd15ee444c5828af30fee12d207fd1af0cf62bec2558afd15ba30b434d8af3026a166c31e8af7099e03fc22cc82912a103fe5638add15f62bfc3218a5b17d22bd457b82552332057422c8b051022296c5638af702ba466457f8aaf152a0a344cb8a2513c203fc1d585db0a6a14f429c857d0af21ee43de8f4f0d620b5c9d540ffa3322bfc55789171a821d3435880ff0f7111662bd8278826b2bec56e8c2d235e2abc54a8a5b051a1a6c579867b17d22bd42558afd132e28944f088251882371c09a8d7515ee4c2c5638b0525da12e42bd815d286e0bfc4c58279033e2324058845908ba334616c82db17151a6e52d8add235e2abc2558afd09360e046bb8901174a007457f86d9104a371c6ba869b0a1130b68d78aaf0cf62bec15b81b115e60e0433d82b703622bcc2558db71b1e3e4c99284b90a061f9c4088ac70b362bdc43c8b04895712ac8d74bf38d0e2abc14b856d955e296c5798c2d067b334c48742698d8e3922114c33d068608a413444ab895615b46b8812b8d9e2fcc3dc812b00c608346898cd08adb15b43678d708adb209c2b684ab1ae219e49a7860b06be37c407890a507f23b1c226809f141d37c635689a3214a027c763456d904e12ac2b68d711b9f19849a786cf214a182c3df91a5013e3b6a6a1d32d1ae1239e3378d988adb20944138add15ee20a45638aff10222c143f38be915f62bd437d86430baa350c3e4874514f225a44b58d41123236b42b684b9099e31746b8456d84aa2b7457b8aff132e28944f0856d0bb639a429e88e6895712ac8d78dcf17d22bd457d8d711be229e436a88111a862c1236ac6d50f722ec4211802e9a872b7432587e7104a20a441385d515fe095456382490df6350a6facd0d0f9137c636a867b1b7d12ae8d7806100be35c433c84aa8b4b16940054ded90de422457b4de58a2633647e54ddf85f20a1c4284dcfa35e1b546b886611b7f182c6d2c36300ed366e27a8bd89b2b13e47ff49b59f9e1134354423d9682364c5a0868f0906415c1598a6f15862b6c03b8365136a182c27a8c0f26e23d7459a8b5f047a155c1fb8f4c9b27) (ReplayFast.packedGroup 6 0xdec3c491af026a20440698a9b018e254444340d390221592063c135235e20440638d8d06f61e2454f8a91077a203c09a8007153214dc2e081c714a610ac8d78811018e1cec5478d7525d613b49868c9f01a629c20e3d1af026a204406383bd0e760dec3c484f1058a11a49b0856517fa2a449868a7102562a6c98b8a9f1942271413c8921247504d606391af06f61e241b4813514a60b1454881c7077a0dec3c48aa90fee119c4b48d41090a031c1b4813514a613c462e8a71117209e49868eed151e0a1c17f8c911732063c5ea8a9e88cf1214063837b0f120da409a8a5309e22aa41de847d15361fdc23387cb20920ad454782ff15211216063837b0f120da409a8a5309e2317455491af077a1cec3788eab1d5a3b243308d4286d30dec3c48aa9018e46bc1de873b12da11f454d84670cc20da43788eab1d92378c6e74369877a0dec3c48aa908fa2a6c3fb896d06d21f22233c3bd0fee1cec1bd878917d23ab481a8a98826b0dec3c48aa9235e0ef409a87e70fee159454d413588560dec3c48aa9026a11f454d83698af60da2215c0c7235e0dec3c484d309aa2a6c98686790c7904d61bd878906d20dec3c491af026a14dc0e3c7e3153504d645c80c506f61e2455480c7235e0ef409a882912a229c401e812b154233144b589190b9a15943db8a9b05f22a3c2e98e77052e2e6422b930d19de2a7a09ad1af0fc60dec3c48a911552031c1de873b153605742eb8913122222245f5851b0f921f3407d86f11d5a0be421583a11385031e8d7837b0f1204d40e3847d018e04ac4148811090a2aa2230c0f11531031e063837b0f1211f48d781c7077a1cec2308887262d1186063837b0f1211f454d84b5235e001c54c8537038e2a5c09a8a530982118442689150bae05744438a9088c30dec3c4847d1536031c0038a99152e04d40c5ca53121e2a3a063c37b0f1211f454d84b508c22a8409a81c7007a2a5c52984c1077a2aa43fb874308ce259c4b588f9109a246424f837703162a6429b8d011cee175c22b930d018e1a641ea44b5952e388c2c08007155111861bd8789152e04d452984c1077a1cec230447d8fc646ba230c6610cf23d4a0e3d1af08c215941bd8789152e04d45298461151e02d48d7867b0dae2a8426083bd0e762a6c2338aa9000e2a6471189510a6e071a233d3790e8511861bd8789152e04d452991af1052209c4088a91153611f45544135a35e0dec3c4813514e219ec2558a9b26c22044554846108cd12ae413933088cf0dec3c48a9717d22a642c583bd0e763ab454f82b709761fdc4ac8d2f01561afc986446186f61e24554813514e20adc33d8a97235e0ef42db8eb51f261f9c41384b915222a6c2c08a8f11b2119c29b836983162a6209ac37b0f1204d4547412b8daa04aa09ac1a906f61e2454b91af077a0da4986865b08c22aa440884ab153e198409a834489571e240038a9910222a5c1c08fa7125221bc6b690890aea2a6c6af87e1179e1bc46ef4461877a0dec3c48a9706d24c3432d873b08c22a7c5f48ead10462a62230c37b0f122a5c1b481a9235e0ef43308d79031e11842818a9b0b024c1c54882b51f25118633091af077a0dec3c49049172a0a1c15a8a9b1522160466f4369a35e0ef41bd87890cf214142348aa908c20da44e98b9515220a1c54d84bb11b216044b38cdf109a063c5f2446183520ef41bd8789153e1914230446990223a62230c37b0f122fa454c8a9f077a1cec756858b24762e944b487c920a61fdc54887a71535117666c8ce4887b0ddc21e40598aee016212ec25d095d116e30e86e6888f21c428b443d8de2390a21dc80f1a390f1e0a58454877b0dec3c48aa31ae20ef48d743bf816a367448743bd86f61e243bd8aa50ce6209436c87b90f760ef499a8c34877b1b6441287bb0f7219cc7f682ef214a027c939437ba39e001212ac249053508ae2bd8cc481031b940e74005800a46ba00ac1a31af100165808005002a2bfc7c088250cce3fb47f4809f1ae21b641e38dfb0f7608ac8f640158e76005456380810fce20148cc84611605023e2d185a4810302045828b01000a46bc4088d8d01022c148d78b01102200146b8808f002a09541a2ce650f3e0ae474483a706de0e648c94255a35e35c40408b05160220442b28af715e6023c3ce84b9000e2bd400a8ac726c2296c22e8aae811f001458086611ae1020600a8ac7000a2c042558afd0dea1fe404089691a820954330866f15f2023c6c18a7884ab2c048d7800504aa18f457b808112d6246400a8ac70ff212ac57e86f5068a239c52d837b15ba2f9c0c79437155d0dee0ae87f90f861cec1d484db08c60eac2ed85350aea15ec57a852b234a328a1a2cb01235e001412a863d15ee02044b48d41002a2b1c3fc84ab15fa1bd453c8aaf05fe0a44648818f17aa2b7413cc65b1ef909568d78b011ae21f8c0028b0109561f0c39d825528560054563808112ce336c6b8825504f22c0425580050f861cec7218235088e3dec83c427995e62c049c58a5b14262aba12acaf315ee16040028a950102259c4268cdb002a2b1c728849f06ee18c40c7904d155d020600a8ac70ff22c042558afd0dea47ac3e54015960212ac57e8081160a00545798d7104aa1d0c57b883504f1095658080051ae2198400a873b010225ac48c825506d20ad43d38e511f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f52669c4fd0f4532c67818cb099a30ad427e8c30996327dc4e386a6829315c420c84270d4e39340a4446988d20ad45518cb11b7a37aa658c469105228ba64dc199051618fc7884469a38e2a8c5ab8cb1104e2cbc4088b59185a326c590857b0fce11a45888fd1150e2b5414e8cbb96b22d1455e9247233a32ce66e8b989937141464d8be899633a646f5446996ae2a8c24d84691bd5328e65182ef1726158c3dc4ca38f7a15a46f04c9ba4f22f9c1b390a488d32b542828c2d168a19e474c8c5d08d22e543f38a87157a491c5ac913303323bf43e64c8d9a6a0dac3d88c5b1893028c24c4c2d95461e1c59d91a30b722fce3308d9297cf13f406185551dde028c9564be5a08a0dea1a2cbfd26c2198427e834497c313f43d04bcf89fa0dea5e3c8110f39119e3368466976b0d8c061435986b212b66218e0d073612b21d3c39b074d01c60a5807095fb0dc458040db8186001c9508be90f46030c00387a1193a19cc41c89cb1b6e1f9c06180db0a4f2ccc174c7831535036e5f48629091e125450380c301b60e8c5a840db800e19cc90c8be9211618a431b80c323f62ed41748ba513460834103896924c61f2c2ba82f905aa48f405280770a4e036c1a78bcd06ee322c89742e9800e19cc90c86290c6e2fa40618bb5174a335c4b4893d15fa498c3e5857505f20ba40528613041648f406d8bcd225e2b7c5e49132976b486406191b30f0648ea5bbc15b0bb52be66d08af919612c062728c550f462bfe159883895fb16049314af98aea0ddc7a1426ba50e09aa57bc7a514aa2a3c14f8aaa95e72a4417f8aa890d72ad46838ab08b7b030c8bd45b989fa0a1226ac4f1017a3e8a233c4d510d50fee31681c50ee50cee1a1833b027a3eea1c5cb59157a262c55140c3818603c21c4cadb166a2a347208af083930e6c31540c38aaa1a1c0038af31ede209c0618ad515a62b6c566838915921d0c4b38cd7039249e445d84fd0f2a13e476680a5233e14c402f83fb193507262aa8f6f01862a44881810503910e262aa8f6f01862a442728ff119f60e2405181c995f20f02061c55501862a840e484fd091e3bbc0518af90f0e2ce20e4caf3104e030c596800716a61f9c2aa8f6f0d0e0e2496f84b909ca13e45878e5b0b02176c93b891081871a1c0618aa31bd615540e484fd091e3bbc0518af883931a1c5518af3104e001c53481c90713155495d41c996b21f9c2728b1122662af40b8c0b51315030e57988270aaa001c06184e509fa05c445d83891d9a16e47b385bd1cda02945c8805d1b4d05c657980c309f21e5427e84e509722bdc41387e70aaa3dbc3438007220604140838af91e0614ac2ba85b908aa4a54227862b24c625ac48c9163081e1e1c64640c395ee2bcc41387e70aaa3dbc3438007091e3bbc8818105020e3b340b88af90716030c0e4846706e22f1c781852b0aea498c4b38cd70f0e450a0e4c00715e61f9c4138af70aaa123c88181071dde3b347b7810502e22be41c580c30d0e07240d484678f0e4f1a0e4ceef0aaa123c8818ecd01ba037c055800715e61f9c4138af7020e3dbc082817115f20e2c06187e70d0e3ff41b881b1039229cc6ac915481871a1c54e846714e20dc40619162871715542479103020a2be40838f6f15e6209c0b88eef1d9a2bdc3f3800723362ed42ba835d21460d24358838b0c6e1e5c337804101ee02ac57e8a7108ce2a7257ed3bd131629ca57bc555000e2aa457b848f2206041457c943095ef001c5798827166a15542418687097213f43ca84f9181e29bc578815d15fa2bdc5a54afd800e2bcc4138b3508c61f9c2aa9397003a1ac435989290f7e2d0448c90a505de176c1b6857511e9030e0618bc695f30db462d928a95ef01dc57b8349232e4f8c767838a95ef01dc00388bb19360d347684af381e22b766dc84fd1975220e15b85b6867b2c3c533833d25c11cb63f088830e5a2b1e18a800a94f3176c68b8cca94b71e1c58d49d382120b524e1c8110b9a37ec18684271ad1265e85085630dca3faa49fce9914bd1f5640787d4924319cc6ae41db8df6076a47cc617152229c45548ead11e70bfc00f416780fa059c2d085f491b7492c5a443e991b6295c1f48a5291b7236c151829f14e9236e54882a914e123362d88d3691971c9c394800a919323cc5824873964215ec895462782921b3c439802f1e5a1a9a0a4c4af0966052431385bb08961a9a429c4e521ba20961b28fc686c7201431e83630b7e4cb21b1c6cf0c164d3c1b28363069637c2402c37106f51e96975931f15211cd62bd8da0813f01dc3db83710cf618f404f8d990d0e0e6c31584d50c6237043d287348f6f20446c647a59b9e1b3c1b18c6527e610a239ac7a50e6a01f464347a5a1d64a523c5c3e121390cce27a83330f411dd61c08f5918e91b5e61e8a968dab330459b46bf89060dea34dcfdb09651a6617c93368d0f0dec4128c4918d517ae54c85d58f122bd22d4ca8514ee32cc53d45a58fbe052c3ee459595762b4c596902f163d15b6547856b8f0e2ada26ac4ed0cda0e545bb845309591216124873b1526196c2f5447d903a33e2233c787250237ca21dc55f22b10dee1bd80c78f121dec0638aa48857214c1d543e58aee10ea1dec97b127e09e21b4c6911951071e41787c0826b2504458844d1f9d031e0638d7081a71ef41f287ba818f) (q (ReplayFast.packedGroup 6 0x39ee40d83329a3715dc68d908896d30d4486e48f38a0a2da23abc29d11e516862aa88bb24f2424427b8ee0886315548ab92b68603118c65587570862086c43441d787da01da0d0c70306021f2a06ec0771166157c270848f183e0d741a483611a663fb44cc84af13624294413859d0b42037c05180dd0f7e1a340058063280a068410581d69ceb138c7ff40ff81fe32aa738c47b088616742574e6d966e1dfc5a44e5d9666118c5ab419ba3b2066a291c80f0a4533664078f3a8767203c1d945f7901e17da3b0c7c30ec121e666c8b5e8ff71fec43c4e538f864f12728c7c32339356624d8d5894f3131c53c41db8ff2076a10cc68704310ef640783bc993f203c64f4c938c86324a727c807277d39360038fa09be71fe46f943d987b241c200cc4d90031024e263809284f3203c13c4d4f9a9e01da6b4cd691edd05e62af81789c934fdc0614091800e0242691cd2300ed390639086a682bf1e340af4e3d9d16030a64fc2a9193d38c66868caa9c5713846b04e238d9e03e48b94e1d86d6281a248c0a30ac20dac2484e0b909635da6f8cb21164a1fac5934d99964a2ccc2bb8b14842b0854593499d97fe26721ecc7e712a2460a10acb21163a2c6457086fb200903e61bd805781f219ec6e783d91b32139486e836512fe015c10a43d981f2415c7ae8d2501f2373c36986cf0d8e37c425c83d9230628bc29394011c16386e54c8e198f062c92705c5771ab2213448a8df51ae62bba6fac57708c604442ed853b02450f666f884b901f2373c36986cf0d8e0acc47491811bea2cbc58c8b2b15c62c241ec8b349beb1b1c36786d301f2373c15988e9230237846f884b91bea381e5908b27163a2b8463e8b069beb1e0c5518aa9153e2a4c1ec8a969be33d746c88a0687cb2a645478a9315362a5c5488a530a76136c1f24ded8a760eaa6f0cb5716be2d245928aef14da2c546efc4cb07b1373e33d8d949b830e2c534416994fa4c6c58e4029964a2b04581920114da2c5445b80b50982162c01440f986f6410436386d11eba36f40b480f90da61b3c3588dc082d320d42b084f502d23c6a6e0c9c52302373c5ab8b5f16922c949808aef1b822cca6e7d181138a4a7c3c18aa315323ab45498a9b1b8315ec6fa8caa9b7b1b3c07c86c71b5e15643c18da69b5f44940d792af1b5e3a4c5688a9114ea2aac145801e9b5f40cc7b4878311f22a7a2acc55916bd369e5798a8e9b3b2c343228a7a9adb38742574d0793824ac40044a4b903a292c6838b8d0b66002207cc0f906f5341e40e8a4b0fba1f8439383110011289e33c8e6506bf0d7c03b48258f062a62091cb3315b2057453641199956331c56240f9a0823d7407c84e5104a281a07cc6c70d9e3d7436988bf1a0e207408c84fd0146010409180f90f2e364a091c6c70d9e3d7436988bf1a0e207408c84fd01463d8a08cc6b12802030451381730246046409e813f0fca1a8416a4a279b0635b45138d9d1589289e4358d83145e35cc5138577165629fc61e8a60944f29f458e8a2714bd360e8fa8ad89adb1ff40208d731ada35644808d411b0636765688a5714ea30f45554d838f0612145384d7395c62b8452c8aad158a14ec6a4c4c707c9341e7ae88ed1a0e35243ef87270d3e0e946a14d71814613f40794d6d8972130c2658a61014603ca6a4c30d1a9135669159227094631d405a8a589a931b3c36394150e4e1f74225844f1a8738fc03b4d258ac2359245fc81b1a4a0c5418988be9a4b206c3f087df0e52023a68ec58b1a272ac417f8ac89a0f139462a8603140d33de53f857b14f92bfe75a8aff17f933b6a0e825a99b31bec5998b1515de3f4c9b64103992e040a369cced01e23d7408286d319b133b6367917299b3422c668c53107ee01da65dc49b0b8215dc66c9132945715a462d496f8dc60db42b3842890cb25bc1c5c38b06f512ae378847c88d3162c9b78f98871730b45518ced07162c84234811f1bd511a65518a2b09fa0e2c5908cef000e33b42348c2d018615545bd886487172a8c55e8cd115aa0a246768c2d09fa11a46838cf7165e1cbc5ac838b1622162c6898cbb150e12ac5154d1389fa1f9c3ce438b98aa1f9c1c54cf79a0e2a8c55e8cd115aa0a2427e846915d630b45a28d1321122c446cc8c55150e33dc5154d13909a259c8178b590f3a20445154d079546341c68e8b590c6e334456a8ced15462af427e846915d630b45a28a870d120d943018d25165e350c45b886f2112344a6a1cb4503320a245758281015625fc58884c30aee1dd2692c81b1a4934de40889969a4b2a8c515855f0f7134766688ced09fa11a461687c31a3a1f9c8f289992249347656a8abd0f862a8c144838b1622162c65d8a871a0f19ec6f5438b8f862a8c4bf80ab07161e0c2ba857b16ae12bc597889f0886209c79b4cd199da2af46168b4509fa11a457582b5208a2d643d18f270c6e2cbc668867b06ca047c5438b211a0e344e7068b109a0f15ec0cc84c30ee933be0518557092533b627e91c716ae2da427e91c716ae49e45908aa3157a33b4543828b185a33bc3d08cf78fce209c4088b2f16b215ec65d4cefa38e2d5c6768a8715462af427e846915d630b45a28cef116a2e947d3837722522c4484380df096533be56a8abd150e2d140cc8fd720fa20444cb93f899db2a8c82b8dea99b3001c5904cd199a2) (ReplayFast.packedGroup 6 0x157637887f50cba24944a58b8118fe063c866863484f72a6454b8225154a29c45478a911ed2001c554801f0de2369c529827b0aba3a84549455d95222a6454b800715521fd432e892512962e043788a91000e2aa463f818f0c6a11861cd8e0c84f7001c55487f51546325432c8a9b1b86170c54980ab17062492112ca91057217a45478a711ed2118454b827b044a2aa213dca53152217ec5498033000e0c1c6818a9915362a8c0ae84db0492196c2ae84e5152a14dc1218915123a21ec066885501ae333413d8f048abb340c55183071536001c54c90490f422a744088aa70d7a14ec2154461951e2a4452985fb1526118454a855d000e0c1c6818a9915362a8c98b857702ba17e62318a788abb294c5478a910bf62a4c26580b51552369c5db867f1536280c27a8ebd1532412455189db0aba2a72230ca8f152217ec54984cb016a120c2fc8aa91b4e19fc50184608cff1f9c3fc8e3b154517e600383071a0617e454c45fb8cda275c3d1879f152a12e427684ff152e2a6c5db84b51552393c4088aa68bd317a41bd45f995222a6c98b85770a6e150a2f4ca71151e2a7c15c8a911ed217a42fc84f9153a1e8c3d0867f154644c455488111ba117e65478a7115223da415c85e9153e06645298a93187a2a5c27290dd12fe1e8c3d080ab0d121d8c418881904da2a6c5548da715324bd481745e9953e066452989cb1526192c0198c3d152e139486e8c5912fe19cc0558aa3199a4d4c44a422585720dec1128a9f03ca1a1c8bd89cb0ce6316436b422586f60ae45298a8f15223da43e18da714e2261c4e8861713ae2a4c2d18a9b176e136c54b822509ca41247838c0d15461c04782846311a9168e1bd84f520921e84413917a803f294c3e18da715222a3c3fa801f153e1f2c4b38cdb19061dec54a8ce7173602ac54b8c0521c62a4a112c2b914a61f0c6d38a9114e217a42d18aa30ff21f2c4b4896d1a8221547828a9b09d641243d08a9d2622209c11245e9951e2a447b487c31b4e29c454f85e9154e1a1c0f245f5974e2e622f4ca8f03321fbc64841e595221f0c55187f903c9168e15c8f070b3b13941bd441d830e07621bac02d01ce0dd41a4807686eb13ac01690dc81cf13ac3f4402d89d602a42d188270f424fec073882709d617a47248375005a38341cd84af1c520d3c2ce83fc81cf209c27588b30abe039c2fd841d1fe1168e054917a82871dfc0a1455d9be62a82054c4eb18ba02a421044999a6601da240c54b17d110866c9837a815313ac62e80a90fce209c41a842088f7081416a4421860e19840f282f78f0606ba0f2ca91153e2a3c7b488f881c32a4454f8a71151e3da40cc81da815319842758c5d00821e846e280e10b8612c44f384b30b3a227c00584210152039c843837a8153198418380f30bf604a408480a90abe419c0f284811b7a0bdc23d44818cc2184c240847b85aa0be46d7442188f610840308b9681c313ac3d080e1093215d42fa85f90886343a24cc4eb0f420a1c6e2866118ba0c1c3f1912509322a7c47c8a8e89330c1c6e284eb18ba198405587a10fc60a1c19593ad224a46744b38cdb050209fc17f931324890cae3c18ac0860f206c788849917b21cbc3d08679060e157462580e10655157624c881b060e3c443d082b50fc6157456c859f8f062a422aec81b09321f8c7888bfd23f612643f188cf0b3e3c445ec830707161cbc33d86790c6e15745498a711cf62a9a2aec4990fc63c44397867b0aba1e0c545455d9e22126440d8bfd117e3cb437887e30b3e1cbc33c87a1050e18dc003878315de2b041c0885106f60be43f085a3074a35842ae83fd1a85233e24c88bf15421f8c3c18b508b3f126454b87831e5d0cae2cf84af282617d2183cd75060e3c4424c881b17fa167c5ec872f0cf619e42ba8981119e45e47988f111aea206c24c8bfd17b21cbc2cf86790aea2604467940922f10c1e467881b1e2212643d08bfd17b21f743f08a4706560c1a798c7830dad35d640d8f111aea1262797c7e3162939ee7a0801c8933126473d877f22791b5e5478a9314a61b5c5384f2d8fbe1f74189808e9cf7424c59f849986f6157c40d89471cf63c443d089990793429424c80e707913c8e33087171eea390c0df91930c213c6e9828a53052e2a3a25bc01500fe01ec5d584b71e330d247324f17831e300278aca5f01422bd2788c4f506f5179e39685e7011d3c3e6638d0d9a1a3f2a77fc71d1baf2b1c3f04c038156300a2c6c58d0166128a181c3031bad17be68a85ee9dfb13f40014ef190321cb42228c6c99f3207c6bd808f0fb926860e480769043208438b8cf8881b050408441338ba6175c2068132905720ac4d04eef8cca0692385c70b009916462c883030f993b7635887c0878f112c1e3425d89da3a541ca883504ba00f41598eb49dab140c5ca4ed190660cfa75ec4f517b53aa61d58741122d3a9e41383328727198427c836b07ae0f6c1c98e8c984313d46104e7182fa3bfa646ce3709fa323246ac8d51189107620e8e709cb3196c6ad4e3789f238da3d6c2a9006609240ae888101a2215406c8633135a40dc13787ad05cd1d06154803318c21d0472c86329b870e546e140598a6e0162749c67917f12f663398bd89d1b4d6c5fc49a99d0202ac4d488d68eaf1bec3fc87569d1713f48234e899a2e422251bca371e85))) (q (ReplayFast.packedGroup 6 0xcf42f886f3050617a437885a50b1e2dfc17c83a310221e7c1838bbb000e2c3c2b782b30cfd15be19e85f10de6016414185e9000e2c7c37885a50b1e357c2ba83a310221e741838bbb0e0635342f384f90b3614dc2b745e7867a0a0c2f483070be21bcc6a6805917e2299c37885a50b1e357c2ba8bbb1cb629e455d40598be20a0c19e85e90b4a0e8c2c788110f3a1e7c1838bbb000e0ad427884fd0a0a01642f345f185060cf42f485a50b1e0e8c408879d179e2994141833d0bd2001c58e86f10b4a163c5bf82f910220c1c5dd8ca1011a2ae43468b0c8b4b1e0c6504595874617c219ec28316b21bc419e8a2e894715dc2a1433d96fe0be4183800715461cbc35e428387461f0c90c833d1b8216545ab80c30b4a2af414185fb162202d42c584a3120a22e43248ca711463a745db8e8f1d561cc417c943a8c930cf499f45fb874648642f8c6f11341134e41482b885070cf42ca8b571b820e2c90c87c3074612e45ca8e9d09a6136c2638ca715d62c4457e803d050516563e18594867b1f0c37a833d16a216563c18eaa867b1bd43e183a301860cf4747837b11463a742f8866b0f86165455d926112da2edc42a8b0f1e0a2bf454245f1818616943e1921907460dec4518e9d0af60cf474786f50de2334c1438abb1d561e1c7488f1719bd0cf637a87c31d560cf43c48ca6867b0e8c4148abb0f8648647c982b5050e2fbc06185a51146315474e869906790f2627a88270f42157c4cc894707920cca1d1c3a324321f0c2f8446189ca0b1423089b08b4b2c8437a8b1e874716941d185fb102232841bd89970f0e192235ecdc116422cbc35e8b108e5f2044046470395aa2b4c3798ad08b37166c57d45e78bce2baa2d2c3a30de217ec408808d0b491c066e08b21165e2c4455186bd957a1a366e5890e8b4b0e8c2fd86f1102216946af830708aa01fc227918c8cff2a845428b1f15760a2c19e46698f0e29c2329c56300a2082c19d40598de6166c58f8d4d00b22c3a324cb3716721bcc59d45fb96b217a42f8c661177e1e1c75543a3874619848bd45c3959614ec56c43a38b1e170ca0486f3074517a685d8b4a8bcf2b9c3798ae88b8737042e18aeb24322d641838b2f09b6163c0038b210a762d141c585e723062b540ae8d1b162217a40d4868910a60dea2f4ca870cf644fa2f3d21909562d622e1c6791faa19e4336858f0b861dfc59c45c38cf219b42c786f31c25163e5a48b570de62d422aed30116910e9e33083a68a831984305451f8e1e1aa2242c48520dd13a63c5851f0a2e03f42c78c76814f018405344dd89ca437226bcd9121b913363be8a90893b15dc2c089fa890b1ea48928307222d02063de80810f750e561b5867909f20f6c1eb84431d1909ee1c084cb1c2908861b2861283fb29cc5568279155501be03086e300dd07e661784ef072a3b2433180bd095e114c86b416b8cc20e9c03b40dd80ee157c2a0408d8fba1f7c18989c0803f03745538a71044a2a940468a9f0c922a3c1bd91bf003e2aa40b58ce5174a254c4cb87e7102a4ad48a5416b954e1bc40b58ca1036b204c4cb416b9c46314c40986a913463b149a7836b0d15007e1bd816b15320374553808d044a2a945298a8f15223da4538801f09ba3ab4725882b153505ae06e8aa7011a08945528a8f15223da45388007034a2aa400f8ead1c961bc436491bf141e4d3a06ec22522e90236112917304f608945528a5315222a3c0468a97099a02d406e8aa91b4e1fd450140dd81ba2a6c40a85e6811f023c6eb40dd952e02d42668a9114e2203425a8f950a8621bc29a8955212e452c32c8aa2811b1ea413d8225154a294c5478a9114e228544c389d1011a2a8c1248659101603740b58a9b256a057464a914b05fa0bec4a9895512ae350448c8855135a06d40fc81fd02b215d46a991cc83fb0b9c70b84111ab507e6405865903fa331c3788ec9221d06d65298a91153605745518a15130e2a4c2428243082214f43d6416b902a42d4442816b158d03765488225154a0234551880b14e2196424e827b14a62a3c7b48a1513a22aa46d3801f212a137437887030e022a6c06e855d12a6252c4ab8c6117d621543e685910aea01b444981b5152600cc31981f9199a004c0c785fd0d1a18b20dac3950be23e2c31a40dd954a137c26b8a93152a0374602408d893a09ec1128aa5007a294c5478a911ed229c42748aa9003e137454d81b509be135c5498a95072a19a404641b5951e1bc45488aa90fea369c39d8a1513a215744a9894b11ba2fac5fa85911d422a4c019865d04fa063c110897103691576696877915263b2454e44dd95221fd453884dd0ef640bc54a89671906452c3bc855d153913a638b8813110a31b224ec27b044a2a945298a91151e13a454b849d101620044068aa3154e2a6c87487f5155112765478a53044a2a9445c895715223da453887790ef62a7454a91730aba452c49284b90939157632c86530db22a8a274c8b912ae22dc4378a9114e213346fe87770aea162c5538aa918762a8c32c880b229509ee1128aa514a62a3c5488f6914e22a640038aa90fea09ec2668bb7153613a445c89570ef21dec6968a9d152a3c2454944e9951e294c0038aa914262a4213dca97044a2a945388a8f15223da454c80071552007c3788da714a609ec2ae8a931d4213a45518c951535) (q (ReplayFast.packedGroup 6 0x29bc4008b3515e2189c58b84c3151a1ce45ac865b08c631a42f88e808e732a3457883bd14de00cc4008b350c4e2c5c261873904d24ecc4d18351076a192c28f8b4a8be317c45a5473986ee0e0439c8b4a9193364430543bd90860ef2442cd911d890ef64428adb01e62d64400837b15522a3427e8627162e2bc459a93ad05962c9c1de88bf913e01da1dec5350ac60ef437888b0913f124c24780a311272dec85142cb89fa15546778be724f22dec165834b00ed2216079837b155242bc9d646bf8d7e3ca240dc7e7110a371435fc68723c9189e40d86bf160a2aa42788801253e2d7c34380f30d1e1e1c5a0937106c6269431348858fce3714794462786c6198436786870c4d206e40d837a90871a1c95040cb966a2d648f280ca9037139440d90dc904b41246ab82b89037364489b469b89ca1a6c7a1480195521e145ac87f58d0e4eb23f4c6f1180108f65a08661047a41223d6cf9100ed1e163c28b410e7603cc950882718a604aa3c2c73b01e61dfc2e38b5e8edb3c9c1bd444d8d521ab422683f885071bc41418bdf0c551d8e68687548e7b36e45f4472f90623eb2381c7c315222a7c54b8a991b4e29c43f78cb31f311a6629a8ee28d1b03c459246498a0a40b225fcd9d097d160e4768181279220e2079d13701e61f8c950418191da272c41c82b3007a0e52079c6bf25422cd45828b590746030c0798b4b0302160c546879106e22bc458b8e210b2b190c32445839696030c59a8b59074619142c18b171c42165457886498702130c6a34595874623cc5ac864515b6092489a8b41158639c414d458396b20b142c18595226e17ee33c836b18b203ac843458395b62d2c3228b350bf62bc20c0cb5301e62d2c0618b35160a2d641d18a6f0c922a34346869915e2160c0c04699960a03cc5a583a316b2030c5378649007a1652346c3a316b2030c5378649007a2a345938b3519922bc42cac595155119263c8837115e22c5c71090008b2b0e54a18458394de2aa4151882916962c1458b8ac325f624ac3c388b91682241c47684dd015625fa079c0f316090de605980af108503ce0798661226d03ce06183a30b2a479456d8b3516b203cc3c88afd0b722bc458b8e2114de118c0ae8a791585060656d865b131205fe284894281e72d646d5817f18b2139455482b90f0e119c5a08041074e1e3c621802b06da13945e685bb027e03cc6b8848d061d05fe5618b27166a38845548787168205fc4eb8c8d057105fe5548b1715b62a341488249149a26fc5048af11af2196c4c484c3077a063c49e853d0a72033466d884d036632241bc817f0302160a2cac0c3105230945f78e3718aa1e745378a8d162e388425c9367226e241445c8d79031e16522fdc7d5158517e61d3836e8be30d442a043a385060164183929f07451786732801500fe464a1d1c28300b20c1c1d18b5f11460dea1f2c37b067a45ea133c78314e101661f2826700b21bc42f090928b370ae44eb456f80fe01ec22a876c87cb1bc41d180590ade0f942cd85f1050644d45df45f184ce016437885e18b2e390a2e1cd5f00e22dfa1f2c05904ce44f41bd833d89f2439a133c6f1074601642b782670b36500425586f107460cf402c856f04ce166c8c1800707ca170c2f88b3315de366472e84c3227a390c1bb849f120217e446e873d1b9a17822fccb25166624044268d41122a39644bd8a8b0b7214fa2f8c2e90be21e0c54945f18de20cf402c84ab04ce001c1d1856f0b36460c2e18825098615dc29d897b122a21346da45c395962b345628ad90b8612742618111122a213424f877f06ee390c56743e5867a12ac13380070ade1bc41d180590b36460c1f285e996662bbc5608d9914da048c2fc43e589560cf42b78267000e1e0c1f245a5898637d22cdcd5f16fe052c1e584548b1f12e46b58a5f1596203c65c4509855200cc32d815d09b6118c43f8bf71232036474083ab012e329218ec65b0c5618b41bb818f0639099e19e828315e21424546865b04ce3a742b78b170986118c25591e515b601641d186f11586163c53784fd0f3a3aac41c878701862d047108e4306ee3994733849e8b1f0a4419e865b04923a742b78283162e130c231815d006602d41c480d7018621f45af8d41234232b2284c26705062bc474e856f067a118c25591e515b601642dc8a6f02ba2b0c1c480c30b1d0e2658b8e2114f1099e1418af11d3a15bc58b84c3067a12ac8f280590de22c1413380c3164e388446481110f0a24545a0884d1c860ddc24f426784ce12ac2b780590506450457f8839068a1422133ce9d05062bc425591e516a615bc02c833d07462a341c480c304ce45021c4caf1151a196c58b8b271c4223240888913122e22246a085170d220e22133cb1709862b6c13388391d520d1453744ab86f6016414183a30956309c1598f930b1f2aa414193ac89570e8c02c8c250ade0cf414186f10b1e390c3168377031e166c14384ab0b49179e2278d5e8b4b2bc474e8a6f151a2c5c561846309b6196c01980b50502237c1db459b874601643788c250b1e18b40c78e4306ee15bc19e828320924ccc25c8af11d3a29bc54684630cb600cc1db88d7170216522c7c2830b1e12ac5544595962e4b9c561458f85061bc43c3847d16810c761db831d199915be2ca8059867a0a0c37885e90b4a163c408808d00b2) (ReplayFast.packedGroup 6 0x210c52284cf14921a1c5208ac7143a17bc52687f714620bcc4d785c71422345451086430df638f451687e70b16208c50b8a251c0228322f7c843148a133c524868714822b1c4e18a1c899f210c52285c7142226d44df8a1d14820acc34084cf14621fb49998a4c899f210c52285c70bde2842042c843148a171c5088085099e18f452485ef936a26fc50e8a4126e617ba31ec0850fce220c4218a450b8e28443438bef14821fe450e44cf810a220c3e185c71422210c522866f14621afc3f682b31f262922043c28918f102165468a151086291404285c7142219bc7c98a1d010e0a2450c4389976e2862043c5c71422210c52280851d6a12e43378f93143a0e245188883010e022c2678a290ea2176c48e885524120bfc50c44cf8b8e284442188051489021644185c71422210c522866f011202140438287056e0acc50a8a0d143a286417f8323118a21ec66d8a131fae28a40c7863d06e22f545188a25099e45aa441c5c71422210c522866f010e022c526830714622b6c5238a491022220c506837b14323154514875114f12b6e4218a45060e28c42e38a1115b6309c50e4adb90862914563880715e1229e17688a694731b6461a843a92ef138c70e481f98de0dea047c81f19f235ec38e808e9207419c75747f5946215dc71a47518aee1604685464d8cee25da2e3c7f506f60194033804500d2010c0238b171356291c5248687148219142e38a31060e293437d8a19142a06643268bb30c3d171e5238a490d0e29042e387511a15171e50a85c7141a0a8c56d45c78b8e28840328067008a01a40218047162e26ac5238a490d0e290448184c314520b1450e8a190eae1e1c5268d371469240e2e38a2100ca019c02280690086011c58b89ab148e29243438a410c8a2cd4514890314712cd627e85c714420194033804500d2010c0238b171356291c524868714821914042808b058a287459a8f2b076e0d441bb90870966037c50c87a10eae20445264adb8b8e28840328067008a01a40218047162e26ac5238a490d0e29043228085010e283426d8cc91452139486e8b4112fe23840558bb88b8f291c52485c7149a204450a837b11da2b6a5a9c8111945171e2e38a31148e29243438a410ea31fdc0328067008a01a40218047162e26ac5238a490d0e290437d86451e1a24f466b8ce51431171e50a84ff148e292441385f10f420a1c58b8045008e0194033806900864fc44d58687148219140c185c70ea12d2e37d876296832da47954b3591c2034450c864d80ca019c02280690086011c58b89ab01120214145864c964f1e0c5244b179086291450a81a90f0e28d43308b058f2201da57dc35d091d1d460228069008e019c0218065135e02240458e97019a24f43bf8a490d0e29041d186b30ea12bc6524868714812b6e034806700ca011c02180450f0e4fc24dac8070fde26d2563c7f9101e26d2546ca49148f1e0c50a4947853a0c9228fc6c70a3d241e367934f0c4e268c4a348938fee015a421c77d14291fd650a877d14891e4678c906a830b3c2c0c246fd9642374c58846cd87ee3e444a08c968b6f04146684483a11623e2236c057232a2d721c4c8270f3d015e02b837a84df182c306836d030e3494031405780ae09bc41392a084df015c27a826f0f3a19ec89b435580ae13d49ff826e847b13d45ec40cb81962d0402b80f38a963592065c0570bfa39248a0405784de2cd41aa884316b203cc8f080570b7219bc75a823d0f3a29bc57e8ac3056617f43f38adb107205743c88af108c60e2493c8f031329015e8f0884301e609bc0658b410cf6015c46440cb88da2d2c8f0884301e62d641aa826f035217f431c917f0f2242bc57880cb120e49e47818531020a224c03b40cb962e0e045ac8b3508c6130c56d8a09149a2c9c71080cb2112351c0aa815d12021bfc37e8ec288db4784421826f15fa0dc433d914086ab2aa43fa8aa906f603cc1aa879919464eb21aac35504de03cc236837b09f22bc459a8b5908c613f45378a4715b62aa414f815d0d7e19bc01f8483181e139425c85b7218e20e4561818f016a0e2414088b708ea483c48c86cc948f0d5413782b30cde3e4c950435586f613f41aa8aa881972cd45938e212112345c06546cd8aea032a1aacb4b14de2b0c25c8b350906139427c8c0f15e227ec48886cd15b605743c18b5f0d0e03cc065857506aa3882366c6cd0f062d7c34390af01e527ee1c08e0a93cf364424b43cb9632200c5904071879601c24edc2b31b6d26fe40187eb136b29341838a30934b001c4f44999905e38ca4c4d21f00ed25ee27c8d9692e301dc1ae80a50929251e5c28076920f001c48392a0924b433462349078aaa0dea0cdc159015e066a47ccecf08aa14aa46fc60b26061bb246ac99706f521d62a58874919f15543df4801841a1ce6093806283cf1c5435481e71c2118ce3e486330f951a365818a6d15822c5405a84c112b21a32338c8351f5118ce68e8b6a848b19144b3896919ae350488382451715189e9a786cf1346182c4da86ac8be319e4338426f900209bc89b884301e60dec33c85830d9e2fe21dec66d0b2e41aa137caa906f609bc3fa80f284df2a341de8a6f05462bc40198801166a189c58b84c328621e0c5af8687215e1b3c5ac8adb23ca17c40ae88e11102034442a80d90c6609bc72f45f1877a)))) (q (q (ReplayFast.packedGroup 6 0x27c432a80250042274478e889d0f122784272800313fa0dd428489ec8bdf076c4fa83e717de27344e889d50712076c4fa83e71d2a27744f88655030627241518f13112a2e0401280230501060e0ed89f507ce3a544ee838913e20094010802309e227544e885ef139a0a2c0c145ef8cde4caa0c1c655030640ea1f3c38913e2076c4fa80250042008c2e18687105227f44ec846713ba193c1f388e713aa273414884cf999a321414043e78b861a1c4fe838913e2076c4fa846713ba193c41489d907ce27b401080231392136c0ae8e3911c2220406b829313a911d62f789f087cf209c2e1438983b627d433089d100ee133c3c841db83b627941c4847507ce18dc62a89e1004a0084011879f0f3a0a1c25c84f11392275448589d0894b1f7c3ee916713810f9e8ec892b01a218b44e883e723b218b44f8892b117224a45fb838908ea076c4f284a51b4627740ed89e5071211d4010802718ae1e844f084b91d4518b64e8892b11720e2423a89d5131e0a1c1458d8f139911d64e884750c4b1df45004621a09a27522f7c77f140911d64e88475141212a640884a888eb274425489d108ea27340128021004e1a1c41489fd13b21bec322829d0c46179e5d98ccc899f2014254c783140911d60ed89e5076b20142e141db899e28241da81db1022170a0edc1db13d2008c01383b50b3212a448288b908ea1e7c252c287131d0ed650084a5076a18ec4f8864713ba19044fe84cf1412204c80d45c79d62061c2b144cf876a076c4f480250046009c2c584a912022e9449689f9099e280432086470c7627f44ee89f10d8e258c1bd44cf83b627a401180270b1612a44808ba5099e27f434385c3940a1e0c4e8446f906203e49d9876b08de3f3c35343b583b627a40128023004e0ed450085991eb212a22ccc58b0aee015c18389ec876b1dec4f083b5099227742cc877913e1166625c84751ffd12963bb8a04876b009401180271eb5076e0ed8389871228020edc007141211d430b80250042009c5f484a509ea4be42a583510b3227f437d81db1392170c311892917ee171c502877f13e23abc4ee84cb0769171e5f484f5104e1cf22e1c6390c8627c475789dc83b711d401287a713a227544ec828903b516666cd8be8894b185c5f48007141211d44f68581094a24044268ba512ce133c4fe85071392131c2adc9d5004a009c6e489d08a0f13f44ea904711b22762267c025004e1892252c007141227b42c08023004e12a223ac4a508ea2742252c389140218dc01280270ce619e44fe84a513da1d2426744a58712280433c89dd0ce627f433d8637004a008c01383070f0a1bec311892910de12944f08c9d0a0d11d61c48a010c6e185c0128023004e27c4310892912562fdc43780d108ea27f41f3868513ba12944f084cf13da0c1c27a8a090efe2814413873d0a0f27a42c584a8899f27742618e38894b126c25e859887cf27c401083e688eb27c4010868107cf273464d89d487131df44e842859702263a107c4b51535077e31b860b16c107260f4807702020fb4031417196421a1c591408b9e92278a042ca3f1629019647283e6808b019402285b906f501963378721010a309c18387e7230638ec77883fa808b19bc39080850c5a01940c7862b06ee0c1c003808b008a2c545998b2515820224553404581160c1c3378721184e18ac1bb862d031e0194003804515962c645838b7915662a640ae8069010e15d417c8da8808b022c183866f0e42309c315837700ca001c022886b15562ad4558853b02ba131c2eb8915109a1292022c08b0cde1c84613862d00ca063c3158377060e01145668ac901122a42022c307008a022c33780650a76128c51d408b8cde1c840429144811315dc03440858c56179c2e14069898e3722033cb33164a2b645608a6d1a922c52032c7211341011e4e090f4808b19bc03b8a9b008a015c39085070b864ed2022c0770cde1f0c0228b0903921c3c57e837a808b011c1598044808f011c3e186bf159a019458c82ff1156259c66d884d1506489433782850972374c1bb8631031e156a032c0f10b72298454d81711569011e24d87c30aea3884078920f08ea149a022c66f0f3e1f9c24d87c3008a15d471080f113ae483c691825f041e077c2dc803e808b2ad40228967109a0acc75a84b906f616e46658a60808b0acc337933300ae3ad43e486f10c5618b41bb818f06f612e42dc84e514c22c246e48a9a801f010c00780211715010e50a8b27108629141bd8043145a030c2aa8045141a13f445f40458bde28a44218a45008628b41bd80c31946209c5188e3d143a0e24685404386f617bc51484cf00ca019c02280690086011c04289ab108629142e38a11011628340448a4d060e20445188737098e288474487f48113022c506837b108629143438a410bde28a4267806500ce01140348043008e02144d585c71422377c2c58089144218e427c8a351432276c05a8a1d13162852045c37b108629143438a410b8e284415b84fd0116293404486370f45022e4218a4506f613f42e38a111022016a044c5ef1452133c0328067008a01a40218047010a26ac044808b169517be4218a450b8e28444028a8c899f210c52285c71422133c524868714822b1c50e82b30bde29343fb8a310c7a28a42758c308c7b0194033804500d2010c02380851356) (q (ReplayFast.packedGroup 6 0xdb42144295814604b2025c809115e136402541ad92d23504011403982ba0a5405a890f14f224144378463110222e44aa80d70ab60a048428859035a00e21f5c1550bdd0ce61b38ef483ff0f740ff8339057646fc1bd85550a6214ac76787b907d60db421488bb24f242442228ecd09ce11521f5c37b214a233a19cc1ff0efa2a643bb878d07ba0dec2aa852b237e1b4c36c811285771df454c41ff8f1a45ca0d2c6fb08721f244b3896519ae24bc30e84331c0901e61d18078828f19f42e3832680eb069403b810700ea1ea42aa80c31d9e14bc88183eb0226051c85286e10f7d069603b8c7107ee3b3c84581e9128208441ab407580ea45ea077c075020e03bc8c2852e827f2d3c550828f1575038e07180df092903be0d2830b00ee041c09f82bb1d9e440c1f58497091e051c1758fcd00ba07fc05280ef06710aee03a9184834b0c2c03b810707ee3b3c82f908b03d23f3203cc079169d01d603b80750da603a65c292911f2101d61b2807501d2041c0d28147203d06969818eef0349051e03d908b03da3b3c24b835707d61ce203ac10700f6051c845901f1d9e364424b807507d60fdc03181ed024e0d5a0a3cd91020e051c981867b034b0e84309821108f5051e0038875020e052c1858d7d0a5e4c0c2aa86610cf219cc33d921b25a24acc3c1916281d3041c0a5901f1b224c0c0d2814b020e407c15d8d9126063bbc24a830b0a5e051c09e8875124a03a43b3848701d2143215dc1070616052c297901f0912123498181a50cc6155c777804105764b3a2abc1070a5e155c052483f85de20fc0c48eef10834e9c3d98dbf214920fe9d387b3276d208e003837b22e6208c2aa93a722420bc485282ef1a560db42f284f711e9208e1bd88cf22e520865988b13224615dc0038b228ffb2c4c4db8a6b13de0de4619429985322a249748abe868f2b3c5db8b2885cb1bec1728e7680cb0d1c219804f00c91fd658e8c7515c109ee13d8ade8f8b0b6c519412b9cae19ec0954685952e2a4c61e8a52833706a43a48057138a066c0d489c50ffa1bec342478b97022e62260c4c108e91e1659d8687167d1dae25384748c2b1bec0cc82910c2a404c65990528ea32cdc5678a810eae2a72234cb49162a15645928aef08d22c0a3a5d19104511d26545873d962a2bbc61e8a6c8e1b2b9c5868b1d14ca02d426589588337015c6f888db0336066402b936b0fd6162c6e08aeb2252132c87f87c510911a160cc90610f91066e54387eb1515010e021819a848b010c71340038006010c12244e98086000c27443798006010c1bc41338006010c09943018006010c18046558086000c3c541538086054a320c0030086211231ec04300061c322fbc0030bed0b0e02180030585148e00180430a4518ee02192228c73000c0218cd88c5b010c430462580864e7a310c0030e9517be00180431e9d0b8e02182e28b87000c02188f085cf010c17345998006010c5eb455b8086000c7a2450780062232267c0031c2d1306001883e8977000c0218b728953000c021886c894f010c001886880db000c021806c809f010c02744a18086218a24ec043171111d6021884087cf010c50f43b580862e8a1c4cbb714a50d0e566849d15910a166888b430c862ba213bc27712cd09ee5628bb714b109de66b884d04f64d5453142638c96144a114ca8b15822d245778c1d0c9621420edcab51556203c4038abd0d0e2b020c1c40d096503561a1820b045102867cf82771f31009e32f88c8804b4cf43e082630ac5008e32b8caa804320bc2af85cc800727443128023004e000c4f2802110960f9c4f6802513c212ec1c44025876a27740ed89f513ae0a1c142802183b627d41da89dd0cda000c4f28021004621dc0c189d9004a345461087a7139a27444f089c9260a028426080d4804b060c4ec81db13ea0ed44ee8025103a274471b878913c100964e8818313b20dec00189e513da28242c081db13ea0ed44ee866d004a009c61289c900d227520c1c3b513ba000c4f281db13ea009401189d507ce27b44e88289050222dc66d886f12ce060c25d89e11c6e12a446c8a088307008c01384a71f2a16040c143e783b627d41da89dd0cda13fc5ca85c2876b000c4f281db13ea0094010837b07ce0ed426184cb13da272479385070b7227644e68475112a333414e89d088eb000c4f283b5099627241bd84c313da3c9c4ec84a1141200945c0862113a10ed600189e5094228241f3837b0752076c4fa8023004e0ed44e485b9139a196c23a89ed0b023ba471c447587ce0dec0ed89f5076a27242dc89cd0cb613f4012802100463c9c4ec847520920a1c26789d488eb11d423cc3c906f50ed62508a0906f6000c4f280c5076a15d42c5858113d227b42a58ee108f1141e1bd86371146170a250c3e706f60ea400189e503b627d40108023004e001c18389e913da166426184a11202241446e88811c72193c32d89f1139a415c61389d11392276414f8e6e87cf0dec00189e503b627d40108023004e27f475e89ed09860f9c50480071032340c4f48efd050e16644e484a1120a220406b815d104227621f3c00313ca0dec0ed89f513fa3af44f684c30cce008c0138581094e21344b3850713920ed6001855b13c90e262508e9f0b32060e4d28a08800717bc4ec818313920ed44e681db13ea0f9c74a89dd0712) (ReplayFast.packedGroup 6 0xdec5098cdb12ce22ac7cc85751532152c2954485890a0dec3c18a910c6e2a6c39c8aa9000e2a6429d87710f060dec31b8aa320ae139462c87e915260dac77a8977039a13123f4c37b09ca1e0c31b8643095a2a7a3b8c37b20ae294c54b84a3151d1ce654d905714a62a443e18b01152e2edc54746ff86f6415c3c186370566371c9b989db1396316447484b900ae1b0e5498a53151e2a6c54b8aa3096a118c665884d122a259c041895d15321bc402c86d30d4d1a464038a9a8bdb29a45888b21157a14ec251459195c629fc32d8b2e885340bc66e8c7e87f729c4549865b1545058631b803916b60fec5a4917b08520584545864b15de137e7ff837a82c318dc5a4917b06f6415c4ed81e316ae190c0b044c58302001c2b841cd86d6109c20f81cd1d61078e3ce883103c510a601c8b5b07f62d244dd837b097213e427a84e509fa2bbc5998b15183a29b4325864315162d5c6e38ad9154e0a7c5608bc513f633d4003881910ee0be417e8b2523ee022404c87df0e222d441f183e107690fee8bd803916b618dc1bd8aa7045a415c1fd89db08422f640f1cd5d03c510861bd83dd00722d6c55383fb21ce2bbc4ed9049050e2b045fe87e720ae29b45ab84210ab210a458a843319e910a61bd803916b62a9c1fd89db17fa415c3f390e716ae108424c8838883b082c20e442180722d6c1bd8007060e10842568b148843126c2f443fb86f6415c53684b909f213d42728b15055a2d5c1ec8ac107f6001c61385e887f72c5405a828d16be44ec6658905109a22e44b382810f92063c3f442ad9b8e2f14150cd0310321c5c79186eb08860fea116c6370841081e02e8771040e2f2a0ffc36b1cc900e63c6803922e506866ec934a80731df41bd91bf0072068460d8a9a834300e43be837b1536157c21487bf0efa46fc1bd80391536157c2148ec71542404455482a114a62a4c4c3822d18b61b640858aa31d56195c0d08981099906863f881ff055a1e4c4a9894b1a822fac2d781a10b221952214c77d0542294c01c8a9b1526261c11691bf03fe0dec16b84290d62316c36786d90f66042c17a812715422a8c54888b307c20f7c32b880b055a2a5c3c989531296255c6a08beb109621547d2858d155217bc42b44298efa0dec01c8a9b0abe46fc1ee87b9214a0dec1b684290bda0dec21ac06100be34aa150c77d00722a6c1bd80dd237d08b601c91bf0efa0dec5498a9b09be03745294039a37e1df41ee8039098a136454981ad86f61df41168a96807346fc3be83dd06f600e454b81ad045b01dc1c68e3e835b1bfc3f3877d07ba07fc8df8987152606b411684350a2215ec2be8aa916e2204c5488aa30cae118c2ab8aa107be0a844aa86c312321a442ee815b0e710a863f382a08d87118c4a989551a8224648db85228aaf0dec35682c71d8e158c1008884845b1df41ee81ff237e2a4c0d686ff0fce08b455086a70d5a1bc42ab8aa3102620b45b2870f15522a7c3e48647124d155e3be8aa115261f9c4c387790eee195c2ab87c915522dc41638ec70a6a2d94025455788c6195c4b4896b1a8224643a681f7115e39a4361853d009e24ca116c77d152606b437f87e70b821e341168aa90aae20b45518cc512d6246445785352241155e3be8aa915261f9c8df878d06f620ec5b28557004e2a7a3b3c3410c15155e32389271b4108b63be81ff152606b437f87e716e2204c5488aa316ca195c1ef83e10f26012c641853d0aad06b637f87e70efa07fc8df89870f1a1ac462d86cf0db2042c5508aa307c20f7c32b8739035a205c5488489190608b239cc9870f1a15ec2be8aa9102e2a442f780e500a91bfe46a91be835b2a8c4048aa115523aac0d68cc48c031eec852860106f511ee33a8eb0886f195c5494039a37e0dec1ee81ff0aee00e4426849f08670ddc6a142a18f1a08b60728792807307fc2bb91bf0efa0dec4b38039099a08b462d86cf0db215a417a8aa115462024662903d155108b601c84cd05da46fc0ff896706f600e426689150efa207c551822d10122a4c69a8a9f087e2634554422d8aee1df45518809022214d46058ec715523aac3e44039807207fc2198535101a259c2bb91bf0efa0f741bd847b045a32d455490a50f921b6c37886a725dd08b6219840503fe14f401c847b0aee46fc3be83dd06f62a8c21b8a931a6a2db43708ca10efa0dec69a8a9f06d60b5c29a880d122a351c1bb82a10cfa08b4529825302ba3772150c80d063224f44628a7105424032370c36b11c600ba21bc96703fe15dc3be83dd0aae10dc82e83e114362aa45508e41153d155e48a801902aa195c4c3893d07ba122431c86f10d221a9c550447ba13e46fa01cc1ff086614f42028535101a24542bb91bf0efa0dec76387bf0d62316c36c898715422a8c1f08489152611ec0518a5302ba00e42ed4489927a245432b801907d632a201cc80d0aee1df41bd8c5b0db22a8c2318a9308f6028c5298039151d11ee193837a8867203448a81ff0aee46fc3be83dd0bae174c0ae8403085a10cc529443986da1b8c2144433901a24542bb85d308ae242428d80fb08660bbc84f837b0ac642941b6825288671df448a880d0bae053c4c385d308ae056c9a6896706f610cc0f786e5093a12ec49a8aa9196e2a8c7b08a931a6a2a7c5b686ff00ee351c1bb8e3e8867158c14a8c5b00c6))) (q (ReplayFast.packedGroup 6 0x13a43c38a99077e294a274ca6326fa0cc21c4cab715562af452a8a7310d617fc55643319636306455b429387122a420b0c37b06820f7406e83b306f6228c34380b70c164c0c30886b118b61b8c367856307463fc47718497140e01dc40080a3097238fc3de83771ede1f9c40880571c421f244b3896919b621346a08591093e1bf46558ade81bb0dec8b9803924220a4c98185630c161b6462d816107ba125c5038077014615fc1708a6b0a1a2c4c0bc80dc852700e4908834106f5058601c921107ba0dec0b0819185c201da0b0c039242245cc1bd8abf032236444c0882106f631bc305930318b6158c05182f50f7a205c0b04191a42245cc03b837b06ca182c515849682c32cc45aa8b1316ba29ac4f78ccb109a259c89087431da5037601c8abf16ba0f7456b91891426336c4b3928511563e642ba852b1645011e2738046816f05842ad84e9016e316c1bd85690072064436c8b550c6e0f7406e8007102a205c5918077157e38fc1b28c1f1cca125c0d480a3057a2d1c3218aed1dee0a4a15ec57f1219037601c819116ba0cc401c8191016e05842ad86d916aa0dec274883b18362bb432d8a890c862d1c5528ad70c6e0374535829f007e1b3c5ae80790fce2afc8c482bd1922063c67690ee866300e405b81610ab61b3c36c807906f613a43d987e703222d545a78c5b0ad21ac455283dd105e0c0c662896712ca336c497869703c2170c16a8abf05f20cc49148077052a38fc53583972221170e1bd811b13cd156e31b8459016d0656852836d0c15064605b81610c6e0dec0c8819509f223b475787b10b8d06560b083dd0c6e02dc1d984e9032a0dec22c87b11ac11166464837a87f70dec36788c887670dec2aa80c30a620b24763419586f6058431b88a3016e064422c83fb0d7e015c82b83711c42156c4b3819519b616420cac63702c202dc0c883fb00ae0dec45184590d7e0dc4710855b12da21544b5891912ce415c57b819507660e222adc45906f61a1c728927b0d9e1d9a1d9c37b016e415c25c887b002221340b086870c6e228c1b884590ab6388402b83b30c421b3c759860b068235621c4ca8f07122a5a1d9c37b02c218dc45183711c4202dc22c86bf00ae1a1c1d9855a8b2329845848ab5016a2a0a2add2470d790ece0b080b708b21a1c93d89691a820dec31b88a30972415c66783a310f6004442680390b1e18841f083df14b23acc52a8ed719c2149417f85ef076513a61bd8161132e02da1fdc161016e0f1669b837a86cf115448d800a86c7347c2ed419588b20dec82b83710c6e228c3438a57159a2b545648343158a136c3218ad1032a34dc02b419586f6415c52b91e715ee2aac05a8ccb120a213445c8967050231143e4419186f6058431b80b7032220a43ce8e65090e42820c8c37b02c218dc4518687016e064401e83951afe27120c8c37b02c218dc4518687016e13f41c58cd3178e0a1c02b86bf0322126c07589c50b22241c2c08d79074649ec0c789691a8207f466f836714e903ae1bd84fd0d0e0dac1ca80eb092906460b080b706c60dec31b88a30d0e06541e281910b2202e458443c587162b2453a80b906cf196c56243638c6e0dec27e8bc700ae1a1c1c583fb191a03820cac38b14e62ac432d80b9155906461bd81610c6e228c27e8bc70d7e015c66982870d0e0e2c05b82ff03220ea432d89c514f6241c5da8c43074633dc648898b031e02ac5f18e03179906461bd81610c6e228c34380b7032a02e40c88a76832b1a1c1c58d9d191a2b7a0c8c1610d0e0e2c124863706f613f45e3805705fe334c14388a3016e02e41b18bb513260e8c5748ae10f9632444b6819510aa1f14640831f05b2195205cc5fb072902de0b087a90c6e00e41bd92110d0e228c1b3878516522a742428c0d150230fc27c8645178e1e743d18b3700ae1f9c4148287078a45bc2ad8ab7016e119c58540b785fe1ea43c289a707ba0dec2c088d91316337c4b3896512da02dc05c8191032a2134444885512c21f14191831f093e053c16b82d90b962f9c58d84e90a362ce407d93570ac60a54956455b8d0e121431b837b181a13e43ce88291aa912161bd863711460d9c59487a90f0a0dc498a848515ca190c2318b370b72298c55b94290a872ca45678347101e057402b8a79000e38ba242c37b114613e49c58737178e2adc5318829068e015a1b3c37b0c6e228c343878715462a6c3278651152629c427c938b06e22f1c7fd8a8f14a64c5402b8bb715210a4e01c8b1314d602d456b8293166220840b289ef02ba243c53c8905085a220445c855b21910d562b386df06ce47c2181cb310aea15ec6618b22845b08b432889de845b2a1c31f8b4482c345ec0b0822d22e90b861cd8e3e845b0f740b0822d0dfe0dec82b87830c6e2a445298485047a2a6c10d84e5152e12d454782df900e2edc2a18aa90a76001c54c424d8f0612d454b837b20ae294c54888070f56150c547421b86f6415c3c18a53152208f454d815d100e1cec4c381a90f4635741438a8f1b4e0d545db8a970436336c67380ab179a15d4455896b12da246442a8323064236ec16f82e10f56057470485d7080610b426d849d0b85086e40388c512ce0c8c19083030f962fd410d82df00da22a4126448586f608b482b816107ba1bfc242856189ea35942b080a50a97364424a44c587ba) (q (ReplayFast.packedGroup 6 0xb2e5a7921916aa379458982bd1c562cc215ece310e6907c60d4803916ba48448b980dd164601645a389b7016e0f741bd8c1b060608143df8ec70f7a1ac462d86d9169e4864931883b02162d541ef8d3f1b66259418c8217125e18b40f88696840b19f42b48204846b19f477b8977040b316c2e341a18df63c3a0bdc5b10721044e0cc842881eb018461b40b18066066414b80b7207606dc05880ad112e22545e98b811f4e33940d0869302f6190206ed173007248441ee837b0aaa3d3441f8c5b119d016601c83dd06f6037402c917322ea4844332865f01ea2c8c2aa86290a5600bc08940f58072016406e92110cbe2d543328a890cc62bb45529173016e0f741bd80f5169e081417082cb16620af43df8b7105ae2b5c1528235127a22b44f3837b012e01dc13a836517410af61bd8c5b0c06123c24b807701460af471f42cb86f60b2c85542e186f6081407a803900b20374908865f16aa19945449173016e0f745ae807905c626041708ad704920c2c58987631e1e115c358843925150c2e0c8837a85c700e406e80592422197c07a8b5d06f608145a78b550cca2a243318aed22e60f7459883030fee33144b48d410a0239ca170c98106f61f9c94287b9059705e43018496846b09241b48278840b016401c921101ba198c32f8b550a6a0dec8b9855f040a1f9c03b803916622bb41ee837b1c7e0b841bb8b1316ce208472a420586f645cc4cb921081eb00e402c80dd242219948b983dd06f600bc1b690a501ab3b1c2b493fd0ac5016606e837b0cc219b4337866722f6035402c879509ea13f48d58add0c9e328c07a405981ba198433686670cde185c06a82e307ba08148bd87a11022015c2d191ab212613a4105824900820dec2b68f6900b2007c4ca87870c9e2b94531902f0a1225aa02cd17b0f42204402b82ff0fce168c8d5837b046a40bc3e5864f0596016211ac2ff12ce25b466d885519ce1864191420581ba19848bd837b040a0f248d5420581ba19848bd80d50f2e19bc333816d074615b41bd8db90c9e185c171820b212613a405b85c1046a1ef43dd85630d6208144078cc712722fac81780570f6e1cb42b78357149d0b8e7f28e78846b45ec1bd8f51214a159c247416d99460dea07ac20b212613a48bd83a3251a05b435880f50d661eec5318acf05ae203c13c88c71cbd05b610580b702da1e1c5728a63159e45bc23184db02ba203c215851106c505b654e8a9314a608d454840d581ba1984333917b06f620a47168333235619bc33680d506f645ec4148e2d215e38f4105909309d201dc6fd933713861ac46c082f90616015c05280bf1c3e4c54608816d0cfd03568bd837b105238b43cd8dfb05da173499b80d5065a0cea11ac5ff0a2218fa0dfc3891569062e59484630a8505868928307230503760b080dd06f645ec0c58527037e13d45ed82350f0610841f284b6846b058406e837b22f60cf41bd80dd02c2062c2938c21152206fc54b84f517b60c1c892805722f62a3c6d384c514a607d682b84b6831705848bd80dd07ba08d40b0917b06f6062c70d80070b8203741ee83d9067a032c171905703ea2bfc21084b90f061b0a1ecc16122f603741bd83d9067a07d46bc43d982c245ec318941d0316170406e83dd06f60f6421087831532001c47c85832116464c98143d989560dea0c5c16122f603741bd818b037e12ac0df80dd02c2062c8bd82e386f60cf4156ce6506ca09340d142678e461aba126c07f00f62eaa0dfc16122f603741ee823483170dec0b0917b01ba415c0df884d07ba08d40fa84210f06062c54b41f586f645ec82b85c1067a371c15082ad00ae1e0c14941bf8b8205848bd80dd07ba0dec48a895f03ea0cf411a826720ae11641a086b10c2206fc4c187e705c6371c156824d0a761eba171d17b084228bc3c1853b1526044454b426782c22c148bd420984ce2a2a0fac16122f6037460086f112ce143c2e083dd046a1d9c0fa8dc71eea3ca4319805683eb0dec8bd905712ce300410486f112be24f448a85c1016e10841ec8a2f0f0614ec4c38a53096a2a8474d8a970f5e131c0ac83df247207d43b882e284131bc42e08f330e4208223b3c37b046a12ae19e8d78846b0dec27282e11c19082602b857b00ae46043e4416181ba02dc1bd87a90d0e228c0b091ab046a1bfc98a83470f3e38dc01f82090d62076471e8bef215e12ac608826b120235042748cab0fee221c02b44e995461e1c3c2426b8c9e15b4198890f0f0e294a105c669150107661bd88a323561bfc98a83470f3e38dc01f8209050e15b434382b9280a082c3de821103b2063c2748ca30b79076613581d8841715b41bd85550ac613a4105900e84130a1c2b6837b0f721eec2b385550ac630d4274820d0412403c15c4347a62a46ac2b688111052015c1498787068e298a37fcc5506e2134c62c423586f6037427e84ad0469170e1bd84fd0926037c86684b2846b0dec06e84fd0f3a16e40b085c3046a1bfc39cc7b124662dea37fc0dd02c20dec2dc85c307ba08d435682c70f7e25042b1423586f613f45e38057114646ac98a85810d0e30948f2823524f60ddc4b3884d093e130c2cb8c108dfb4c443a786df8f0e45ba328c7bf0426158a327ca5b153118fe124842a8c4332ec58845fb88c6361c65545c380fe068ca0e455b94ba2b2465c8ade89d3) (ReplayFast.packedGroup 6 0x48c49dc81ef8c4a2ab20eec4631ec243045868b0f13361c2c10b41b39b822bac26d912c80d7000c1d187e700ae016405b86790cf603b40358a8716222bac1318b4480d7016400183a3016e01aa06ac0d506f506860f48562826f02e404d83dd00060ecc1bd80810d0e04dc0d981a107f6010e8f2837b000613e427e84b91c42015c02c80b700720e8c896926312ce25a44b5884d19ae350448c919f01da163c207855b199e0f8c1f083df1f3e40842d7800d14b2163402141a1905206820d9c37b0f2a265a0d0d0df193104de1bd9099026d01ae373861f0b520664035413783420dea076d22f161102062af84f5104e228c04090b31add02e6001868700b20dec05c80dd005a000c343837b00b20f7406e838b058a02e427283710136015c1d980b7103603b40178ff1140e0e8c2b18c5b00ee38fc1cb861306ee268c1068117179a02ac05e840d00161a0c17c93ef12ce25a466d8cd71a82116c541411786ae16ea076c00306f6016405c8365005625fa06ec94f01730dc434385f1072a02e401e409b878a000a035c1fd157900de51b8bcc800700e41ee9173242200dc0018b4f0d9e34647634003807245cc908800306f601ac5988815132d01ae01c8059168e45cc9088003006e31cc5aa86f301da02dc0ee8cd7127a042c56b85af01ba2c8c1f0892b117224a448c886f12462a944db837b00d62bb42318cab042e026c35885110f7e176c25c81a08217205c086406b80720dec8b9803724223bdc5898059168e000c6398b550de6037459183df07c2077466b893d125221bc07689b7016e01ac3588c5b0e9e042c2f783271d5e028c25c858d14d501ae01c837b006e484477b8b1306d6077449588b9154a0374591806b0a7a045c6448abe822f00dc8b9803900b22d1c908800318e62d5437980ed016e077466b893d01ba2c8c1ef83e1136e0f742f7875508ae094a035c37b006e45cc01c8059168e48440018c7316aa1bcc07680b703ba335c49e85af0b823bdc410836b1252246406e8b23136e0f7412984570eaa1764120815b02aa195201bc1dd19ae24f4495885511720344494891910de248c44480ed000600e4552921122e603745918059168e26dc05b837b0a6a15a42b1855f18b607bc5988b7115ae07c45a7811716aa1bcc04d8aed040a2a2415282490eaa06cc01b806b0afa17dc09b851a813700e4844809b162506ce2af8b3102b60b6c6d6832515da0a741028a88806f1bcc1ef83e100722b5c1bd855f1662158c0f789b7016e128429185ef0caa2174576820515120a940cb81b9036600dc1388e5e822f00e48b98003242206d41bd409b86f60f841f1803915ae26dc05b86f308c60eac6d68a6b0482139c10b85d90aea14542be84b10caa2afc5b180ab05b6045c140809b0769085e0ad81550a4507c601c917324220dec2b48c5b07ba155a0eec003007248448b98059168e02dc1ee837b132e204c5aa81dd169e10cc67e41dd807248448b983dd06f61b3c4a08563007248448b986cf1d8e0f7468c413186f61eec51587bc821b0dec5b88c5b0ad2304a076c039242245cc1bd87e7132d000e01c921122e60dec00187e70166316c37186d90ad24a1461a87bc81671f9c1bd87b91932157c3f9400380722d74908917301ba2c8c02c8b47016e0f741bd80b300062bb407682e11bca2c4c0868131174a25a43e481dd06050686247814786da4292098c039151201645a380b719ca2afa086c37b007201645a3800315da2d7406e8b2301662a240768aa522e61eec3df85350abe2cc40868c6f15ae0a940898abe81db00e4908917301ba2c8c02c8b47016e0dec3588c5b0d9e1b642b482ca800700e40598a8916ba48448b980dd164601645a389b7016e0f741bd836b005e2d3c1f183e107be1c1407681310f7e3bdc3588c5b0db22c4c0858b550b1610fc0d080031a7e2b5c035819313021ff427d8c4882631c1401c80b707ba0dec2af8b310e6a259c66b84330c3903b601c921122e60dec445803922e648441ee837b214a159c21c846b08e23a341e78eae816700e45ae921122e603745918059168e26dc05b83dd06f604c484f82e101da0dac33e8235040a051c370848f18360c0c7588b13169e12e427d8b310f9220041f183e107be30cc535896712d225ac21c83550166335c6a0891908ae2d540fb804281db00e4576813116ba48448b980dd164601645a380b707ba0dec1708de5162603b40eec8b309c2049c1778d2a81db04c48b9837b21320f7401c8059168e48445ae82e1016e03745918b310af61f244b38cd70c3e25a46a08aed026206a48b989b70f7203b433b8b55107604342318dad0632101429e81f7042e18b2076c0b7007201645a380dd164615ec3e4896719ae187c0c7837b242245cc0f88ad7186a0cd419b836d03ba123c24b80ed007d0b8637887050d4e2d3a0f8c03901ba2c8c2bd8aed242245cc02c8b47016e0f741bd8de50f922c4c4b58919214a0db421c848f08ae12e427385db02ba29aa098c039242245cc06e8b2300b22d1c1bd81f115da0b8429a85690ac6157c62d81870f76043433b8bca821b02dc01c8b5d166215ec3a28b5510761bec23182e506321f24860896712ca25a466b88891a82187c28d8dad0262043410b850685c300e40f88aed16ba48448b980dd164601645a380b706f61efc76386b10db2))))) (q (q (q (ReplayFast.packedGroup 6 0xd943eb401380ca016c0d4803d0086000c02c80b707ba004c01c8a6d15b22d2414b819900d62c5405a8c3d05022bbc45a8ba519ca157418380ff22f501ae035837a807301943c18a910026016c021800300b20f741bd803900d71394525917b01f21a9c920921b017e114425940398f06016454f878300b606a401e8043000602dc01c8835103a01ac07f86d680d71dfc98e92a325fe11749ec403986f61b5c476917a8027016c021800300b202dc1bd83a300261f9c01c8a6d16920a5c0cc8ce5125622e414080ab016a2c548bd88ed12fe137201cc783145e200c3f58057060e2a6a009c043145e010c8bd80b700060e8c0358ce5125622e40cc805b035200f4021805906f6004c5368297050202ac05a8b1509ca2f342ba9161060e03fc4bf90dc8027000c035805b035200f43c18a530f063a6c05b83a319ca24ac45c82971732066414081390072003466b893d0d821e0c3a6874f080610b411f84a7112223bc23a8aa1085a100c0cc80b719ca24ac45c8297050202d401c800d01561e0c2fe80d112522464491892f06f61a5c00980b1036e033c06484650b8204c407f8575179a2b7a098c5470bad004e0bb801280d7010c02c91fa80cb016c0d4803d0086000c02c80b7063201940358161074603ac0988b4916862d1453286b5198e24e44a18beb123204dc47b8056826f2d140038307163a03fc5958ded15cd04c605b8059008601940358003063205841d180eb00b632bc0d4803d0332339449588b9173231fc17e82fb00ae0c1c07f8a2f19ca335c49e892b01a206646578249199a331c14d8755080e07ec216800f02623974577413199ae24f4495885524723d1c53340ff872a0dea075cfd51cda317c9218ce480d70164001804300b606a418c806a813720645de81cb088a433a035c37b22f60ae400f8673139631643c18d8280cb06a4001805907ba019403580f91db609a2035c04322f50196021917b0006010c02d8caf00b202dc1ee837b01f21a9c74986f100ca29b45a48b5715de066467280330bcd019618c81a90f06089202dc0430006016405b83dd06f613f48bd8c5d0412016c15a806500d624848c1838b01361e0c5488a8f049202e407c807712820d945cb40b9953e2a8465093eb2471026e001837b09fa02dc02c804322f601ac490838b000e317402d82b500ca149c1048ad916922b0404d83a3014e0924577829b06d619e4771817d0c1e03d49f640a787160e8c3ea409b8006016c0218ac100b22d2415a8ad900d60dec05b917b09fa3174032852704120f7407c86a71d261bc43888aef0faa0e2a035c0590006010c8bd837b09fa317402d82b500d619cc6c9406586f60c1c11e806a80b7000c02c804322f60f74032809b06f6334c33984fd18ba016c183806b80d6015a04dc003008645ec1bd84fd1ac101ae17b81e480cb0164001804322f60dec27e83dd1ac20dec27e87a1106a016e1bd84fd00b604a424680a70ae2018c9fe80da80b70dec66984fd217e1254092862919d1010e001806b06f62d4c001868700ca0e2c021837b00d642bc02c805b00ae15b40f287870ea1016e02c800300860194343837b09fa0dc4827805b262a30443f38811104e015c8d5809b1872226c3c38b3680cb000c02186870f5213a41bd800300d6019404d8b5300ad026e021800306f601ac857901905fe15b2032c37b00063a9c02180590daa0dec0358ca3008646ac001837b0136000c40880570df61f9c3e5896d10aa25a46a0837b00d642bc02180b704161bf405c878700c902e69bd8a9081370dc41a34065880e000c1bd806b215e1a3c0218687016e269c54e8acf14c60a7c0b687e71022209c02b92ff23561f2c4b3896d19ae215430e87c51ef20192035c04300061a1c02c847900d6204404d821905f203ac05c86b10c0103ae1bd8e0107162f84946820b050e15b436a80d58bea4bea05cc0b900b2000c035809b008611e410c82f91022030c34383a30f5202dc1bd84e90c9e4c548d5857701d61e1c59b8acf14c6203c7f980d515c903ae8d5837b262e2a445298a9f1fe6304406ac73704161f6437e40b98006270c035409b8086000c035803786f6204401b85b31382030c343808d062608c43008c631b02274a035c00306f6010c23c806b06e2015c061868707461ea402c80b709d2193c8d5820b0fee15ec931896719ae15b467286d480d7000c02b80c30d0e010c710806b01364794001868700b2498c4b48d4112ce2134021809b06f613e41d187a9016e13a494693150172413c37e86b322d902e602191ab0006030c135409b81861a1c3d488f309d24a3498a91ab04d61fdc5f68cc480d7000c0618e2100ae1a1c1d180430f5202dc035882919321ac4274928d235630443fb80fe80d7000c0618e2100ae1a1c0218059016e4794931896719ae454c3c391d48087000c3438059016e0f741bd83b30136015c05c80811c4204dc09887e7105203541d1926312ce25a466d8cd71a82010c35887b11dc6458c8cf80ed042a34440d983e307c232ac56f899303de2b9a021c0030136015c09b81310fce1a1c05c805907ba0ecc1bd80811c42035493189691a82259c66b882900861efc29a806b0f460774102839501d600f20eec00300ae0164710926312d624644b48d4112ce335c66d83a3016e458c8cf80ed0366077456f899315ce) (q (ReplayFast.packedGroup 6 0x297c4b38c5d2642213425c87f480d31e340348acb00e2015c55982ff013a027c58e8e1b02e2021c3fc86fb100a1f2c5bc82331531027e04e8a5f156601c402b806915962ff404f8b07176e2c6427a8af5014e1e0459240a79566027452f8069159601c402b809f160e2edc3f18b18813f2ff425c8661013a297c0348acb00e2015c55982ff0f1a093c2758ae10d7e386c0b8809f120e29f458f874112d23d9204ec069014e027458e40a7a6c201a403880571566386c043c617159629f43c681710d0e1d5c0f2407180e2021c9368eff0fb902760978bfc810f027458e808701fe2aca043c307163201a4565809d014e297c0ae80710fc20be4590880f160e2acc5bc8a99010e290c592899715e9029e0648b1d060e2c640348acb26c23a6453e89c515c2029c559412f89e20d1204ec72d00e304c4330807117ba03241d18b21156604c45fe84b913060a1c33080710aea2c7c1838b1900d22b2c3c6899f0fbe2ea40cf8b07068a04bc60b8a5f02ba2a645fd8af51ad6163c48a891710f621346a0809d01ae38541d6837d0a4504c62ba81310d0e386a098cab301922c741838b1900d22b2c59083a301fe07cc17c813114fa0a44322878b0faa23045708f05127d04c655980ff160e2c840648b1f060e2c640348acb0f1a19ec9b0879d14be2de454c8bfb1eaa35ac57a40ff81920e8c5908307163201a4565824f15c2190c3ea8a7d0cf6201462a8b250f022bd2064c0ff01f22acc06484a5171a1ca468340ff8cc203fc6a540c9860e03243ee87e10e4e0c541b340c981f22c745838307163201a456580c9164a201c2ba812b0de21c44590813115c2130c321838108c63adc5be8249048e244446b85450b9d04c65838b1900d22b2c4768e9915ea297c8898e4e82571f7c1e386a68207040c698410d963e2c6459083cb0746196c35a8caa82071984038866112a23f845d4801481ff01c44c840699c3601a44a8878d021901a654c813101fe2c84339879f056a297c5598069163a254453e8ae106f630f462a8b0681ff0dec71680ff06f638b42b0837a81ff2acc3c689510e762c6407f8b25153229f452f82a300d22c7432281990262381c570837b09ba25fc23184db06a226a2034c9510f1a260c5fe8287056a12e40958b1902062c946828b23153201a4098c8ed0ba901a64a880570cc2260c14382b517fa12e40958b1914be2acc54c813118aa2c1c7108b791af2063c034828106ee336c721896719e504c64a8866113060a1c15a8bfd097204ac2fc833e82572a645598a5f0cc229f43388c2118462b8478a8b791af200cc0c78d66821b221c59141038b8203fe591868702e22c644e18dfb1ede2a6402b86b1084e1fdc6b482f9156603fc58f8f6512ce25a466d8d4102062b8410a8e7317de29f2081cb2302e223cc52f828d0e622c1c6d88e9502d103fe85785ea81a33bac83240c998a604aa05bc34f00ed02ce03f807b08a9020655288170f0e043459e405ba30e057c8ee4025804a09cc0404025804a314c3f38081105203445ae8b31164615ec02d40258d9e34d42aa8de9010200948ab847f06da472a040c081016e19841fd40818abe3b1c17780ff0abe3b1c36781030102051c30940818c6e157c763882b0102314c3f386cf0c0e268c2d086a901921bc4098877d16462d540598b5c82632a945548a99152e49ac7e58c152295040e367934f0c4e268c3548de902061c9207fc55f1d8e1b3c3328194816f45cc3678c5310763b6428f82010ac602da068c77d0f1a45cc3678d35152600941798aa31536195c26c80d112ce320c8788665269e182c0c3836d0ac630d476340d18efa1e348b982f315362a8c55486cf2242208c2b18a99116215ec3788ff6804b222c01240b39d8e143c3e186cf01660dec0648b130b16016c5a380d114462bb2068c6fb0c863792064c37b1ebe1384093848f183e34ac1b68203089902de1bd87bf214a0bbc1b6860b0c2619940c4405b80b629ac8b987c300060dec36780b3016e14d42b18517116222243788e44816f0dec76380b705de0bc427b8d2a8163025c13a405b8f86143c8ba8b5b0d9e02cc001837b01622cc405b85350ad2158c28b93fd026a22249fa891300b502de367837b22423b1c36d90a481631b3c2af8ec7058e42947ec807680b7197c3318b551cee2bb202ccc35038d009636c882d0db6197c61a8a390049010e15988e880733a240884013927a24e466b8beb15f1000e0018043158240cc001c04300060dec009917b041219ec6ca8043007228bc8bd805b0006016405b83dd01921e0c54f8a531526034454b83811aee24045d280b122b9034602d800300b2253c1bd40c986f6000c064805b09ca43740218d9122f5033e4ad897e8193010c57780591692016c536917b0072000c05b83dd162a30746bb8901174a474c058c51301f234f2035ccfb1fe2025c8ed897e8073004c02180030072371c104403980b6010c0018059016e0dec01c917b047a19cc3d2852700ca29b45a481e3162a2f1425c84f9000e206460e8aef1b323dfc67a40658f062a445298a97096a0b7a01cc04322f6000c1bd84e50026016c021867303c6086c104401380b6010c001805900ca004c035878315220dec2f180390d0a2a7a01cc83300720dea035c37b14da2b645a485e310662bbc61e8b150073137462a917b06da) (ReplayFast.packedGroup 6 0x309400980670086027c6e380b2813f21e45ab409b8026019c02186730cc22d5c43c8b48813332746104091831e02d44a44013802602640b5401381322a2c009867318822ccc0338aef00862d7c5a4864b013613c40d89047154e0a1c56c8ac12062044c5a88b250d8e2e3c0488cef09aa079c005409b802619cc04d883318aa46b204dc0130ce6310402181e309ca2fa42a740998086004c3398c411b8e4a640f184e5111d02265998b030a7e2ffc671401380260dea016cba523c6188a009c06709ca004c0448c21005a20d426e866102ce358a044c4e50026027c330804323022ccc5ab806715de139400989db1516196c03b836521ba0ad40448a3d01b62ffa044c07706ca198427280ff0da63932009c4e516ae019c577804316be2b640b08089166620e43ce8bfd0c6e19ec5a4855d151609e449c801317d62d444ce80770da609b4726408980860224330867b035d022662a80890bbe3592044cbcd0156058462c828709ca010c56085590932010c5af855d1a521f2a033c679013646b419e8b4900862d7c56080670a0a4e2c9e48eed151606bc56c828703321cbc5998429164a0244677806b8dd2258a033c06700d6276c513406795822c5453680b500862d7c56c8bc509fe2f640b0855d0d1a3c2455380851315010e0038307008645ec06781030112026440c881d16ae019c1bd85051ffd040e29a8ee30a7d033e8bd80890086026e27684de81330224021806b0f390226021867922f501ae27c91ac808701ac021917a80d7026403588190136022486c8bdd1a064b1c1948dee811302240358819169202ee3cf82b501671d24560409b81320224035809b1b0601ac40c8bcf0f39026e183871721b202cc04d4099860e2ccc5778089162a130c0038d9900d618dc340866715162d248f18774811301ac40c80890e3a1c7c046c00b13824ac2044c06b10320232038c81917b901ae038806b227901c60388be515b101c61bd8089169201c41d18aef16ae190c1838e5d166602640218a8b0faa2b0204cc3a3060e2ccc5ab880f18be1d3449d892f00060942038c089013202ec0388cb1019e232a038c307000e01c47f8806108324bf4353921d0e4e270400580bd179902ee27e8089060e001c07c807706ca307c07a8b96813313f45778b5701122d2432183071666203c0038069162a4224480884d11ba245469c90db022102261bd808922f501ae5ab804315162bbc1838b33000e29b426d809915b2048c0358661011214fc754406b85520c1c5998aef09b62d5c32d8e5d000e01a45a48c9f199214d429f8b1500d63fc443e8351246902661838b3315de29b426d804315162d5c32d8e5d000e01a404c8b4919922c545258b5106f613741a88ac11d0202ec97d4099903a040a044c6610112010c1568d788113198427284ac80870dec021867b03660224150804512e606445ab4089800e01a40d98b15060e36645998aef0cf6414453684db0086048c7b88b4911fa24144268c1d1112220445c8915033e2bdc56091f724022a9c05a808901320be410f80d70fbe1bc472383af0006219c2cc41b38cf6139482884d6833f0c1c599800700d21f9c40c85a516ad0646183873b02c2001c82881910bd22c520cac39921ed05de3108b2e813b0dac27c809c82e30d0412b807680cb1ea4032852682db000c2b9416985d21e0c25a415f96562cbc53f8fe322e105263968e20823304646558a76828f118c6559237077105062aa85b7255904d617690af18de4afc0a386cf1d8e208c2b181351d05045e71983731332139c39c81410ac6159c2aa87b503d225042268f4907e6045c257414786e642bc95f80250d1604da0a0ce330e720dcc4cc90af224104ee1cb8d8a826f0dcc4cc90af0d9e4d3c305836d06ca30d4218844d1d8e08042b141318fce31ac3ff412f95f601da086c78d0efa27aa07bc13b028203da069c7bb1b02034a064c97d1fe101a6034864e814f1064353407189ca3fc4503857080d30dec0348071159620d458c8829164a20744198583014e19843ca8e07019203fe3308077183e0d940a48129210e1372064c06900e22b2c41a8b19106620a440e8583164a029c3308e07163a19ec53e863715c2015c3f38b1f00260432053c06900e22b2c41a8b19106620a440e8583164a029c2728e0700ae2c1c3cc8c25007e297c5908a991b2609640648ab316f22c7c5f1828d0e86063c42740c980d201c45658835163220cc414881d0b062c9405384e51c0e364c3cc8c25007e096454c85b5160e297c02b8077156603041b2828d0c163d7420d80b706ee0e64812800b05f204040b1814c814f01c4565809f93b6364a038c07115310276981860b07b6027463286ec813b182c1ed83d70da23b92038c06900e2015c4088e18810f13d415c904880e3386c3c68171153201c44028a7d013a021c58e409d80e220140b540718d0e01c458e8661013a1bc41d18de30d9e0a0a04ec071163a1f0c03488271c422c1c54c8b190f1a05c404e809f18ba12e418c8ab316d60a2482987fb12ce0ddc66d891f002d027e03488271632297c5db8ab2813b01c458e87c300d2209c7108b190d0e1e340b887e714fa1f244b48d4104f22b841bd8395191a00f2038ca990f1a05c40388a7d010f1d5c559407195661e340b886fb0c2e1f0c03488271c422c1c58c8bb720a6))) (q (ReplayFast.packedGroup 6 0xb455e86870cce2b043c08aaf02620cf400a4131957a1a1c9c040b3956a04c455e868715821fb456192170e2e02ca098cab50fee2b0c0ba8ac113860592088c111157a05ac0b281751582010c55a87f7026105d63f5880315860c1c55a416b951e034401683bd02d604445478783028f2a3c55e802d14e62ab432d811f14aa00cc5608043105238cc55a83a309b61e1c55b866117fa39941a8848706da051c61a8edc82d705d4021816b023e010c3c08aaf09ea00b46aa4175805a047c0bf8aaf0b3605fc5578111157a00b45398175156e2ad4555811f14aa2ab40df85ff09ca15d48ff417fa6ba05d6088837b02831984016809d1582241c1d18abd023e00f41c98aab023e295455a802d14e60504556409d956a00b408f83e915562af401e8a7314aa1ea43c08aaf242e198404e8aad0066136c231831d0de205060bf81fc82231a1c38c8ac1242e02ce3438ac10f022abc333802d023e209419e8e4309ca1782016c11101662ab496d802d151e13e4873856a81674b6c0b8819f10d6047c52a8ab51562131c0ba8463005a40cc5609429155605742ed891117d619bc2b6819b10222b0c059874300d22aec4208140833740cc56089970ad906461a08b7500ed05d60b8802d0fce2fbc0ed411182222af2068c789155d00b60168171156900b696d8ab90b82064406882b31b8e05d44bd8abd10d62ac4556819b005a2b020cdc53b18fa066c03440d183224b6c0688a8f0a6a3b8c2b540d1823e29540cf8ab1098e17044358aab02ba059455c8aad20f61a1c55e846301a1067e96d837120f5066e0038ac282eb0acc96d84e502ea31620c8d07b25b60dc42e0886b032200b696d837115621a1c55e811f056620a4719897b00590646547811f14aa4b6c1b88ab1098e17044358aab02ca05742eb8915109a35646e7856a82eb19ec1598c312701048e330856c823f05d4547811f1556048c3cb837b09fa30c483d411f82ea048c3cb837b09fa047c33d868112f63ad455b8abd155a2ae40778ab50efe2b0440883711586230c558411f863205d4091879706f613f42b689cb0ce6412455e8ab901de2ad4195881115861bec0fe893917d63354034811f24f1048e1bd84fd02461e8a0baca8f02ea2ab474c856a82eb0dec27e8a8f1c021e748198ac102ea19842b541758d0e0ea44cb868882e303bc547416b8cc2485a0b2caab03b6010c18387ef158504c64e18ac282470adc0918ac10efe364c55b412389fa1e7476a8123026215b2091c555024504c615b8a2709fa2f1c561897502222af415a81db156a0adc3c6862700f207f449c8beb17e6462a091c4fd01861ce43d641118d0e41ea081c7ff02ca1fcc1bd81312132425a046c08d0d921c4409587dc81ff1c5c32f8e6281e320542b240ef8f06010a067c37b153e34dc8f740bb8aee23ea036c06d1151027e33a836b09e611dc04d83db030e00f204dc4f312050266143828b1b6e29d2048d421073d02366bd88cd011902261988b0a810f03040a6408596562cbc53f8645165a0e8c35a815e80cf04840ba404388f2004a016cabb14aa2ab450b8ab88053141c2ed4013a2f6019c00980910cc200a40fa8091011200a4016808700262c540338aef14da132c0488089005200b411e816116ae19840218b5f04de2b042ac9201016a336c5018967164a3d943698b50805303c404c802d005205840338aef00262c5458184bd0122198456c804316be0214847896719b6213424f83770c62063c3024099805a010c2ac4029805a010c2ac80f10112024438d8013008600a45af4091811200b40218b5f00262d242ac809916a202445ec823d0a062fa40144099808600b42ac8b4901122d7c0098b1500ce2bbc04d8b0317d212f403484690132408204dc0f90112026c24087ac8137019c5778b49011208f45ab8643005a0584021855915822b640098b1516be378430a905715150266426912512ce19cc23786f1169902460338013183a00b4577804316be2d5c0b09346811300b40098043178a2b04021802d1e52026c009913b16662b645af8b1500ce2bbc17f8aa701122a2c82888ab0ec2226c4b383771692336c80e8630811300b40d4809b0026019c021808916920d1441c8e65175e093400a4089805a2b6414881a900862d7c17f801300ce185c04f82290e961bc47118a0f04d100b60098067008602245a4802d0136027c6e38833017500b60448b4900862d7c0098099010a019c9b98a8b012219cc0168b031e4e066c560402d8112010c04886730aba019c5778b4926e62a2c3258013183a02645af8085162a4d44016890081234dcc54580891692004c03387a70e7a2b02044c013162a019c57786611582033c545808918421e9c5818aa71af23c6c53692f3012102260678a8b1582198404c806900262c540338b3301123b447458d791e3629b40c783be8113004c58a806715de2ccc26180cf15162b043308043013201a45af8b572302196c0598089184a29b448780b51202256446e86f1108e4392067cac10cc2010c04c806916be004c58a806715de371c4ed937316ae460425c8b33016602246128a6d154e243c14680b5120a256445c86f11e2e0a02059c915122221345f58dd3087a3f2a04cc0f1013202cc5a4809b184a019c01f80cf056609640778170819f03c404c809b1b2502ce07880990136) (q (ReplayFast.packedGroup 6 0x7047794067884e109202fc6a716de0fb45038062808b022c03b81e9008a2dbc5cb81ba808b022c169807701be01d40f580f90012072c1a4804507922dfc0a38b7b0b6a125c0b98121010d011603b81cb0692022c0f580f9001204f416980df00ea07a40538497091e13d427c84fd074a03040528067029a017c2da80710fbe01140e986ee814f01dc0e58349011607ac07c800905a6037c03a81e920ce109c053806309f213f409283a5018205342da80710fbe011497e81d38f2a1e420e5c08b0d4601dc71f81ba838f16d40a6404999b624640248590837701dc8bd83c91946051c1a3817389fa227a07cc08b0d4601dc06f807503d205cc07c8e3f069e424c1ae8361037503e61a48399092e03e40e0c56322f506ee00980430d0e2dfc2da91a882e705cc1e48ca30d9e2dec051834682e7022c351807702e627dc0e041738d8e45ea09ec08b05a60b1c03b80df00ea07ac0f490af08fa04f42da817309fa03040dd848b014a04840a6800b07e61a9c0e0c1c1016d06ee06f808b03d201d403b82c7027a05cc27e80c108fa16d416981eb0376125c0e386a707da0fcc03193230011071e06f81bb092e022c0f4807500ee0b1c09e817309fa030423e85b5215e0b4c0f586a3084e02dc0318125029a002c0e0c39901f245ea0ddc077215e4a3a0b9d0af014e0d844fb8b6f02e6018c4198493024a1e743b2923c814f123c5058427014d05ce857836113ee2dbc03188331f7a1d943ce413da15e13d48338c21106a3c9c2478493014a27dc5b787651f79044605a932e80eb07ac0f480752116002c1698f668117022c9c280768117022c08880df00ee1abc1a5848f09fa0f42045c11101be005429a8fbf02e6018c354821116f61b2c7ae82d5002615c42068ecd060e1abc0458f271366015c892878315e6074a088c13d022205ce21384190d55044606f813d1f7e044209ec493092e13e46c88e0e8223018c03b90750a5a27dc24b849509ea15c206fc2cf0222070403b82cd027a13946be81bb0d5e0d2c1a683f31fe2281c24a8f43096602940e385bb0bbe037c3d0413d859a0b040e0811100d20be40e586870792328c5a991e51c42015c3e68965111204f40b985350f621ab41ee851682e70f2465192ad1d8e0a541a3413d827a3dcc27e8172839701dc16681c1022201a400981db0d5e1ab437881bb1a120c540b08057039618cc4b2888903ba14d460f917a83bb000c3c185170b162a5a0edc01300ee070408882f906960fcc0e380570396123c29a81d30fde167a0e9c3dd00d21e0c54b858b088e3e620e5c013002a13d40e4c4fd00c9071e18a83130011070603b90af002602cc1f982cd0d5a099c07c9092837f13946a841bb91963db2088c1bb01664f4c1fa908b0a6604444de41bb80ea001c7b68cd11312422a0dbc0130d0e08b43c28b370c8a2a02087c8890a7600b207ec7ef1f9625a46a08783262102560618069093624bc44483190d0e0e8c3d4804300061e1c8d5928d0d2a38bc35b869d0d72148428b810f08ea323c2ca8c1101fa025426385cb14c64e2c8b78947150103f63228485041502566a3838527e2087407e8b871a8a02520d9c48f20aa125a08cc9691a8204648d541b1a3ca0bfc7b5907c835f15d485081af033e15ec03481b11a9e030a0d8c575107e1efc2d6852e835f04c44088ad6834317bc1448325274a0b643b5419f80ae2d720cdc3e307be13020c0c563025d05fe130821282eb1be49ca41338ba6127c217813282e3138c75d402b805626ca0b5c6590375059e409909a828f328c3d8814682971efc0a3c1a10d510236409808c82830c340e98d308263205c870412388a6486c2dd406980d20aec591411f80be0db480b4111846e052c229800a81bb099432640d183d607a40e4800b1e6a01da059c30919e1027603b866306d602740688611071e02cc0e0801681a3165c04e866306d618445fc86eb002e1d746f340c9a37607b2059d0fb06d6198c5fc85490afe11049ad409d8cc607fa041c6f9097501ee40b8996807b005455f877d151d00562b6801520f500ce444802d8006145a00ad2db002a2ae408f802d007a29cc52a87a90d0e010c55e8ab500f62ab401980071566332406e8ab080f71ea40218687072900ce3d48043156a047c52a8aad09b61a1c55e8ac30fee4b6c00a8ab900660324558886b1a5d00ce3d48043156a1a1c55e8ac30fee005496d8ab9023e295429a855512ea0b9200ac123005a047c0198015151e0ae462c80d08067005408f80330cda42dc12e40338222005404e8ab5005a29cc08f8a55155a00cc26d80b3105220744198ac115862af43c0865b08c62abc272807b16d20ee203dc8dd122e020c03d40b3802a00b48798ab70cc20e9c62a836e813b308c27588350ce2199c0b3401582e200b408f81310e760054059809d1582204496c8aaf1c6e05040df40b3802a04c4059811f14aa2ac455a84c710d6051c557878113862b020a3c73b103a04441888cff1322001c559802d14e638dc556865b028e2b0429d91f30bf5051e40e8e370f52051a00ac1310e7602cc016811f002a2b0496d816b028205940a3416b802a2b04098873b016600b408f8165028e06fa0b2c9d709a638da00ac7a9002a4e0203dc07500d1005601681310e761ea43c08aaf023e0604330811100f60052098c11100f6) (ReplayFast.packedGroup 6 0x15c400380cb01b60ad400b878303c9005e01f86b1002e0dec6c88540802f005c01f86b10012424c00980430d0e030c3df87bb074601a429a87e7102246ac02b857b00a31f24024c03312c9005e01f86b106f601248498013214a159c3dc80510f2a005c18d8ff0802f005c028866d001200fc024909300261ac41bd90a50ace1ee431b87e71022015c34383a3018601a40218dfb235615ec3e489691a8207541a38c110716118c36f875480a3002401f80492126004c358837b214a159c3dc87e7002a204402b86870746030c0348043002e37ec8d5857b0f9225b442a81d505ae01441a3838b19a60f0414382ff063e45bc12486b31509014662c85c30dfd012601f86b1002e1984306820d031100fe00b837b17e600fc343917a807f00fc00b837b00120e8c024806522f6030c03a88111c6e01448d59315181a304403884c31bee24f42fd884d0a6a127c3de87b90fb60ddc1779343016d01d6004917b0186019402483a3007e005c1bd801500ae38843e489691a8201c40b2866d184a0e2c98883c105fe05b49464071981a30446fb8cab235501960328069001216f2032c0650f6e45ea032d17b08ce1ea402b804900120e8c01f8017181a01948d5857b0f920464274406588c20dea024c03f002e0dec00487e700ca01242728d8d103647948c0933713620e740594065800e030c8c04049802e00fc3c68049033e0194443917a80cb4c5c6f5805f8f0e4c62024c7c323ca4604a1d82f90e021fdc8d5403f86f6005c5f990930085005e337837b0b72002400b8c2128522fbc1598dc7184e1f9c62c89d71d6a015c01f804912e605bc02f81910905017e0048013074601a451d84b901c60052024c017285201c200bc01700ca0124233837b00be3af41ba405f86f619bc62a84e510721f4436d83590682282a024c0170026012402f909280cb0dec2dc8015002e004c33780750f3a13d40324075802e0dec2dc8af70cde002400a87e700ea0c1c27a8ebd00ae0e8c043863312ce336c045809d04de00fc9e08d2b01121072045c01700e102260c7808a810f0dec00480f30b7901d600a837b0b72005c032801280bf005c337837b0b7200241a0854111be109c08f401786f616e457b866f0012005434380c307920dc41d1805f0fce204402b863312ce336c045818f068e02748778017283a00fc8c9825b0f321e3a02fc37b0b7219bc4cb81d880a315d40a440498cce1c5c86c881924da31b477890cf1a061dcc22781c50c5d0026004837a808b006c87682d4801301dc00480df05a60124356834b008a3efc765404580120b4c02486ad06960fb41ee80e901f601440d98069010e011437885350ae2328c5a987e700ae388428e88710f91014600482d300921ab41a584f5092a01d4052404980120b4c06f80491f7e2dec7ae917a809300240248497091e046c82a404986c20d741b2804916f645ea024c0450d3e1ac400482d3010e1bc406f801500ba3d3402f810109ea13f4465871300ae38843778ca3215e1f9c3e4896712d2336c4268d410b2206c4044827b03861c02004c04501be01dc00486a10d3e0b541088051172601241b0836500c63f34377818d024e2f0c38a875b0ebe1d6424981a70f3e0f342e84049892e123c09390548013037c03b804901f2029c24a8497018213d427e80088183039c65140a786c2029c031400989f212e407480690026021c0b480c1008a1bc406f8535090e15c407a8b9707da487405b837708a20e94390870f00ae0024893814f0f92259c4b5884d1232374c2eb8b0881f3037c03b80e90092029427e807501f203f40f4806306c22e5c8bd40fd85aa1ab45e8834b091d03e6651889f01cf1ed46cf8562817b1e0c0094075810e011437883c90d9a50041e484fd002a01d405e8f690512039a05ec07500d20c1c02b8f270792010c27e80150f0602f438180e798ba389205ec30700ae3c9c0218ebd0b7230b45f989f301f901d6793859f0085012606f804500ee021c02481270252028c09082d50f5a1efc06081eb0d4a4a3c03a408b98fe0a04a018ac88013004c0b486f1002a015c2da814d0e26002489387230f921c3495182770a3101d606f8045010e02dc503845109ea13e41d2800b0e42071a024c0df008a01dc024834b0d4a3efc24b4049808a01dc043808b09f201245a98e410e4e0e9471f917a8093021c06f804500ee022c27e80c109ea12e4356807500d20b1c90e86f1002a015c2da8e21017a1efc09684970026053c1b280e702c6394c35f8967009225aa073c01300ae13f427a84b90de21c4c89392a301c704444ac40bd890e049405b814d08a20022045c05d0926152c0e04087808a021c045807709ca281c02e834b06921a6c90e84b3095e33bc05190c31ada02f422985ba811701dc043808b00c606fc07180450de20d841f68ff1016e04ec5cb921d20be02942b1906706ee0e341cd800b017a2f342ba873300ae206c09187c92532259c6038cd70c3a39b2071c07707da4972045c08709ca022c24780a78aa201da045c0df09ca021c04582ef03d2018403b8941170a23ac1a68571096612bc07380e30bbe1e82045c1e905aa01dc4a08b85069a060a043c4e5008a037c3508c6305aa017c5bd8f5d00e3050c009405f80ba3efc1684045811607a403b804509ca017c0338063140e0d941a4869b0146)))) (q (q (ReplayFast.packedGroup 6 0x17e363903900ed015e5cf81eb001627041f9844927c9012636391f880871aa406886a68083433487b403f8012133456b403789f63ffa00bd139033d00565e08694802708147574007800e01a2006c15b07d50026004804300250026006805f008200dc004868701863dbc4e19337074601a429a80571c420be402487d2801b017c0208015007e003401b801700122b245698ad10f062b3453a801305161a1c56a937701aa2e9417c896904321d0c02b405f86f600fc05e805f09f213f4020800d006e005c004868700c20acc4148f6f0ca637ea030cac906862b4c5688ad514ae285c562405f8082003400b80370012010c009868700be2b241a18ad315a22b5403282b714ae285c562806120310196006805f1b6e406202fc2b31861010e3c1803e808303bc01fc00d152200fc02080430f020c1c02b8037002e002400a876d152e2a8454f8a9509ea30847fd863714e2066469f85750b1601a47908ecd185100fe020830700ae010c00b80370fce1fac01f876d153e2a8c7d68dc70dad0106020868700261e0400b8037007e371c4198a9f152a178c71686d680830034548804100120e8c01b8017002a017c02b8065018601a454b8a9b22c63f2c479896714a62134487406580be004c3c08037002e00247128a950b06458a02fc037002e002440e8140808300dc00b80090fce00fc02081412301010601f89c31536224c551403f9522003618c800d007e010498b8041001a00fc3438691002501060208687017901060068319007e1afc00387e7006e005c004816103e60be435e880f0f1246644cb91aa807f0c1c02187ef00ad00361bd803f0d0e004c3bf800c807f00342fe803f001a17f401b9315001a010400685fd235600342fe800900ca16f403880670746017c6498075010a4e2c6084085806e0d1c39b8a5880eb00241d18c930bfa00dc06283470e6e3042038c037002e002400a878d16222cbc6e0838b0bda2edc009819f04320be43804067801a17f4004807080cb002400685fd00ce0194038c78703a9019e3bf804280cb005c006822d00120e8c02f8037002a057c0328b1102ee2a1c6e0912b19ca131c05a800700d20d6c4944065801a017c00a93750cd1017e0068017198100fe02183c90285003600b878d001a067c01f80cf166d00fe1bd878d001a067c183800700d200dc01f86872162004c0b4805f16162ca4572810f11fa422202fc03f0d0e004c01b83190f1a00340cf830706f600540e48920807f0dec3c6800d033e0c1c0038069006e005c00483a3007e004c0b4909300be2c3c5848b11021e248c49d84bf1792019456f405f8f1a00340cf8007060e0dec01f8013212600241d1801700be415c0328a2f063235cc32183811915019633d84f91dc6272c1b581cd1415017e3c6800d033e001c034830706f600fc0099093006e05a400b8009002a021429d84a31b821f3c02f82490c8a00543c6800d033e0dec01f8013002e00243c180b880bf29dc3248a50807f0c1c0038319006e005c00480150432204417c89970e022ce45858a9d0512035454087371c022b940c58a62801b0dec01b8017001200fc021801505fe004c343916912da21544b38cd719b6030c38087c31c4201a41d183190f1a01947eb81d1001a0a2402f8b0d16162c3c58484bf0be606743e2905714ba37e445e815d015a0b5c16c819b099e15cc6ea90c080bf005418c803f0026010c0328289006e005c00482ff0d0e45a44b48d4112ca22244b38cdb01861c043e18e2100d21cc4016853500be00241d18017166e29945958ee320ae2714373405f802a002401f8013018601a400b803700860bfc343916912ca22243e18e210e0200b429a89691a820e8c02f816d16723b8c142406580121a1c3e18037002e458c0f28a9d00c30814771405f80121a1c3e18319006e005c358805f03aa458c0f28ee30cf2171a02fc6b10012030c0348037002e005417f868722d225b442a89651112259c66b8cdb0e021f0c71083a30f1a3f5c0e88c89005a067400685350c761efc16b831f064202543a385cb1dc603b201fc37b0f062a7418c801505fe00fc4b280090f0622244b38cd7002e00dc02f80f3047a01a48ea869903b9017e18c801505fe00fc3c1896719b6005417f8319006e005c54f8a9b24ce0a4c82b8a70807f1e043e18017006e00249f787cb23ae462c8a7823d02d100de01f80370d0e004c7f780370d0e01063bf8012806f010401f806106f600dc3f3816118ae0f2415c931700be0e2a01bc06100e23f940388065007e00241d1804100c2019c00991ab018601a400b81b706f6005401b80570af621cc0f28ff5205e31ec4c586b31806046201bc03f0012019c01b801280e300fc004804100c2019c0098017006e4f1a033c06100120e8c020803f002e00543d4877f159e2cec5408b370c8a03aa032c0610082005c004803f060e010c3bf93c680c31674020803f001201943d480c3058a0bb441493370086034c6be806080cb00fc8bd406180ee02fc259834921b9010601f87d106f500fe1bd800909ca01dc1b28c1f140e214c82b8e650cf219cc02080a900c200fc061899718b637ec3f388110f2e184c02b806501ee35f41d04065802e00241c580e1002a042477383a101560be49f7896719b609fc0e8809880c301840338b96807f415c00b80090026) (q (ReplayFast.packedGroup 6 0x14d465a80648033011c550808709b2042c0728a91101a003430b8987000e195c231879312a625546418d4111ba246401d8e69009600645bb853702aa057401186b30d72012424e804f0dee216c4688279006a376a011c4890dee008a01dc08709b2203432b879312aa24644a988dd1a82118c4c3857d0af215dc02f805505560c040ba88590952234c04183ab007600d41ef8413076e0d4c1c340838a7202aa02fc5790afa021c26c880d0cae1e4c4ab885512aa24644a98d410eee2a9c2318987009217740568cbf0649012635c86b702b6085c24e8082808f021c26c83a9021617040728a91101a003430b80070f861a3c0248aa30cae1e4c4aa891900be023c04d85750afa15e425a8da9013e1ac48e6800d22ce1c84024810b173a14d40238242813f136440686570f26254c6a080550046090431e409b82161704024805f011e021c26c8a91101a039455186570f26255448c800d0e421a3c30b8987000e012c00c85350a6e057454a8a5301362a5c2738739091e2dbc03b409b89b2203432b879312aa246400c8155009614d42318b77000e39a44ab88551296212c4a98d410f8643f41be82c30c7218f4111873e80bf021c26c810b152220342e080e500922a8c32b879312aa24644a5884b12a635040068721130e001c1178d4b152e083c02f8ed721fa39a435882c28077203426c846300760152006c00d01ed0136383804c80d7061c0bf405780ae04f40354057813e026c36e847a801b0034069816706f50036069800d01e22a6a00fc10b01c9003e30586130cfa268a006c08702162a44551880b02322a7c4c3800701ca007c54984d90f26254c4a589551a822374425891921122a5c00686f11942388c35480570d4d003623184d9101625e43a687550482003c1bf80310afa12a442e80ad001a057477c924c815b177420880ab8a7a17ba007c46310161d5412081f712f213641db83b11df23bec00c85dd0afa15e429e800e807700342ee403188c6176c734800c803f042c04385c101ca2a44551880b02322a7c4c38007015e00c400f803b14e209240558a97021a083c3c98953129625544ab8d4118c2212c48c8855037205ac87e8f95032e186c4bc8cc703f604cc2fb853d0272133a055c0af0232021c0858a911546202c00f803b14e200c400381730b82039454f8ea5199a225c63080cd1112254c49e8793030a000c2e485c50a2d00ee018800702e6042c04385c101ca2a4401d867d14a604940ae879312962554425887f1232035c06c80ab012e02b40b88a950a6e313c4dc40ad8b82021c54b820f21fa420c2ed401f815e00c40038119010e042c5488aa31016170407284b90786007c3c9803b12aa294c43f891902ba035c06c80ab012e04ac54b80ad017614d4193412b82162a44043800709c62a5429b8c09137102be0038119010e042c5488aa3101605cc072812b09721e4c4aa8919003e19f405784ef09c6294c54a815d0a6e177422b940d07a902be4aa89191296212c25c85c1010e2a5c10790fd0ef60ddc54a83d509f6115c42f8a52803f0464043810b15222a8c40585c101ca12e43c9895710aa255448c894b1096254c6308a9f130e001c5388249003e2a5c10790fd1f2a16241c1817b09f6294c0ae89ad0b1a26e40ac80af08160f9c29d904b05cd05ee8e68086803f042c277801e8257001c04381730b82060c24d837b01a606b40bd812b082a416c0b2418594e2021c0858a911546202c08c8d5b12f21ac43788ca10d5212944d18ec5011d060e0038119010e042c5488aa3101605cc0c18a710b822a5c086820f2296254c4a589551a82212c48c90fd06ee0f4c22b84151ab625e42e98d010d62328403286e11529060e2e0867d1f0a0f6c20f8eaf06f505ce043836b2399043e54d808709a21364087410b81a6042c07b416f830a092a094c7f7025104fe395813e82db01749fe41098a1e04220b4c50f07f9059628783f882c7143c1ff40698a6201a20b0c52b00d1057e2978068829f0fc40344105820a01a2083c10700d105362aa8068829316ac03441478b4e01a20a1c3f700d105061f7806882531bcc15e40ed825203b2089c291022504fe03f819480472024011404b8cae012a000c00106f103fe40980fe804b00941bd413d89f61242096c7171d0d04ae2b3833882530a9c05f4125a56a021a091c409011904869058066823f3614002411996da021a088c37b237e004e06984fb0025043e54a810392c62a4a080c095017e01c46d6808c8013002475c40fd8012040a07dc009027d039600480e481f3002414c40f780124afa07ac00910410206004808081e7002494240ef8012077a075c009065d03a6004831681cf002429440e380121aea070c0092311037e00487f280b7002402d40db801248b206ac00922e9034e004917281a300245b340cf80124482065c00913fd030e00489ee8183002454440bf80122cc205ec009136d02e60048ad6816f002441d40ad8012142a054c009169d029e00482be8133002455f409580122d52048c00916b5023e004883c811b0024576408b80121432044c0091625021e0048aa4810b0024535407580121a2a038c009168d019e0048b3c80cb2a9c29d8a9a80c3024431540498092023c046405f894a04aa024c00922a2012416680490e221b1c35380d100be3b7c30986770741) (ReplayFast.packedGroup 6 0x132002c01f01a600542e080cf01a6009403f8005012a0234231801f08da1fdc2e08073002a008c01e80f901ca14d42b1814d004e15ec09080e7011e02a408b808901a23ed448a8911109a2fac050408f8fee23fa03fc0250f12021a039c01f08da034c012809501ca01cc41780bf05da0dec012808d00e2190c00a80e5026a1efc07d800902520532039c0d301ca0bb400a87bb01a501660f587290d51013641782b10f82097c0e7402581ee009407c803d051e0034554804d0cee1994756404d86f600544644025804a18dc1bd801511920132021c1070e26010a012c37b01a60394637803d051e005401180f901ca4a9c012811701f6003455487f1000603dc02c8a9b00da2a7c0398535029a15ec223873480e703dc02c80ce80db139c01385631ac1009603f8123007a0a3c0068aa9254e1fc44c38015004603140728319152e132407b80591536083c23185950f922a7c4b3896912d600944268d41123203ec29281f70bb63b5c22f824480b3157c27b848f06da016200ac01501ed008e01e80730046021a035c1af0f91005600f80150d9e034a00ac06d00d6005404a85c100b611b4072831901f601e404740298b82022406885250051023e358837b0006034c34a86e51262158c4b481af19890056035806d0b82016c358803d051e4a9c03f81230cae118c06986cf01f63aac3a68003002901fe039811101f101b601e80e500fe0a3c0368a9a80ff02fc072806d9302034a035c6d901a5019e7638161028230d202bc10502bd01562c385850f8e1d540fb8f0b00da05ba026c779024100c6082806880031df404e8013017a02a40048071012a021404480c1033e1bcc32280d31836030c02d80bf01ea06949a48d3f1b66259c0c98197035621ec66b93b90002054a009c09d0062004c0698c1b040a030c193809711c61ac402680a900e20254042808901ea1bcc02a813100b6067c9318965125e000c34a4055817e02e401e8ccb1e4a024a026c04d01a6027401880131836030c3be800d0077016c01d404d802601cc0098087010a0a3404c403b82322a7c5508aa9152e2a6c5d68792806319f473a402d8efa00b42bd8a9a80570e6c1a7400980120dea011c28d01090026358800900463f0c02a402380621ac40158023012200242af80a92156067c04a80e101e63d944b3809919b600ec247836d251500ee27084f7011202143988086805700c4004802b00462604048402b806200240158435006200ec004402b8d6200c4015808d01320024026843b01a5013627b808509c2022441b82eb0db601c461e80dd018100ee51c80d280630024358803080570024358802b0063038c7e180308057002402b802318360242004c0a90d6200ec0338009033e01ac038808f0046025404886f306f601ec05c802b011a026401ac36b012a01c4471861301de03040be825480570dec03580710012067c05f86b10076019c0478023012202a404a86b90d6e026c49e894510aa335c321807b01fa02e405e80990e12013401a802b010e03941928c8105b60682015c06b00e2023c04a86430d6200ec0338009033e008c04880a90d721adc1bd809b127a335c67e8377017a02fc03d80b901321c2402680350de633940608007109a422404489431232118c1d480fd00fe0d9401585db0afa02b204dc3a900f603f405c80a900e2025437980bf04f20404060809f1b2201fe03f8e6b1a4e158a03fc23b00f60ea4003807f030e158c3df849705e2029203fc22101b622840d3865100fe026c852402b8056032a04fc0bf011203d42ca408f8012067c01d837b00ce06d402a406b8076019c004819f0d62023c32f8e7f025a1c5c30586eb013e110c035409f840e1dbc0de8188811f00240cf8023012200ec03386b1011e199401380c90cca182c013835f013e1efc2b18c4d084604fc0318c2b1f7d027e6d290a4811f00240cf8023012200ec03386b106f601be04787bf214a0db4037409b88fe058c4b7408f932e001c2b485670f6a01dc09f822106ca30ac0b489a305aa348408481450fc901ae1dd8e6080130dec004805581aa0242024c3650c150026004803b00ce1ac417689970f7e20b429a814d00f20122028d2fb0131012605f857b132e1f9c02840278cca4f7a004c03b015201940138071001202e407e805512da21544b2892f12ce336c3e180e10132024407e80b900ce02fc05e86b1132e021c07280b70f8a3de45cc873b009203042008e85214a07843df806b0ac5009e03280910076019c3e186b1132e009c05b4083816e265a032c783010d017e33b88c880ab24dc17f8098809f023404e807080970b5c16e87bf0121012602789330d89011e25c80e91d5e032a005c149028e002a01dc787010d00d60ad81550ed500ce2a98a870cba2baa018c0a9012a1acc033402381521ad404a400d80ee003454d80870ef22a741bd80d30abe05e482c401980363ee2006c00d00322a4c1bd809d01ed0066085808701ca2a44406800d130e001c26c804715420064358800301a603dc36c8aa30cae0154155879314e225344a58955125e2e0448c86950de21bdc8778031151e063c2ba907704f9006600680191546008c2ba8c3b01a5008e00c8aa30046001c01a8033122500d600c8aa30046021c26c810b152220342e9845701a6003400c8aa301fe03da011c5c1000e))) (q (q (ReplayFast.packedGroup 6 0x15341bd8015055e03dc010805b001e001c0868001012e305400b4001821a0274000803a802f001c0078021021a0054157805b012e022c4a5884b002e053402e8492802f016c03f8e9d0dea19ac55d890f161d001e0078015055e03dc010805b0036486400b814d008e3bdc019809712a6252c6a08beb007a33142ba8006802f003c00a82af01ee008402d801712ce2594641888900623bdc29a802c8063032c04b401b801e005405382af01ee008402d8003013a032c019809712a6252c6a08beb00360534005805b00060bb40038077019e00c42ba86b121aa33143788d108037008402d8015055e03dc04e80cb012e252c5f5800f002f1df4006400f802a03dc010805b00061b3c09b8637002e0434878894b17d6006c09a836b001e1aa43788dff00fe0534033401b81ee000c09b86370042016c08690f112962fac33180230d9e01fc37886a90d4e006c78f8634802b0dec0208021002a043400281a901ee016c00183190026022c04b8953129635045d28beb2872195c022921918ce00f407680351989011607b8003004e010e372907f00e5010607b837b007f1b3c00188e3026900561bd803f0082486401c8005035203dc010805b00060c6411a80cb0472025c4a9894b1a822fac00a803d198a0154231877d152500f6550803d1a2101061bd80f70cca00e401f80050042016c11a80cb012e252c5f5801505f201040c380c9030e158c001802718b6182417a84971d9a0b52020c3410c2100fe07b837b000608d409a403980421da201ac46300a900c60d18227022a011200bc003026a138c03280168047000c17680228057260407b402186f60066010800280230f74821400d954208ac54d4007800e1efc164815e8007000c1bd400780ae316a001c007000600c407e40078006037c7f680f2800703dc00680b9007e06d4001836b000e1b3c00786a90de2026404e8034800f02740388095001202a400980c100a624f466b80508007003400880f7007e06d405c80030d9e0064003807706ca012409d807508fe01a41298ec707da4292003c071011a025400380bf010e022407a9065007223f44808535060a23740258d3b06a2184c0be80050162125a00cc0590e42010400c4003807e00340548009011a004407b81b5012a02fc01580710c861bcc655893b125e000c702402b81ee00fc015806f0cca0d0465e402b81ee00ac01fc0f7007e00444cb888b016d00fe00880f7007e314c05b86cf001a067c05f80b900f601c402180990226030433b934f0c16061c1b68563114900fe006819f0152023400880f7132e02dc03d805f001a01c4043803f0171017e00880f7132e02dc36c805e807f0304325903101310036006803e80331c843548e4100c23c7c33280188057265c00887b1005501a636780070ac6159c0f4816d1d0633ac1b281648057316c371800700ee0d9409f8c1f092e05a4051802b011500fe01f877d002203dc03486d9021e2a6c04180e5011e040c5548a9f0c8e1e4c4a58beb08e5023e00880f700d21b640878083153e039402192ef02062aa4323879312962fac6d387ca810701a403dc0f70cbe1b6446440698022020c07b40658ad225c2031c7c90de2052a021c14d194602dc36487bf214a0504021806880bb022c766807b091d0136082807b092e123c051808a80230044018c55f102a428407b400d8efa0032008c01109ee157c6b080f6802f005c1778180802f4ab402e818080230044279855f025d00467f6801101c2067c00b809301ed005e0438099012a02142af80eb01121cc405a8cdb1406259c7b280a9009a03da008c55f0062005c00888b309c2123c0328ec70d9e307c1b6812700c6080c3568ceb02c901965c8848f0f7e271c1a489b08023005c018855f01ee3b1c89c800501d6025c4aa887f0022255c42a894b17d60b5c8528b93080201946898fcb0de2075c353406581223e640478bf500ca2b2200bc03101ee005c049c55f09c201ce60f85be802f0014075809712962fac03980168063157c0498031009b01347634031809a024c2af87bd255a00c40828f032122057a049c04d0125025e3be8793086e2a8a049c0f70abe1ef43df8c5b020a057c03d9090809b157c852804d17623d44780806880cb0c7c0328320812329747cc8a6e80cb0544032408f96b23e64588407f9f961f242bd8b0880f701a473e815e80e701ec0398ac880fb00ac0b4807d0896321a03dc58b24f501ce5878ab116220bfc7b240619c821c84030406582ae17ba026c04d1d9a01a40af84172121013624984970bca105c0b0403d8efa0022013ccbd004e0db42b19156806f190c09440258ace01ec37180ce803f02040cf401598a200541768ec1003e1f32011c14d255a00c40a185be803f31440a687bf1d8215d42c0816102be007c0118025006e041462d4037829a057c0b08f0324fd00960bb8f65161d008e0a692ad1d8e046c7818496803f05340af8161003e0414956401f87ba3b049f7809d1aa6447c0bb89cf161d00560a68ec10f8602dc44c87b90f7a08440b0815f17620472005c14d01660c24005808b09263b340af844b00d1002e0a6800b02c2053c03b4005804a001407280f904ca0a1c00a8985012100560128064800b03dc01280f900460014043867d006e1e2408f4005804a005401180f901ca034c00280bf05da) (ReplayFast.packedGroup 4 0x1c0008003063200fc0078009015201e404c800500162604044858b011a1f0c04a80bf00b603443a1846312b2164c4b3896912d602d466d884d1a8224643a98ed71b7600a2005c0f7000e0004044803f0152003c046800b00e2000c00c814d004e013462d400b8002025400e8fd3003202fa003c003000e31bc00180c71b11001e001802b0002000c040837b000203dc0cf801300f202a4004805b017e02540018319001e023400380710c8600dc655814d12722fac035400781ee004c00384e7008601b2003c0f7001e19940098003004a001c0a68027061e1b940648003001604147e6401386f600040cf80bf01ee00342bd8003022e0214367805b012a0bb406780630a6a15a44b58919014a39dc0b8808c8003000c0858000801f00fc00940078cca000c1a080270dc601f403b4001a2720dec003800101ee053475f800701ee00340108001029a033c6b08c5b09ce0132006c14d000600fc7638c3506da0504017400786f600044328007000203dc010805b001e00e43be8a8f14e23aac006865912ce335c6418ce521e22a7c08684d903f22a4a007c007000203dc010805b00061b3c08b8137021a18dc878894b17d601fc37886a913463b141b68c350295001e00280f7007e004c010805b00721df40068a9312ce136464180968003)) (q (ReplayFast.packedGroup 2 0x40cf837b017e0014060809900060c6400480a9000e025402d807900223314035857b029900464b3896919ae350497d8e73009d003e011800305da1efc03185350ac625940088940801702040014007800620b400340018006207c00040078db21802002c37b000a31bc00140058006000400f837b01ee) (ReplayFast.packedGroup 1 0x34c001802b0002002c1bd8001017e000c0cf80f7000a229c367800d00b615ec007400581ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  intro h58 h89 h93
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3277,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1905,(R Z2564 u49 49)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3439,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4041,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2063,Z2691⟩,⟨⟨(R u93 Z609 93),Z3721,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1543,Z4120,Z1543,Z1543⟩,Z2267,Z2814⟩,⟨⟨Z856,Z3904,Z856,Z856⟩,Z1754,Z2388,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3299,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1129 7),Z3991,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1947 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z437,Z3517,Z437,Z437⟩,⟨Z1388,(R Z4058 u90 90),Z1388,Z1388⟩,(R Z2192 u41 41),Z2730⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1610,Z4136,Z1610,Z1610⟩,(R (R Z2302 u41 41) u61 61),Z2843⟩,⟨⟨Z931,Z3922,Z931,Z931⟩,Z1795,Z2415,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3318,Z190,Z190⟩,⟨Z1172,Z4007,Z1172,Z1172⟩,(R u71 Z1988 71),Z2652⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3614,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,⟨(R u93 (R u89 Z1455 89) 93),(R Z4075 u91 91),(R u93 (R u89 Z1455 89) 93),(R u93 (R u89 Z1455 89) 93)⟩,Z2227,Z2768⟩,⟨⟨(R u71 Z723 71),Z3830,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1638,Z4152,Z1638,Z1638⟩,Z2341,Z2862⟩,⟨⟨Z980,Z3938,Z980,Z980⟩,Z1833,Z2435,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1202,Z4024,Z1202,Z1202⟩,Z2025,Z2675⟩,⟨⟨Z559,Z3660,Z559,Z559⟩,⟨Z1497,Z4104,Z1497,Z1497⟩,Z2250,Z2794⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,Z1724,Z2368,Z2890⟩,⟨⟨Z1004,Z3957,Z1004,Z1004⟩,Z1866,Z2465,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3281,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3452,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1376,Z4045,Z1376,Z1376⟩,Z2156,Z2696⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3737,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨(R u93 Z1562 93),Z4124,(R u93 Z1562 93),(R u93 Z1562 93)⟩,Z2271,Z2819⟩,⟨⟨(R (R Z892 u81 81) u90 90),(R Z3908 u90 90),(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1772,Z2393,(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3303,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1144 71),Z3995,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1952,Z2630⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3550,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨Z1392,(R Z4062 u90 90),Z1392,Z1392⟩,(R (R Z2196 u41 41) u59 59),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3791,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1618,Z4140,Z1618,Z1618⟩,Z2317,Z2847⟩,⟨⟨Z951,Z3926,Z951,Z951⟩,Z1799,Z2420,Z3158⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3327,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1181,Z4011,Z1181,Z1181⟩,(R u71 Z1997 71),Z2656⟩,⟨⟨Z532,Z3619,Z532,Z532⟩,⟨(R u93 (R u89 Z1460 89) 93),Z4092,(R u93 (R u89 Z1460 89) 93),(R u93 (R u89 Z1460 89) 93)⟩,Z2231,Z2781⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u65 Z1670 65),Z4156,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2354,Z2875⟩,⟨⟨Z987,Z3943,Z987,Z987⟩,Z1837,Z2446,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1212,Z4028,Z1212,Z1212⟩,Z2035,Z2679⟩,⟨⟨Z566,Z3683,Z566,Z566⟩,⟨(R u93 Z1509 93),Z4108,(R u93 Z1509 93),(R u93 Z1509 93)⟩,Z2254,Z2801⟩,⟨⟨Z781,Z3884,Z781,Z781⟩,Z1731,Z2374,Z2903⟩,⟨⟨(R u93 Z1039 93),Z3961,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1879,Z2469,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3291,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1103 70),Z3981,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1925 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3488,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1380,(R Z4050 u90 90),Z1380,Z1380⟩,(R Z2165 u105 105),Z2703⟩,⟨⟨(R u6 Z647 6),Z3758,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1570,Z4128,Z1570,Z1570⟩,Z2278,Z2834⟩,⟨⟨Z900,Z3914,Z900,Z900⟩,Z1777,Z2398,(R u58 Z3066 58)⟩⟩,⟨⟨⟨Z141,Z3307,Z141,Z141⟩,⟨(R u71 Z1152 71),Z3999,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1967 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z480,Z3574,Z480,Z480⟩,⟨Z1418,(R Z4067 u91 91),Z1418,Z1418⟩,(R (R Z2219 u105 105) u123 123),Z2753⟩,⟨⟨(R u7 Z688 7),Z3806,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1623,Z4144,Z1623,Z1623⟩,(R (R Z2327 u105 105) u125 125),Z2854⟩,⟨⟨Z972,Z3930,Z972,Z972⟩,Z1820,Z2425,Z3198⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3335,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1189,Z4015,Z1189,Z1189⟩,(R u71 Z2003 71),Z2660⟩,⟨⟨Z537,Z3641,Z537,Z537⟩,⟨(R u93 Z1468 93),Z4096,(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2235,Z2785⟩,⟨⟨Z745,Z3861,Z745,Z745⟩,⟨Z1693,Z4160,Z1693,Z1693⟩,Z2359,Z2882⟩,⟨⟨Z993,(R Z3947 u90 90),Z993,Z993⟩,Z1846,Z2453,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u58 Z1287 58),(R Z4032 u90 90),(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z2048,Z2683⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,⟨(R u93 Z1517 93),Z4112,(R u93 Z1517 93),(R u93 Z1517 93)⟩,Z2259,Z2806⟩,⟨⟨Z789,Z3896,Z789,Z789⟩,Z1742,Z2379,Z2909⟩,⟨⟨(R u6 Z1060 6),Z3965,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1889,Z2482,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3295,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1118 7),(R Z3985 u91 91),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1940 70),Z2601⟩,⟨⟨Z424,Z3510,Z424,Z424⟩,⟨Z1384,(R Z4054 u90 90),Z1384,Z1384⟩,(R Z2169 u122 122),(R Z2723 u49 49)⟩,⟨⟨(R u70 Z661 70),Z3762,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1587,Z4132,Z1587,Z1587⟩,(R Z2298 u41 41),Z2838⟩,⟨⟨Z907,Z3918,Z907,Z907⟩,Z1784,Z2411,Z3097⟩⟩,⟨⟨⟨Z164,Z3314,Z164,Z164⟩,⟨Z1158,Z4003,Z1158,Z1158⟩,(R u7 Z1976 7),Z2648⟩,⟨⟨Z493,Z3579,Z493,Z493⟩,⟨(R (R Z1422 u90 90) u91 91),(R Z4071 u91 91),(R (R Z1422 u90 90) u91 91),(R (R Z1422 u90 90) u91 91)⟩,Z2223,Z2757⟩,⟨⟨(R u7 Z703 7),Z3826,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1634,Z4148,Z1634,Z1634⟩,Z2331,Z2858⟩,⟨⟨Z976,Z3934,Z976,Z976⟩,Z1825,Z2431,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3351,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1194,Z4020,Z1194,Z1194⟩,Z2016,Z2665⟩,⟨⟨Z553,Z3653,Z553,Z553⟩,⟨Z1492,Z4100,Z1492,Z1492⟩,Z2240,Z2790⟩,⟨⟨Z752,Z3866,Z752,Z752⟩,⟨Z1707,Z4164,Z1707,Z1707⟩,Z2363,Z2886⟩,⟨⟨Z1000,Z3953,Z1000,Z1000⟩,Z1850,Z2459,Z3247⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3433,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1330,Z4037,Z1330,Z1330⟩,Z2059,Z2687⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨Z1534,Z4116,Z1534,Z1534⟩,Z2263,Z2810⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1748,Z2384,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z1074 6),Z3969,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1900 u69 69),Z2486,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1909 6),Z2579⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨(R Z1347 u59 59),Z4042,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2117,Z2692⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,⟨Z1544,Z4121,Z1544,Z1544⟩,Z2268,Z2815⟩,⟨⟨Z860,Z3905,Z860,Z860⟩,Z1760,Z2389,(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3300,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1130 7),Z3992,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1949 70),(R Z2619 u59 59)⟩,⟨⟨Z460,Z3525,Z460,Z460⟩,⟨Z1389,(R Z4059 u90 90),Z1389,Z1389⟩,(R (R Z2193 u41 41) u59 59),Z2736⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1612,Z4137,Z1612,Z1612⟩,Z2304,Z2844⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z3923,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1796,Z2416,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1174,Z4008,Z1174,Z1174⟩,(R u71 Z1991 71),Z2653⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3615,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,⟨(R u93 Z1456 93),(R Z4076 u91 91),(R u93 Z1456 93),(R u93 Z1456 93)⟩,Z2228,Z2778⟩,⟨⟨(R u71 Z726 71),Z3831,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1639,Z4153,Z1639,Z1639⟩,Z2342,Z2863⟩,⟨⟨Z981,Z3940,Z981,Z981⟩,Z1834,Z2438,Z3211⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1204,Z4025,Z1204,Z1204⟩,Z2028,Z2676⟩,⟨⟨Z563,Z3663,Z563,Z563⟩,⟨(R Z1502 u29 29),Z4105,(R Z1502 u29 29),(R Z1502 u29 29)⟩,Z2251,Z2796⟩,⟨⟨Z768,Z3881,Z768,Z768⟩,Z1725,Z2369,Z2896⟩,⟨⟨(R (R Z1025 u5 5) u29 29),Z3958,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1869,Z2466,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3282,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1920 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1377,Z4046,Z1377,Z1377⟩,Z2158,Z2698⟩,⟨⟨Z633,Z3739,Z633,Z633⟩,⟨(R u93 Z1563 93),Z4125,(R u93 Z1563 93),(R u93 Z1563 93)⟩,Z2272,Z2823⟩,⟨⟨(R (R Z895 u81 81) u90 90),(R Z3909 u91 91),(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1773,Z2394,(R u58 Z2972 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3304,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1146 71),Z3996,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z474,Z3564,Z474,Z474⟩,⟨Z1393,(R Z4064 u91 91),Z1393,Z1393⟩,Z2201,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3792,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1619,Z4141,Z1619,Z1619⟩,(R (R Z2323 u105 105) u125 125),Z2849⟩,⟨⟨Z957,Z3927,Z957,Z957⟩,Z1803,Z2421,(R u58 Z3177 58)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3328,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1184,Z4012,Z1184,Z1184⟩,(R u71 Z1999 71),Z2657⟩,⟨⟨Z533,Z3620,Z533,Z533⟩,⟨(R u93 Z1462 93),Z4093,(R u93 Z1462 93),(R u93 Z1462 93)⟩,Z2232,Z2782⟩,⟨⟨(R u71 Z732 71),Z3858,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u65 Z1673 65),Z4157,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2356,Z2878⟩,⟨⟨Z988,Z3944,Z988,Z988⟩,Z1839,Z2448,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3384,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1213,Z4029,Z1213,Z1213⟩,Z2038,Z2680⟩,⟨⟨Z567,Z3684,Z567,Z567⟩,⟨(R u93 Z1510 93),Z4109,(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2255,Z2802⟩,⟨⟨Z784,Z3885,Z784,Z784⟩,Z1733,Z2376,Z2906⟩,⟨⟨(R u93 Z1045 93),Z3962,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1883,Z2470,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3292,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1105,Z3982,Z1105,Z1105⟩,Z1926,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1381,(R Z4051 u90 90),Z1381,Z1381⟩,(R (R Z2166 u105 105) u122 122),Z2716⟩,⟨⟨(R u6 Z648 6),Z3759,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u93 Z1575 93),Z4129,(R u93 Z1575 93),(R u93 Z1575 93)⟩,Z2285,Z2835⟩,⟨⟨Z902,Z3915,Z902,Z902⟩,Z1778,Z2399,(R Z3077 u59 59)⟩⟩,⟨⟨⟨Z161,Z3308,Z161,Z161⟩,⟨(R u71 Z1153 71),Z4000,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),(R Z2645 u123 123)⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,⟨Z1419,(R Z4068 u91 91),Z1419,Z1419⟩,(R (R Z2220 u105 105) u123 123),Z2754⟩,⟨⟨(R u7 Z694 7),Z3817,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1625,Z4145,Z1625,Z1625⟩,(R (R Z2328 u105 105) u125 125),Z2855⟩,⟨⟨Z973,Z3931,Z973,Z973⟩,Z1821,Z2427,Z3199⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3337,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1190,(R Z4016 u90 90),Z1190,Z1190⟩,(R u71 Z2004 71),Z2662⟩,⟨⟨Z550,Z3645,Z550,Z550⟩,⟨(R u93 (R u89 Z1471 89) 93),Z4097,(R u93 (R u89 Z1471 89) 93),(R u93 (R u89 Z1471 89) 93)⟩,Z2236,Z2786⟩,⟨⟨Z746,Z3862,Z746,Z746⟩,⟨Z1694,Z4161,Z1694,Z1694⟩,Z2360,Z2883⟩,⟨⟨Z994,(R Z3948 u90 90),Z994,Z994⟩,Z1847,Z2456,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u58 Z1289 58),(R Z4033 u91 91),(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z2049,Z2684⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,⟨Z1522,Z4113,Z1522,Z1522⟩,Z2260,Z2807⟩,⟨⟨Z790,Z3897,Z790,Z790⟩,Z1744,Z2381,Z2910⟩,⟨⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1890,Z2483,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3296,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1120 7),(R Z3986 u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1941 70),Z2613⟩,⟨⟨Z427,Z3512,Z427,Z427⟩,⟨Z1385,(R Z4055 u90 90),Z1385,Z1385⟩,Z2170,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3763,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1595,Z4133,Z1595,Z1595⟩,(R (R Z2299 u41 41) u61 61),Z2839⟩,⟨⟨Z911,Z3919,Z911,Z911⟩,Z1786,Z2412,Z3098⟩⟩,⟨⟨⟨Z187,Z3315,Z187,Z187⟩,⟨Z1163,Z4004,Z1163,Z1163⟩,(R u7 Z1977 7),Z2649⟩,⟨⟨Z500,Z3598,Z500,Z500⟩,⟨(R (R Z1423 u90 90) u91 91),(R Z4072 u91 91),(R (R Z1423 u90 90) u91 91),(R (R Z1423 u90 90) u91 91)⟩,Z2224,Z2758⟩,⟨⟨(R u71 Z714 71),Z3827,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1635,Z4149,Z1635,Z1635⟩,Z2332,Z2859⟩,⟨⟨Z977,Z3935,Z977,Z977⟩,Z1826,Z2432,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3352,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1196,Z4021,Z1196,Z1196⟩,Z2019,Z2666⟩,⟨⟨Z554,Z3654,Z554,Z554⟩,⟨Z1493,Z4101,Z1493,Z1493⟩,Z2241,Z2791⟩,⟨⟨Z755,Z3868,Z755,Z755⟩,⟨Z1718,Z4165,Z1718,Z1718⟩,Z2365,Z2887⟩,⟨⟨Z1001,Z3954,Z1001,Z1001⟩,Z1851,Z2460,Z3257⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3434,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1339,Z4038,Z1339,Z1339⟩,Z2060,Z2688⟩,⟨⟨Z580,Z3716,Z580,Z580⟩,⟨Z1539,Z4117,Z1539,Z1539⟩,Z2264,Z2811⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3901,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1749,Z2385,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u6 Z1076 6),Z3970,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1901 u69 69),Z2487,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3279,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1914 6),Z2580⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4043,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z2139 u41 41),Z2693⟩,⟨⟨(R u93 Z616 93),Z3724,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1552,Z4122,Z1552,Z1552⟩,Z2269,Z2817⟩,⟨⟨Z870,Z3906,Z870,Z870⟩,Z1763,Z2390,(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3301,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1139 71),Z3993,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1950 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3545,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨Z1390,(R Z4060 u90 90),Z1390,Z1390⟩,(R (R Z2194 u41 41) u59 59),Z2742⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1613,Z4138,Z1613,Z1613⟩,Z2306,Z2845⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z3924,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1797,Z2418,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1176,Z4009,Z1176,Z1176⟩,(R u71 Z1993 71),Z2654⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,⟨(R u93 Z1457 93),Z4090,(R u93 Z1457 93),(R u93 Z1457 93)⟩,Z2229,Z2779⟩,⟨⟨(R u71 Z727 71),Z3832,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u1 Z1644 1),Z4154,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2343,Z2866⟩,⟨⟨Z982,Z3941,Z982,Z982⟩,Z1835,Z2440,Z3220⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1207,Z4026,Z1207,Z1207⟩,Z2033,Z2677⟩,⟨⟨Z564,Z3670,Z564,Z564⟩,⟨(R Z1505 u29 29),Z4106,(R Z1505 u29 29),(R Z1505 u29 29)⟩,Z2252,Z2797⟩,⟨⟨Z771,Z3882,Z771,Z771⟩,Z1727,Z2371,Z2898⟩,⟨⟨(R u93 Z1032 93),Z3959,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R Z1874 u5 5),Z2467,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3283,Z35,Z35⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1921 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1378,Z4047,Z1378,Z1378⟩,Z2161,Z2699⟩,⟨⟨(R u6 Z635 6),Z3749,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u93 Z1564 93),Z4126,(R u93 Z1564 93),(R u93 Z1564 93)⟩,Z2274,Z2832⟩,⟨⟨(R (R Z896 u81 81) u90 90),(R Z3910 u91 91),(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1774,Z2395,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3305,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1148 71),Z3997,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z477,Z3566,Z477,Z477⟩,⟨Z1394,(R Z4065 u91 91),Z1394,Z1394⟩,Z2214,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z682,Z3801,Z682,Z682⟩,⟨Z1621,Z4142,Z1621,Z1621⟩,(R Z2324 u105 105),Z2850⟩,⟨⟨Z961,Z3928,Z961,Z961⟩,Z1809,Z2422,Z3178⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3331,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1186,Z4013,Z1186,Z1186⟩,(R u71 Z2000 71),Z2658⟩,⟨⟨Z534,Z3632,Z534,Z534⟩,⟨(R u93 (R u89 Z1465 89) 93),Z4094,(R u93 (R u89 Z1465 89) 93),(R u93 (R u89 Z1465 89) 93)⟩,Z2233,Z2783⟩,⟨⟨Z735,Z3859,Z735,Z735⟩,⟨(R u65 Z1679 65),Z4158,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2357,Z2880⟩,⟨⟨Z991,Z3945,Z991,Z991⟩,Z1840,Z2449,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1214,Z4030,Z1214,Z1214⟩,Z2042,Z2681⟩,⟨⟨Z568,Z3686,Z568,Z568⟩,⟨(R u93 Z1511 93),Z4110,(R u93 Z1511 93),(R u93 Z1511 93)⟩,Z2257,Z2803⟩,⟨⟨Z786,Z3886,Z786,Z786⟩,Z1736,Z2377,Z2907⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z3963,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1884,Z2478,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3293,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1113 7),(R Z3983 u90 90),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1382,(R Z4052 u90 90),Z1382,Z1382⟩,(R (R Z2167 u105 105) u122 122),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u6 Z651 6),Z3760,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u93 Z1576 93),Z4130,(R u93 Z1576 93),(R u93 Z1576 93)⟩,Z2291,Z2836⟩,⟨⟨Z903,Z3916,Z903,Z903⟩,Z1780,Z2409,Z3095⟩⟩,⟨⟨⟨Z162,Z3309,Z162,Z162⟩,⟨(R u71 Z1155 71),Z4001,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1973 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z484,Z3577,Z484,Z484⟩,⟨Z1420,(R Z4069 u91 91),Z1420,Z1420⟩,(R Z2221 u123 123),Z2755⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1626,Z4146,Z1626,Z1626⟩,Z2329,Z2856⟩,⟨⟨Z974,Z3932,Z974,Z974⟩,Z1823,Z2429,Z3200⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3339,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1191,(R Z4017 u91 91),Z1191,Z1191⟩,Z2005,Z2663⟩,⟨⟨Z551,Z3651,Z551,Z551⟩,⟨(R (R u93 Z1478 93) u125 125),Z4098,(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩,Z2238,Z2787⟩,⟨⟨Z749,Z3863,Z749,Z749⟩,⟨Z1696,Z4162,Z1696,Z1696⟩,Z2361,Z2884⟩,⟨⟨Z996,(R Z3949 u91 91),Z996,Z996⟩,Z1848,Z2457,Z3245⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1290 u25 25),Z4035,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2051,Z2685⟩,⟨⟨Z577,Z3696,Z577,Z577⟩,⟨Z1523,Z4114,Z1523,Z1523⟩,Z2261,Z2808⟩,⟨⟨Z791,Z3898,Z791,Z791⟩,Z1745,Z2382,Z2911⟩,⟨⟨(R u6 Z1071 6),Z3967,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1892,Z2484,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3297,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1122 7),Z3989,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z433,Z3514,Z433,Z433⟩,⟨Z1386,(R Z4056 u90 90),Z1386,Z1386⟩,Z2179,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u70 Z667 70),Z3764,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1601,Z4134,Z1601,Z1601⟩,(R Z2300 u61 61),Z2840⟩,⟨⟨Z913,Z3920,Z913,Z913⟩,Z1789,Z2413,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3316,Z188,Z188⟩,⟨Z1167,Z4005,Z1167,Z1167⟩,(R u7 Z1978 7),Z2650⟩,⟨⟨Z507,Z3602,Z507,Z507⟩,⟨(R (R Z1424 u90 90) u91 91),(R Z4073 u91 91),(R (R Z1424 u90 90) u91 91),(R (R Z1424 u90 90) u91 91)⟩,Z2225,Z2764⟩,⟨⟨(R u71 Z720 71),Z3828,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1636,Z4150,Z1636,Z1636⟩,Z2333,Z2860⟩,⟨⟨Z978,Z3936,Z978,Z978⟩,Z1827,Z2433,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1198,Z4022,Z1198,Z1198⟩,Z2022,Z2667⟩,⟨⟨Z555,Z3656,Z555,Z555⟩,⟨Z1494,Z4102,Z1494,Z1494⟩,Z2242,Z2792⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,⟨Z1721,Z4166,Z1721,Z1721⟩,Z2366,Z2888⟩,⟨⟨Z1002,Z3955,Z1002,Z1002⟩,Z1852,Z2461,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3436,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4039,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2061,Z2689⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3718,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1540,Z4118,Z1540,Z1540⟩,Z2265,Z2812⟩,⟨⟨Z845,Z3902,Z845,Z845⟩,Z1751,Z2386,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u6 Z1077 6),Z3971,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1902 u69 69),Z2541,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3280,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1915 6),Z2583⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1375,Z4044,Z1375,Z1375⟩,Z2154,Z2695⟩,⟨⟨(R u93 Z622 93),Z3735,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1553,Z4123,Z1553,Z1553⟩,Z2270,Z2818⟩,⟨⟨Z884,(R Z3907 u90 90),Z884,Z884⟩,Z1769,Z2392,(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3302,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1142 71),Z3994,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1951 70),Z2626⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3546,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,⟨Z1391,(R Z4061 u90 90),Z1391,Z1391⟩,(R Z2195 u59 59),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1614,Z4139,Z1614,Z1614⟩,Z2311,Z2846⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3925,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1798,Z2419,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1178,Z4010,Z1178,Z1178⟩,(R u71 Z1994 71),Z2655⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,⟨(R u93 (R u89 Z1459 89) 93),Z4091,(R u93 (R u89 Z1459 89) 93),(R u93 (R u89 Z1459 89) 93)⟩,Z2230,Z2780⟩,⟨⟨(R u71 Z729 71),Z3847,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u1 Z1653 1),Z4155,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2345,Z2872⟩,⟨⟨Z985,Z3942,Z985,Z985⟩,Z1836,Z2445,Z3231⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1210,Z4027,Z1210,Z1210⟩,Z2034,Z2678⟩,⟨⟨Z565,Z3677,Z565,Z565⟩,⟨(R Z1506 u29 29),Z4107,(R Z1506 u29 29),(R Z1506 u29 29)⟩,Z2253,Z2800⟩,⟨⟨Z775,Z3883,Z775,Z775⟩,Z1730,Z2372,Z2902⟩,⟨⟨Z1034,Z3960,Z1034,Z1034⟩,(R Z1875 u5 5),Z2468,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3284,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1924 6),(R Z2590 u113 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3479,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1379,(R (R Z4048 u90 90) u91 91),Z1379,Z1379⟩,(R (R Z2164 u105 105) u122 122),Z2700⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1569,Z4127,Z1569,Z1569⟩,Z2276,Z2833⟩,⟨⟨Z898,Z3913,Z898,Z898⟩,Z1775,Z2396,(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3306,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1150 71),Z3998,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩,⟨⟨Z478,Z3572,Z478,Z478⟩,⟨Z1395,(R Z4066 u91 91),Z1395,Z1395⟩,(R (R Z2217 u105 105) u123 123),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z686,Z3803,Z686,Z686⟩,⟨Z1622,Z4143,Z1622,Z1622⟩,(R (R Z2325 u105 105) u125 125),Z2853⟩,⟨⟨Z968,Z3929,Z968,Z968⟩,Z1818,Z2424,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3333,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1187,Z4014,Z1187,Z1187⟩,(R u71 Z2002 71),Z2659⟩,⟨⟨Z536,Z3637,Z536,Z536⟩,⟨(R u93 (R u89 Z1466 89) 93),Z4095,(R u93 (R u89 Z1466 89) 93),(R u93 (R u89 Z1466 89) 93)⟩,Z2234,Z2784⟩,⟨⟨Z739,Z3860,Z739,Z739⟩,⟨(R (R Z1687 u105 105) u113 113),Z4159,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2358,Z2881⟩,⟨⟨Z992,Z3946,Z992,Z992⟩,Z1842,Z2450,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1286,Z4031,Z1286,Z1286⟩,Z2045,Z2682⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,⟨(R u93 Z1516 93),Z4111,(R u93 Z1516 93),(R u93 Z1516 93)⟩,Z2258,Z2805⟩,⟨⟨Z787,Z3895,Z787,Z787⟩,Z1741,Z2378,Z2908⟩,⟨⟨Z1057,Z3964,Z1057,Z1057⟩,Z1886,Z2479,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3294,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1116 7),(R Z3984 u90 90),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨Z421,Z3509,Z421,Z421⟩,⟨Z1383,(R Z4053 u90 90),Z1383,Z1383⟩,(R (R Z2168 u105 105) u122 122),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z656,Z3761,Z656,Z656⟩,⟨(R Z1585 u91 91),Z4131,(R Z1585 u91 91),(R Z1585 u91 91)⟩,(R (R Z2297 u41 41) u61 61),Z2837⟩,⟨⟨Z905,Z3917,Z905,Z905⟩,Z1783,Z2410,Z3096⟩⟩,⟨⟨⟨Z163,Z3310,Z163,Z163⟩,⟨(R u71 Z1156 71),Z4002,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),Z2647⟩,⟨⟨Z490,Z3578,Z490,Z490⟩,⟨Z1421,(R Z4070 u91 91),Z1421,Z1421⟩,(R (R Z2222 u105 105) u123 123),Z2756⟩,⟨⟨(R u7 Z700 7),Z3825,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1628,Z4147,Z1628,Z1628⟩,Z2330,Z2857⟩,⟨⟨Z975,Z3933,Z975,Z975⟩,Z1824,Z2430,Z3204⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3341,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1193,Z4019,Z1193,Z1193⟩,Z2011,Z2664⟩,⟨⟨Z552,Z3652,Z552,Z552⟩,⟨Z1481,Z4099,Z1481,Z1481⟩,Z2239,Z2788⟩,⟨⟨Z751,Z3864,Z751,Z751⟩,⟨Z1705,Z4163,Z1705,Z1705⟩,Z2362,Z2885⟩,⟨⟨Z998,(R Z3950 u91 91),Z998,Z998⟩,Z1849,Z2458,Z3246⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3432,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1328,Z4036,Z1328,Z1328⟩,Z2054,Z2686⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨(R Z1533 u90 90),Z4115,(R Z1533 u90 90),(R Z1533 u90 90)⟩,Z2262,Z2809⟩,⟨⟨(R u1 Z798 1),Z3899,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1746,Z2383,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z1073 6),Z3968,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1895,Z2485,Z3272⟩⟩⟩,⟨⟨⟨⟨Z88,Z3298,Z88,Z88⟩,⟨(R u7 Z1127 7),Z3990,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1946 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z434,Z3515,Z434,Z434⟩,⟨Z1387,(R Z4057 u90 90),Z1387,Z1387⟩,(R (R Z2191 u41 41) u59 59),Z2729⟩,⟨⟨(R u70 Z668 70),Z3775,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1609,Z4135,Z1609,Z1609⟩,(R (R Z2301 u41 41) u61 61),Z2841⟩,⟨⟨Z916,Z3921,Z916,Z916⟩,Z1794,Z2414,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z189,Z3317,Z189,Z189⟩,⟨Z1170,Z4006,Z1170,Z1170⟩,Z1979,Z2651⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3613,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,⟨(R (R Z1425 u90 90) u91 91),(R Z4074 u91 91),(R (R Z1425 u90 90) u91 91),(R (R Z1425 u90 90) u91 91)⟩,Z2226,Z2765⟩,⟨⟨(R u71 Z721 71),Z3829,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1637,Z4151,Z1637,Z1637⟩,Z2335,Z2861⟩,⟨⟨Z979,Z3937,Z979,Z979⟩,Z1828,Z2434,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1200,Z4023,Z1200,Z1200⟩,Z2023,Z2674⟩,⟨⟨Z556,Z3658,Z556,Z556⟩,⟨Z1496,Z4103,Z1496,Z1496⟩,Z2243,Z2793⟩,⟨⟨Z760,Z3876,Z760,Z760⟩,⟨Z1722,Z4167,Z1722,Z1722⟩,Z2367,Z2889⟩,⟨⟨Z1003,Z3956,Z1003,Z1003⟩,Z1860,Z2464,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4040,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2062,Z2690⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1541,Z4119,Z1541,Z1541⟩,Z2266,Z2813⟩,⟨⟨Z847,Z3903,Z847,Z847⟩,Z1752,Z2387,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z1086 70),Z3972,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1904 u69 69),Z2560,Z3276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
