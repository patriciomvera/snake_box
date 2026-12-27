import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2479013 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 16846250171) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 16107233392) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 141302345490653)) (node (node (lf 7748434236364146507923) (lf 70926084087873) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 128654135607336) (lf 16040452267) (lf 16040452267)) (lf 128107668971721) (lf 136905372803303)) (node (node (lf 87421711769747) (lf 3506473) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 17047289982) (lf 105015777091735) (lf 105015777091735)) (lf 121510599237781) (lf 139104396091621)) (node (node (lf 7084274890716363292816) (lf 3441009) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1414164371814563866) (lf 68725987057755) (lf 141303419314385))) (node (node (node (lf 6198790635083801870468) (lf 1153060609606910140) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 1638417) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 9445746397716005126304)) (node (node (lf 6641530511650192507012) (lf 141304224555201) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 9150666052579048063176)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813353) (lf 138553095848026) (lf 31339772813353) (lf 31339772813353)) (lf 6510288921) (lf 69826572574767)) (node (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 9224227823600260169882) (lf 121510733455517) (lf 1859795))) (node (node (node (lf 918828892453732484) (lf 141304358887647) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 16643981329) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691389089) (lf 130307497681061)) (node (node (lf 819742003801809030) (lf 3383707) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550856883) (lf 105565599039546) (lf 12550856883) (lf 12550856883)) (lf 14966972619) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023593) (lf 16108011632) (lf 66524816023593) (lf 66524816023593)) (lf 1117015867454554312) (lf 140203773485231)) (node (node (lf 8412526037914533249156) (lf 10201636888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665325) (lf 1826911) (lf 16712130743))) (node (node (node (lf 270353) (lf 70927023841345) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 15436283928) (lf 12684992677) (lf 12684992677)) (lf 9445602264933327044768) (lf 131407143526567)) (node (node (lf 101715631349909) (lf 3211543) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 125357211287616) (lf 101716973625493) (lf 101716973625493)) (lf 8265082710607389065360) (lf 59930565189709)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 121510733373595) (lf 111225898279995991730552880)) (node (node (lf 127005875364007) (lf 17046741118) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808193998979228) (lf 1144037465621479630) (lf 141303956185273)))) (node (node (node (node (lf 1335443) (lf 8389500989) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 10200743953) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117047) (lf 123710025179297)) (node (node (lf 1243022086335823893) (lf 141304359002305) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8781505959783715651750) (lf 139649252048936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874296242312) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669463) (lf 15436775508) (lf 135802102669463) (lf 135802102669463)) (lf 8117540287063797563540) (lf 139104396091565)) (node (node (lf 8265006124671490523280) (lf 3539313) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399648939) (lf 53332555767885) (lf 9445818464107210014896))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 14630469649) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 15772459235)) (node (node (lf 7822230220957885309060) (lf 141303419248833) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 105565330604086) (lf 132503030833321) (lf 132503030833321)) (lf 14832738507) (lf 9150666052579047833768)) (node (node (lf 10537361557) (lf 3375425) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558553) (lf 128657893703776) (lf 35737953558553) (lf 35737953558553)) (lf 66526426865689) (lf 140203907735787)) (node (node (lf 95119098552483) (lf 3506557) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026781) (lf 139103322218709) (lf 1024121))) (node (node (node (lf 148437157003280) (lf 140204310257855) (lf 148437157003280) (lf 148437157003280)) (node (lf 4094009387) (lf 17046683665) (lf 4094009387) (lf 4094009387)) (lf 141300197744801) (lf 128108474179749)) (node (node (lf 48930482233353) (lf 3178765) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (lf 1712209) (lf 9224444023324234498250)) (node (node (lf 86441664369572614550798358) (lf 3539287) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974313) (lf 131957099724906) (lf 101717107974313) (lf 101717107974313)) (lf 1794139) (lf 9372026984762366017710)) (node (node (lf 30239724216359) (lf 12483338298) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021021) (lf 6510338079) (lf 1144050661371723958))) (node (node (node (lf 1319057) (lf 70927023743073) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 125908377215173) (lf 1108013067185963174)) (node (node (lf 119309428007061) (lf 3522841) (lf 119309428007061) (lf 119309428007061)) (node (lf 828761849185206420) (lf 136352327729216) (lf 828761849185206420) (lf 828761849185206420)) (lf 8855446076609772716176) (lf 62129722662957)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184553) (lf 122610245001371) (lf 132507192107217)) (node (node (lf 8486322024707362447494) (lf 11275395112) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356244511) (lf 1144036915530023070) (lf 1153058410315186360)))) (node (node (node (node (lf 1351813) (lf 141304224768189) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 12080021521) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 141302345474257)) (node (node (lf 117108257235091) (lf 141304358904033) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 13423247412) (lf 35737416605737) (lf 35737416605737)) (lf 129206509478091) (lf 132506789388457)) (node (node (lf 120409073868947) (lf 3408183) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 138552693194836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 990910679573102740) (lf 9298240007368016167084)) (node (node (lf 15235063971) (lf 3424633) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 68725987057693) (lf 9445818463007429755056))) (node (node (node (lf 1417361) (lf 1720445434923302974) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 96718788228421268288176160) (lf 15772442787)) (node (node (lf 3691241495) (lf 9482770504547611443392) (lf 3691241495) (lf 3691241495)) (node (lf 8855234388183685070992) (lf 123157516910646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906513101) (lf 1630363545496281130)) (node (node (lf 12684894365) (lf 3506497) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136281) (lf 139653010145376) (lf 66524279136281) (lf 66524279136281)) (lf 123709622493337) (lf 132507192058063)) (node (node (lf 125905692565667) (lf 3408255) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977629) (lf 139103053717709) (lf 1024101))) (node (node (node (lf 1302663) (lf 9445881521099733975230) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 100065759117336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197728433) (lf 1044961022799544484)) (node (node (lf 84628054252200188107210760) (lf 3293453) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916265447603) (lf 131953878499386) (lf 103916265447603) (lf 103916265447603)) (lf 123709085573325) (lf 9224435015574619766954)) (node (node (lf 14966595743) (lf 3490139) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 136355548954736) (lf 106115288719513) (lf 106115288719513)) (lf 190221686366234) (lf 9372022478413690945710)) (node (node (lf 100616656707747) (lf 14630821978) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 8523603999) (lf 13872528070709319761976))) (node (node (node (lf 10403094675) (lf 70926889590881) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 102265856147496) (lf 7449468967) (lf 7449468967)) (lf 1026937276696404100) (lf 66528037642341)) (node (node (lf 7969822186296669536392) (lf 3408159) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103861798) (lf 14631370842) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 119860996235410) (lf 139104396091627)) (node (node (lf 106113677910173) (lf 3441003) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405433594024) (lf 8191345281055680184474) (lf 132507192074417)) (node (node (lf 57728185999399) (lf 12886007872) (lf 57728185999399) (lf 57728185999399)) (lf 69823350956087) (lf 53332287299617) (lf 17114833147)))) (node (node (node (node (lf 1368199) (lf 141304224653501) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 12482723857) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 141302345441441)) (node (node (lf 99516339658901) (lf 141304224751841) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 125356405981236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128656686547147) (lf 136905372803273)) (node (node (lf 981886983818403986) (lf 3522871) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361651826838) (lf 15436824666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510288981) (lf 9298240007367613317292)) (node (node (lf 12013887651) (lf 3539321) (lf 12013887651) (lf 12013887651)) (lf 9224227824150620029098) (lf 139103322218715) (lf 2023603))) (node (node (node (lf 1679493) (lf 141304358985919) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 15704342545) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421873) (lf 130307766132963)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 136354743648356) (lf 31339638497305) (lf 31339638497305)) (lf 136904298930377) (lf 140203773485287)) (node (node (lf 125906229469349) (lf 3539327) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187765) (lf 9298167940976811344028) (lf 827445))) (node (node (node (lf 1695903) (lf 2105473) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 116558433779736) (lf 15906218155) (lf 15906218155)) (lf 7121298999747529801888) (lf 128108608643239)) (node (node (lf 119307280507029) (lf 3244303) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996995733) (lf 13423345728) (lf 103915996995733) (lf 103915996995733)) (lf 123709085556937) (lf 68727060930667)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 139654620758136) (lf 136901614297241) (lf 136901614297241)) (lf 138003676373211) (lf 111225898279995991999184976)) (node (node (lf 127005875314855) (lf 15704563818) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 140202833862863) (lf 136905775456473))) (node (node (node (lf 12013723795) (lf 70926889394241) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 119858042454056) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 132506789404901)) (node (node (lf 50029859676187) (lf 3227943) (lf 50029859676187) (lf 50029859676187)) (node (lf 1396149973036613654) (lf 15705112682) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 119311307530389) (lf 130307900350669)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 1531963) (lf 9224371956382669815962) (lf 141303419347177)) (node (node (lf 89464347826477860678582280) (lf 15033491552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705583) (lf 106390194929471084095471648) (lf 17114816747))))) (node (node (node (node (node (lf 1335429) (lf 16846119099) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 16644104312) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 123710025212065)) (node (node (lf 1220629) (lf 141304359002361) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 131952670539816) (lf 12819226791) (lf 12819226791)) (lf 1044953874766045380) (lf 132506789404873)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505339063) (lf 119860995244116) (lf 135802505339063) (lf 135802505339063)) (lf 119311307415701) (lf 132507057823949)) (node (node (lf 8264866511433774596240) (lf 3457393) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559987) (lf 53332555816989) (lf 141303419314353))) (node (node (node (lf 7379382255801213173892) (lf 1153060609606779068) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 1638545) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 9445746397715736690848)) (node (node (lf 7822122132367603810436) (lf 141303956250849) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 138550545711156) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 6241361947) (lf 3277117) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813337) (lf 139652607492186) (lf 31339772813337) (lf 31339772813337)) (lf 8120901657) (lf 69826438324271)) (node (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 139103053766861) (lf 1859763))) (node (node (node (lf 253969) (lf 141304358887615) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 16644186232) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744825) (lf 125909316706469)) (node (node (lf 819742003734659206) (lf 3178761) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 13423296570) (lf 12282388643) (lf 12282388643)) (lf 16040714443) (lf 131407411962027)) (node (node (lf 4228112411) (lf 3408215) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023577) (lf 16644882552) (lf 66524816023577) (lf 66524816023577)) (lf 1008925627771322520) (lf 140203773452495)) (node (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 6510338139) (lf 17114783975))) (node (node (node (lf 401425) (lf 70927023808625) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 9445602263833815416992) (lf 1108016365787996386)) (node (node (lf 119307817394325) (lf 3375385) (lf 119307817394325) (lf 119307817394325)) (node (lf 103915996881045) (lf 15436611648) (lf 103915996881045) (lf 103915996881045)) (lf 8855378520966094717072) (lf 59930565189677)) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 138003542139035) (lf 111225898279994892218925104)) (node (node (lf 6715398561535624495238) (lf 1105937) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1564735) (lf 1008928926708908190) (lf 141303956054201)))) (node (node (node (node (lf 89070240841860) (lf 14020102025498287898684) (lf 89070240841860) (lf 89070240841860)) (node (lf 128105521160359) (lf 10201735192) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117039) (lf 123710025113761)) (node (node (lf 1243039680132513813) (lf 141304358969585) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (lf 1044953874766045320) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 3391797) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841255) (lf 128657088397396) (lf 105015642841255) (lf 105015642841255)) (lf 990910679573217428) (lf 139104127590605)) (node (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 68725987057749) (lf 8892402629997261095088))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 96716463925156082222497824) (lf 15369789603)) (node (node (lf 1237015) (lf 9482770506747171700960) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 13423263798) (lf 132504104607917) (lf 132504104607917)) (lf 15906480331) (lf 9150666052578913616040)) (node (node (lf 12684861595) (lf 3408193) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023607) (lf 131956428636256) (lf 66524816023607) (lf 66524816023607)) (lf 66526963769369) (lf 132507192090831)) (node (node (lf 99517145063587) (lf 3539325) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311931) (lf 123709890928797) (lf 991333))) (node (node (node (lf 1302673) (lf 140203773386943) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 17046839422) (lf 3288703013) (lf 3288703013)) (lf 106115557171377) (lf 130307497435301)) (node (node (lf 84626873552489231146975240) (lf 3195149) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 6863008549520194945170) (lf 125356808634426) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 62128917192781) (lf 9224444023324234498218)) (node (node (lf 10805829787) (lf 3359067) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 136355146301546) (lf 101717107974297) (lf 101717107974297)) (lf 190221820592219) (lf 8855513644349823500462)) (node (node (lf 161631296618535) (lf 12885991488) (lf 161631296618535) (lf 161631296618535)) (lf 106115557138605) (lf 8523604059) (lf 2039929))) (node (node (node (lf 1450129) (lf 70927023743041) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 1108016365787996326)) (node (node (lf 101715631349897) (lf 3195163) (lf 101715631349897) (lf 101715631349897)) (node (lf 846776247694688404) (lf 138551351017536) (lf 846776247694688404) (lf 846776247694688404)) (lf 14698586323) (lf 110016824868412175078228012)) (node (node (lf 53330676293661) (lf 3539301) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184537) (lf 138003676356763) (lf 132507192107185)) (node (node (lf 8486322024707295297670) (lf 12080701492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956091) (lf 1843297) (lf 1153058410315055288)))) (node (node (node (node (lf 1613957) (lf 139105067180253) (lf 1613957) (lf 1613957)) (node (lf 128104447385737) (lf 12080783412) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866551) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 141304358904001) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 116560312827956) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 3424567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651925158) (lf 139652204838996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376071191) (lf 8855504637150434525356)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 105181121517887267174711324) (lf 2056439))) (node (node (node (lf 1679505) (lf 14093889002892771967038) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 96718788228421268019740704) (lf 1053968771944571042)) (node (node (lf 1252030385236410391) (lf 9482761497348356702400) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8855301943827497320592) (lf 125356540198966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738501) (lf 199018987479082)) (node (node (lf 14832378013) (lf 3522881) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542185) (lf 15436906596) (lf 35737953542185) (lf 35737953542185)) (lf 136903762026697) (lf 132507192058031)) (node (node (lf 125906229436579) (lf 3441023) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311925) (lf 139103053717661) (lf 1024085))) (node (node (node (lf 1433735) (lf 9445881521099197104318) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 102264782405656) (lf 11879686315) (lf 11879686315)) (lf 141300197728417) (lf 1062975421309026468)) (node (node (lf 84628054252200188107194376) (lf 3326221) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101716973740197) (lf 136351925076026) (lf 101716973740197) (lf 101716973740197)) (lf 123709085573321) (lf 9224444022773874507946)) (node (node (lf 10671579287) (lf 3539291) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 138554572243056) (lf 136902151184567) (lf 136902151184567)) (lf 190221820583962) (lf 1974385)) (node (node (lf 127004935774371) (lf 15033475168) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472861) (lf 123710025195727) (lf 141303956300009))) (node (node (node (lf 12013707411) (lf 70926889590849) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 105564391079976) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839556) (lf 62129454227497)) (node (node (lf 7969822190145161576584) (lf 3178785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396149973103861782) (lf 15034024032) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1744981) (lf 132507057873101)) (node (node (lf 123705863954589) (lf 3457387) (lf 123705863954589) (lf 123705863954589)) (lf 9150418326558640242840) (lf 9224371956933029675162) (lf 141303419363537)) (node (node (lf 89462576903014139050622984) (lf 1638535) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956079) (lf 106390194929471084095537232) (lf 16980599019)))) (node (node (node (node (lf 145137145610249) (lf 141304224522429) (lf 145137145610249) (lf 145137145610249)) (node (lf 8560118009301034123428) (lf 12483436602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 9445746397716005191888)) (node (node (lf 117108525703317) (lf 141304224751809) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 15436513332) (lf 97318524526761) (lf 97318524526761)) (lf 128657491853515) (lf 136905372803241)) (node (node (lf 981886983952621714) (lf 3391803) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653868811560468630) (lf 128657491050586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901717) (lf 1957999)) (node (node (lf 15235113123) (lf 3187075) (lf 15235113123) (lf 15235113123)) (lf 9224227824150620029082) (lf 123709890977949) (lf 2056419))) (node (node (node (lf 1417373) (lf 141304358953199) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 15704662122) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421857) (lf 128108474425541)) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 136351656640566) (lf 12550840499) (lf 12550840499)) (lf 14027448523) (lf 130307900334283)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 138553766936676) (lf 66524279119913) (lf 66524279119913)) (lf 123709622395033) (lf 131407411994831)) (node (node (lf 125906229502117) (lf 1106053) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187757) (lf 9298167940976811278492) (lf 696373))) (node (node (node (lf 1695919) (lf 70927023841401) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 119856968712216) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595545776) (lf 135805726957799)) (node (node (lf 119307817394327) (lf 3326223) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (lf 132505178579145) (lf 62129722712141)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 139654889193596) (lf 106115288703145) (lf 106115288703145)) (lf 122610379350171) (lf 111225898279995991999184944)) (node (node (lf 100617059360931) (lf 16107217008) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 140202833862815) (lf 136905775456441))) (node (node (node (lf 14161207443) (lf 70926621089889) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 123156577386536) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 136904835916005)) (node (node (lf 50031738724379) (lf 3375401) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 16107765872) (lf 105015777091763) (lf 105015777091763)) (lf 121510330785989) (lf 130307900350637)) (node (node (lf 123705863938201) (lf 3342703) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399003) (lf 1810525) (lf 132507057856689)) (node (node (lf 89464347826477860678565896) (lf 15301927012) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705567) (lf 106390194929471083827036192) (lf 17114816731))))) (node (node (node (node (node (lf 1204359) (lf 9372081034554964132026) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 16912539772) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 123710025179345)) (node (node (lf 29139004497941) (lf 141304359002353) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 136350717116456) (lf 16040452263) (lf 16040452263)) (lf 972891882211803272) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3391789) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (lf 121510330671253) (lf 132507057823917)) (node (node (lf 8265006124671624773776) (lf 3482023) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105016045559979) (lf 68725718605909) (lf 132506789224625))) (node (node (node (lf 7379454313395251101828) (lf 1139548160517701820) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 14227767313) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 9445746396616225063072)) (node (node (lf 7822230218758660702340) (lf 141303956250817) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (lf 14027432139) (lf 8855486620552901755048)) (node (node (lf 4093911069) (lf 3309885) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136309) (lf 125359358771296) (lf 66524279136309) (lf 66524279136309)) (lf 66526963769429) (lf 1648386740300103726)) (node (node (lf 55528894308389) (lf 3441021) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 139103053766813) (lf 1728691))) (node (node (node (lf 385041) (lf 141304358756543) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 16912449553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691323553) (lf 130307766132933)) (node (node (lf 1253401) (lf 3211529) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (lf 16040845519) (lf 131407411765419)) (node (node (lf 4228112407) (lf 3424599) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 16913318012) (lf 66524279021593) (lf 66524279021593)) (lf 1117015867454554264) (lf 140203773452463)) (node (node (lf 8412526040113757855876) (lf 12080685108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 69825498701915) (lf 17114783927))) (node (node (node (lf 663569) (lf 70927023808609) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 117111747322053) (lf 9076870068535266394278)) (node (node (lf 101715094446217) (lf 3424537) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571364) (lf 128655746220096) (lf 846777897163571364) (lf 846777897163571364)) (lf 8855446076609906966672) (lf 68727060930661)) (node (node (lf 53330676293663) (lf 3539297) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280857) (lf 122610245066955) (lf 132507192107241)) (node (node (lf 8486285992611741450374) (lf 1187975) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244535) (lf 1144037465621479582) (lf 136904835801273)))) (node (node (node (node (lf 1122437) (lf 141304224768237) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 11274616849) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117023) (lf 141302345490593)) (node (node (lf 86321931657363) (lf 141304358969569) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 102266661453876) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443753096) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 3424565) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (lf 972894631594852500) (lf 139104127590573)) (node (node (lf 11476967587) (lf 3375481) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 53332555767837) (lf 9445818464107209818288))) (node (node (node (lf 1207006484530167824) (lf 1720445434923434078) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 129204361732267) (lf 15033171985) (lf 129204361732267) (lf 129204361732267)) (lf 96718788228421268288241712) (lf 15772475619)) (node (node (lf 2080579607) (lf 9482770506747171700928) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 116560447045686) (lf 132504104607913) (lf 132504104607913)) (lf 14027432133) (lf 1925227)) (node (node (lf 14832345243) (lf 3440961) (lf 14832345243) (lf 14832345243)) (node (lf 31339772715033) (lf 136354475212896) (lf 31339772715033) (lf 31339772715033)) (lf 123709622493385) (lf 132507192090799)) (node (node (lf 125905424130211) (lf 3359103) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 139103322218701) (lf 991317))) (node (node (node (lf 1433745) (lf 9445881521099734106334) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 106115557171361) (lf 1062977070778040516)) (node (node (lf 84628054144109948558278664) (lf 3244301) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1482805) (lf 15436562490) (lf 1482805) (lf 1482805)) (lf 1513271052884082704) (lf 8781713157805590528170)) (node (node (lf 10805829783) (lf 3391835) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 138554169589866) (lf 136901614297269) (lf 136901614297269)) (lf 1558297154291458074) (lf 9372026984762365821102)) (node (node (lf 161631833538599) (lf 1638533) (lf 161631833538599) (lf 161631833538599)) (lf 106115557138589) (lf 6376087583) (lf 8658034777))) (node (node (node (lf 1712273) (lf 70927023611969) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 954875284611965060) (lf 1108016365720846502)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 139650862661696) (lf 846777897163456660) (lf 846777897163456660)) (lf 14295916691) (lf 110016824881924623227781164)) (node (node (lf 53330676293657) (lf 3359083) (lf 53330676293657) (lf 53330676293657)) (lf 136901614182553) (lf 120410684874907) (lf 141303419363561)) (node (node (lf 1384489) (lf 12214919222) (lf 1384489) (lf 1384489)) (lf 35738356211759) (lf 53332690051105) (lf 1121531562716496056)))) (node (node (node (node (lf 1122439) (lf 139105067180221) (lf 1122439) (lf 1122439)) (node (lf 101716705222793) (lf 12214255633) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866543) (lf 141302345441489)) (node (node (lf 117108525670547) (lf 141304358772929) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 129207314800843) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 3473719) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361651925142) (lf 123159932829786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 188022797303830) (lf 9298240007368015970476)) (node (node (lf 12013854883) (lf 3473785) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 123709890978005) (lf 2023651))) (node (node (node (lf 1286277) (lf 14093889002892771967038) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 1884177) (lf 102816082649251) (lf 102816082649251)) (lf 96718788228420168508112928) (lf 1876069)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497287824) (lf 15436529718) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906480325) (lf 138004750246123)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542169) (lf 128658162139236) (lf 35737953542169) (lf 35737953542169)) (lf 119311307448473) (lf 140203907735759)) (node (node (lf 99517413531813) (lf 3473791) (lf 99517413531813) (lf 99517413531813)) (lf 95509714816837451367415836) (lf 9298167940976811344076) (lf 1024053))) (node (node (node (lf 1695879) (lf 9445881518900173848766) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 105563317338136) (lf 11611234469) (lf 11611234469)) (lf 106115288670369) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 3162383) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973740181) (lf 138550948364346) (lf 101716973740181) (lf 101716973740181)) (lf 132505178595529) (lf 1941613)) (node (node (lf 12819095707) (lf 3178845) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 139654083887216) (lf 101717107875993) (lf 101717107875993)) (lf 122610379350227) (lf 62129856913489)) (node (node (lf 100617059377319) (lf 15301910628) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 140202833862875) (lf 141303956299993))) (node (node (node (lf 14161191059) (lf 70926889525345) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 13423149096) (lf 11879702699) (lf 11879702699)) (lf 8412670172896167501956) (lf 66527500738601)) (node (node (lf 7969822190145161560200) (lf 3211553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396146674501730326) (lf 15302459492) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1531274456747122708) (lf 132507057873069)) (node (node (lf 106113677910169) (lf 3309933) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433495704) (lf 9224371956933029609626) (lf 141303419363505)) (node (node (lf 89464347826477860678582308) (lf 14228185172) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956063) (lf 106389051217826615441096736) (lf 16980599003)))) (node (node (node (node (lf 145138219352073) (lf 139104127525053) (lf 145138219352073) (lf 145138219352073)) (node (lf 8560081976655523119240) (lf 12885426193) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 8302034753247350751392)) (node (node (lf 117110136316053) (lf 141304224686305) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 128654940913716) (lf 106114751783085) (lf 106114751783085)) (lf 128657491869899) (lf 132506789159081)) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (lf 5973385241) (lf 69826572574827)) (node (node (lf 8338730055520019054755) (lf 3219847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224227824150619963546) (lf 121510733455565) (lf 2056403))) (node (node (node (lf 1679517) (lf 141304358953183) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 16107044881) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 128108474425509)) (node (node (lf 711652314142883974) (lf 3482023) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 138550679928886) (lf 12148170915) (lf 12148170915)) (lf 14966989007) (lf 130307900334251)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 139653278580836) (lf 66524279119897) (lf 66524279119897)) (lf 136904298930329) (lf 131407411994799)) (node (node (lf 6641602578041397330052) (lf 1089553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187741) (lf 9298154428528259072156) (lf 17114800375))) (node (node (node (lf 927837191354318982) (lf 70927023841393) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 123155503644696) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595545760) (lf 131407277777063)) (node (node (lf 119309428007063) (lf 3195157) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447589) (lf 119859653066816) (lf 103916265447589) (lf 103916265447589)) (lf 132506252353741) (lf 62129722712109)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 121510733439179) (lf 111225344864161882050265136)) (node (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 140202699612367) (lf 136905775325369))) (node (node (node (lf 12013756563) (lf 70926621089857) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 125355600674856) (lf 11745452199) (lf 11745452199)) (lf 119310502109321) (lf 128108608659657)) (node (node (lf 50031738740763) (lf 3424553) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 16644636792) (lf 101717107957927) (lf 101717107957927)) (lf 121510330785941) (lf 139104127639757)) (node (node (lf 123708011454621) (lf 3375473) (lf 123708011454621) (lf 123708011454621)) (lf 1414164371881812010) (lf 53332555817045) (lf 141303419347153)) (node (node (lf 97318121824421) (lf 1884295) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405495) (lf 106390194929469984315408416) (lf 17114816699))))) (node (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 17046757502) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372703) (lf 141302345490649)) (node (node (lf 46732801155093) (lf 141304359002337) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 138549740404776) (lf 16040583343) (lf 16040583343)) (lf 1044949476249731208) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 3457325) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669479) (lf 125358553464916) (lf 135802102669479) (lf 135802102669479)) (lf 990910679573217476) (lf 139104396091597)) (node (node (lf 8265006124671624741008) (lf 3506545) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105016045559963) (lf 51133398294557) (lf 9445818464107210014928))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 14228267092) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 15504023779)) (node (node (lf 7822230220957683957892) (lf 141303956119745) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 102266795671606) (lf 106114751766697) (lf 106114751766697)) (lf 13758980293) (lf 9150634525732254580904)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558569) (lf 15436873824) (lf 35737953558569) (lf 35737953558569)) (lf 53332287332377) (lf 132507192090855)) (node (node (lf 1315106070263595045) (lf 3473789) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 35738222026797) (lf 123709890928845) (lf 1126035161941164210))) (node (node (node (lf 385055) (lf 140204310388927) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 141300197744817) (lf 130307766132901)) (node (node (lf 18143619768341) (lf 3227913) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (lf 1071978771065200842) (lf 129207851638955)) (node (node (lf 6375858207) (lf 3490135) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719541) (lf 17047535742) (lf 106115288719541) (lf 106115288719541)) (lf 1117015867454455960) (lf 9372026984762366017742)) (node (node (lf 1368103) (lf 12214902838) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 8523620447) (lf 16577781943))) (node (node (node (lf 1187977) (lf 70927023808577) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840344261) (lf 1071984270166999206)) (node (node (lf 119307280490633) (lf 3490073) (lf 119307280490633) (lf 119307280490633)) (node (lf 846777897163571348) (lf 131954281152576) (lf 846777897163571348) (lf 846777897163571348)) (lf 8855446076609906933904) (lf 62129722662989)) (node (node (lf 35736342732825) (lf 3391845) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 122610245066907) (lf 141303419363565)) (node (node (lf 8486322021408760414342) (lf 10201653272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356244527) (lf 1144037465621381278) (lf 1153058410315186392)))) (node (node (node (node (lf 1220741) (lf 141304224768221) (lf 1220741) (lf 1220741)) (node (lf 97318121808009) (lf 11275477032) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309487) (lf 123709890961617)) (node (node (lf 99516071190675) (lf 141304358969537) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (lf 120410416455883) (lf 132506789388489)) (node (node (lf 120409073901723) (lf 3359031) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (lf 990909030104334484) (lf 9298240007368016167116)) (node (node (lf 12013838499) (lf 3408249) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 68725987057741) (lf 9445818464106941382832))) (node (node (node (lf 1286289) (lf 1720445434923434046) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 96718788228421268288241696) (lf 15504007331)) (node (node (lf 3691192343) (lf 9482770506746634698944) (lf 3691192343) (lf 3691192343)) (node (lf 7084346957107568115856) (lf 119858981978166) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832771277) (lf 199018987487339)) (node (node (lf 10805813397) (lf 3473729) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136297) (lf 138553498501216) (lf 66524279136297) (lf 66524279136297)) (lf 136904298930389) (lf 140203907735783)) (node (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977645) (lf 139103322218653) (lf 991285))) (node (node (node (lf 1695889) (lf 9445881521099734106302) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 98966247473176) (lf 4094009381) (lf 4094009381)) (lf 141300197728441) (lf 1062977070778040484)) (node (node (lf 84628054252200188107210772) (lf 3260685) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363464596172608667668) (lf 128655343566906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912858317001) (lf 9224444023324234301610)) (node (node (lf 12819112095) (lf 3440987) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 139653681234026) (lf 106115288719529) (lf 106115288719529)) (lf 1558297154291458074) (lf 9372026984762097385646)) (node (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472885) (lf 69825364451359) (lf 8121032793))) (node (node (node (lf 10134659219) (lf 70926889590897) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 100066832859176) (lf 4228243495) (lf 4228243495)) (lf 1026932878649892996) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 3359007) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 14228717652) (lf 1499191) (lf 1499191)) (lf 14698569875) (lf 132507057873125)) (node (node (lf 87046200935750735069642768) (lf 3391851) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7084382990303170461848) (lf 9224371956933029675210) (lf 132507192074449)) (node (node (lf 26940786663433) (lf 12483354682) (lf 26940786663433) (lf 26940786663433)) (lf 35738356211743) (lf 53332555735073) (lf 1153058409375531192)))) (node (node (node (node (lf 1237127) (lf 141304224653533) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 12215001142) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866527) (lf 123709622460577)) (node (node (lf 117110136283283) (lf 141304224751857) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 123157382692916) (lf 62126769446953) (lf 62126769446953)) (lf 119860593524939) (lf 128108474212521)) (node (node (lf 981886983952629915) (lf 3506487) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076626847213796245654) (lf 125358956118106) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1777753) (lf 9298226494919463764140)) (node (node (lf 15235080355) (lf 3506553) (lf 15235080355) (lf 15235080355)) (lf 7010609527555859234970) (lf 123709890977997) (lf 2023635))) (node (node (node (lf 1417349) (lf 1720444884026638398) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 1884305) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421881) (lf 1603340847951945764)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827363070096) (lf 128655075131446) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906611405) (lf 131407546245323)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023605) (lf 131956697071716) (lf 66524816023605) (lf 66524816023605)) (lf 136903762026649) (lf 140203907735727)) (node (node (lf 125905692598437) (lf 3506559) (lf 125905692598437) (lf 125905692598437)) (lf 95509714830349899516968988) (lf 8265136760400524181660) (lf 827477))) (node (node (node (lf 1433759) (lf 9408965512754617893054) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 13423018008) (lf 12684992683) (lf 12684992683)) (lf 141300197630113) (lf 131407277777123)) (node (node (lf 101715094462613) (lf 3211535) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996995749) (lf 139650460008506) (lf 103915996995749) (lf 103915996995749)) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 138555109113976) (lf 136901614297257) (lf 136901614297257)) (lf 122610379350219) (lf 62129856716849)) (node (node (lf 127005338443943) (lf 1884293) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 123710025195679) (lf 141303956299961))) (node (node (node (lf 10403111059) (lf 70926889525313) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 116559507521576) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 66528037642281)) (node (node (lf 1269787) (lf 3227941) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835849238) (lf 1884360) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 119311307530437) (lf 139104127639781)) (node (node (lf 123708011454623) (lf 3342701) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405299277976) (lf 9224362949183415074970) (lf 132507191877809)) (node (node (lf 89464347790445215167578120) (lf 14630838362) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216705591) (lf 106390194929471084095537184) (lf 16980598971)))) (node (node (node (node (lf 110512261243017) (lf 1153060609606910172) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 12886089792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 9445746397716005191840)) (node (node (lf 117110136348821) (lf 141304224686273) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 136904835670185)) (node (node (lf 2214830107) (lf 3506491) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558581) (lf 136354072559706) (lf 35737953558581) (lf 35737953558581)) (lf 8120967257) (lf 62129856929839)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (lf 9224218816401005428890) (lf 139103053766869) (lf 2056371))) (node (node (node (lf 1679533) (lf 141304358953151) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 16107315312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389105) (lf 130307497681093)) (node (node (lf 819738705199775878) (lf 3547567) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (lf 16040730831) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 35737953443865) (lf 15705358442) (lf 35737953443865) (lf 35737953443865)) (lf 136903761928345) (lf 140203773485263)) (node (node (lf 8412490009117514285188) (lf 1187973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472891) (lf 9298167940976408625308) (lf 16712130791))) (node (node (node (lf 139273) (lf 70927023841377) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595480224) (lf 135805324288167)) (node (node (lf 88520954912905) (lf 3227925) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 123158187999296) (lf 103916265447573) (lf 103916265447573)) (lf 132506252353737) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 3473761) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184565) (lf 121510733439131) (lf 111225898279995991998988336)) (node (node (lf 127005875298467) (lf 16912523388) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401632412) (lf 140202699612319) (lf 141303956185305))) (node (node (node (lf 14161240211) (lf 70926620958785) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 15436415016) (lf 12819226795) (lf 12819226795)) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 1270046982769180699) (lf 3457321) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 105015777091751) (lf 16913072252) (lf 105015777091751) (lf 105015777091751)) (lf 121510599237829) (lf 139104127639725)) (node (node (lf 123708011454617) (lf 3408241) (lf 123708011454617) (lf 123708011454617)) (lf 1414164371881811994) (lf 53332555817037) (lf 132507057660081)) (node (node (lf 101716168335525) (lf 15704580202) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 123710025212121) (lf 16846250203))))))
set_option maxRecDepth 524288 in
private def p2479013 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x290a6aec02f137e01d40534d578f5a290c6ab87bb1425356e004855509e135662ab84969aaf1fac21b804d00960f1462e841c9aab0a5c3ad4d5386ae337a6a8c71d1059353e27781129a9b21b464c4d4b8b3e15ba6a4c357062d351e3db8a269a8b0e8c4124d4386c61fa26a0c7c3146d34fe6808a429a7b1e6c3c98d3b83be19b269cc1df0cd134de3fa8599104534d62e5854a9a6721644164d319182252c2a54d2f8e262092696c4990af1306e1f58c1a9a571fc444288209a531fc4442881e9a4f1fc440f4d258c661e9a499c9b9085e22fe45f89329a4714fc5114d218ffa213a68fc71d19e534763438a229a370d3415c82e49a33288c3438a369a2f0d143e84d039a0634563d58a429a2715ec2874d118e5e28da687c5351445343615c8a171a1702bc684c3e505e5341e32e831a97272e4c1794b7d857a2df2682c681112e1fa2487c90f135e238a681c7b7144e34062998a2299ff220c40f4cfd8fee0e62042c167010a033a46bc8d70091092e127824b086933ee05782f499f305941f7843299ef0d8c1114cf5874a10ba679c5c710592326464802c99e3339c5214cef944e33b62968a2299d7285c204846099d316fc673c5391445339643583eb10650f76253847287b70f7401d83da99c713ac2b94c27913e33846088707184d338641188210b6631c2639c4dd18e5337e0ec822098230f4c6084cdd896212b43264cdb83ba19a266cc73303ba199266accd519af16b4385881e99ab30c440f88210b5e3042669cbb9092d1c5e25b80410b5e1c5a668c4b308d9333e2598472999b2bec53a867315e9332e399878e998732fc385870d198533264eb89d5198f189c3284cc5997e1c243838cc3972e0104660c3d3104532fe40f882107a22e5a65ec7f10fea2d642e28b1e997705340ac845e972f16945cb4cb988121fc44284cb786ce05fc0794cb5879e0b9a659c7a10a1932c6397866298b304cc25b8c58995f184c2884cad838e19b2655c5c30bed32a60e382f0994f0fdc6354ca584c20102651c3650fd532861b287e8993f18b43314c9d8e522f0264dc6d50ebd32662e38c9787e220c264ac9931289324e4d78940992309841744c8f8f2a32360dc86910c9d134626884b89917025c0888080991314141754c1786b6305a46dc2bb07720b9245bc049116e236a3abc83508661d5c2fd4c87875a0dfa642c5c30a99320e3d186ca990304442bc4c6198c213d263fc34d0fd931f608883a098f71c0c0204c79879e208a481c8bf120523f64c988fc98ef11a43264c758e0e1e42639c7030f2131c63838c5898df1f142048c18987b0ff461e4c6d83b21992623c2c10826311a635c5c7106131a63a1884c98cf20b4632cc0512b1318e141805c98c324fc2fe88bb9176257262fc6810fcd31761a687ea98b70d7c3f5490b9346242a4b3c9a312cd3166384804091cf258c4734c578d321f9a62ac5a718a711942834c51921e313e4d78928989b22ec4c84c4b9322264c4964c498d3e302a623c7fd073523ae4ce88ea988b301c4184c43879e0d1c22e4c41855a118261fc3c5073530f61608314987711ac2878c3985c6194a61bc5070f3a207a61ac46b008123fe3e082b9069a0c5245ec8bd11fd30ce24a857898631c340204c2f8d1230b61b487e89857063411f4c298e5e213a613c5b1103d26864d189a0984b229c3f34c2386be1fa2610c7fd08062e2a60fc7f50ae530764328c1b8b8a20c260cc2b9068e0c5260bc2ad08c5305638d8664982713ac2ca857298230f440204c0f85720d2418b4c0d91361faa49ec9a31279302e1b187ec98131fc44104c07931a30164d789ac98071e8c1724c01932a1f425ffc049039a23645fec98b11f12fee44d8bf986a61fa25fbc347062d2fd6444881e97e711a42464bf18cf61f9a5f7c6f70fe620825f6c5330fcd2fae41b8be9928a264c4d94be786be22943f44be58c4e2f8e33e866897c30f3c2314bdf85721f041a6831697bb1fc45edc889079e20825ecc4b300812f5e09c85bb095212dc3684bd58f7a223429e87ea97a70f2c0204bb989522ee25e8c6510c9e12d43828040979f194432784b508d92f3611d86d297971b5c3584bc983a61a243344bc78f7e1e9a5e2c85b105d2f0e36f86ae92db26bc4b64bc18f7a222c4264bbf895609640204bbd846a0e825ddc4ab0aed2ee6255881e976f1e941c58572976b08ac1ce4bb38c561e9a5d8c735110a21325d7c13907352eb61cd815d0ae52eae0888572975310041cd4ba7815e0bca5d2c687164d2e8e410883b0f4d2e8635c884110412e7e3e18b9d8c5a1e9a5cdc7950d912e66277800a972f168c0204b9587922e3a47ac6cb0da609942558040919700b40b788cb133a23d246bc8d7116b00b445a88ca972726345c8c9af121d2e3e37f86fd00812e3624a85dd0add2e2e15d83b907352e263d1879917012e1e1fb882e970b235c0244b8383a619a25c0c1d90cd12dfe32988170a1d2df615f800a96f706ac1744b79813a14325b1cae316c60cac55a4b638fa219bc5b187ad0c9a2c242348af696ef06e43284b75866e2aa25b9caa916e30d045374b6f8a2e2d7c283846916db147c5794b6b863a0b945b4cb6715520cdc5454b67864a0cac5474b6596862d8e599867116812d8628f8b2496bf2d7c28d851f16092d7e587851916592d763d587ad160d) (ReplayFast.packedGroup 6 0x14cc5f94ce99a3a01b40338a230a72122a49fc993127d326639c884c85a7347464c875505a6189c5198ce90b3e351a169c2d319d300bc0198d0119d1348e236864c92d3264c4b442d38eaa167c51382d31b4a348a169c7550b3e289c6e787bf009a013c16988830e9a198a169c7550b3e289c6e787f50f7e00bc4df89e50fd21edc51987bb14260d94169864f103a2df43d284ef01460baa169c2d303662e643d34dcf8cf6348a472c99311c9373644787ea9b9722945ce4dc9832218ca6e3c09705cd246649a89189b8b1b1c1d04dad837208626c2c04b005e35f603e81129ae3189c6b4c2b90f4d2df64df89e516fa1e9a3aacdad1466351c6d68a330eaa34526b1c8850e5e1f0c6d84c9980da358a62fc3c5083926b66d7892e8eab26b43aa8d70973b1efc62f49ad9b8e37142d48a2f1456220c52585c51136287c44b8a3f101e206c42c87550af62e744d889ad134626bc4a689290a9a03dc6be8a2310b201b40348067090a122c282869f141e0a5c21987e101ea36125ceca2b0b8a31ac64c83eb1afa285c50d8d690f820b045ce4dc79b8a226c50f875514460c74036806900ce121424585050d3e03d4507833f1415358e0338d629b8b291c6d68da29b87368c5234dc1989a1f426dfc6291b7b20043d34dbb8cf619925f9c69317e536e63e386629b6f22e44d84db58c7a1e9a6bec3e307e20fac6be4db38cfa28da5f9c06d00ce2fca6d5cdab146d36c63f8884c9b5f26144c14dad8eaa01b40338a371ac636ae33e8a229b53125c3684da58e0201b403588970d1a1e42687c627037219fc3284cf187d620ba3aac7551a1e33c26bdc0af065235941f88d7f05e52f86035806906be2f8269fc00909e1343e687875491b319fc326485591b20122429c8530f262152688c6790c99343e3d487ad148e16a45134755945600bc01985b70b76343c3aa8d3e93231f942304755945e1d54525899110fe21ec50f8a3f0f5e1eac5098a33079e33ae3808d2a93231d545258a0b09fe28bc28b85ff00d601a42bd8d11147e264451185c31b521ebc4c98a1312ba17dc0b68a1f111233ac1e787d108c619dc1ad8a0e9323145c4c84d118eaa292c5058a2f0a2e17fc2bd8d11132326344d789411322264c4ae85c31aca17dc50b816d0f8a3692688ca0b0a2e34446bd475589fe15ec3aa4d7b9af619bc3e887ab068a28cc3488a0e8eab28bc43287cb1416145c2a38da9132625744d987549b5301b40338991090e19bc3e887ab068a28cc34b8a0e8eab17143aa88b9131d1d5643285f702da287c2f98c6b07c620b403580690f5e36a45098a17079e0cc422f87d1113e1d5451f4da980d601a44328c6b0bee1ebc1f1816d1426287c1e7834708b1369e63285f6917705b443f85f711761f426d2ca1f1973222465c496192c625826cfcd9f146d368e3d88a329b4304446964d9f8c4e28ca6c9c0af019d17fe2ff8d931486346603680671a32288c299848a9b3705b46b28d990bed364e6c98d9a9b3b17046b24d9b8f52291a6cccc9312b1365e28f8a2e9b2b1ea4521499f9a62267a6c9c5ff009e012c2cf85a90bc536464d689af12f9363e3a786c89b1b0aec1cd4d8b813a03d25cecd51147628dc4008b9c9b13025c1754d8786e202741ba4d8582da282a6c1c8c10f4d360636183a09afb286c50b82c1073535ee036806b0f1e205c3c54d798a4e35de0b685f69aeb21ac1f88c9705e2355e4d989139326244a686c62d0d9117fe513804f009635dc019802f0bfe16fc2ea85bc8bff35042ff8a271af217046ab8d0d1abd356e6af8a269a1b289c68688830fd235d4691c7b714653436691831d144e28bc28c8a0b0f76284c15c82bb06be285c50d8a1f1aca35fc6864d578096013c2ff85e30ab6289c51785191af235ec6ab85c113ca26fc3d387ad0f761edc5218a131466220c315800b1afa0c741af8365069a287c5058a17015e35946ad8d7f928e258c48b4d7d8fd21a4c31e8543011e0ba2460c0090c6517fe51385ff118135ee027804b006600bc2ac85bd0fe217a2675c06b00d20c741988cea9af3289c460c8c11abd22ee45d89909183013c0258033005e230430085e7110616fa460ca2711821fac027804b0f7a35de2f385e90b3235be3d98a46918323043008d6f00da019c01989bf1aea11cc2428a229aeb1a4c5114d73834a0b3a6b8cd191adf1f9c6b0c7bf146d230651385c10af6013c0258033005e28bc2f385bf0a321ef444187e71ad6284c62e836506be285c5058a1f015e05b428a8941118225646b04d6b8f76289a6b0c5f71446220434c8a3e9ab7013401882f307c60fc41f28a371496286c3df87fd1a420e8439c823e98bb1f0462e4d57809e012c019802f0aaa16f42f485b7110e17fc6ab8d5a9abb1454649898c9ab71e7441087a50f2e289c01789bf0f5a1eec3db8a43142628cc3f38ca30c8e0bac03a80a29aaf1554019802f0b6e17fc2de804b009e17a44438d5b14561e943ce8797144e17042bd8d571aba282c6b08d6b0fd6357a6b5cd6b1adb250c45cc8b9129a152a6b5c51d109e01b4033804d13ca1eec5098515015e285c18d834903ca19746b14d69809600bc6b3c07f0229359605785149ac7122c5114d618096279403d80bc9abb289c034806713ca26fc6b08d5d01de01ec0054d618f2e328c6af4d578f2e355c5134d5f8f5a)) (q (ReplayFast.packedGroup 6 0x2a4a6c9ef0015252e4fb800a928f2794005492793c6002a029c05300150146028800a803300640054015802a002a02ac0550015005e00b800a805b249c01648cf92f2233a47bc98b11ed237e4c588de918f262c46348dd933a2372477c9a311dd24d64d1894c9237268c48d4149935e0522490c9af1295241e49a892091d324d4474490592c62542478c963128d09464c2890704a123be4828250829323bc0a448d391e20522016c8d300592336466802c919f233c0164ec1896e01025e6c63110022f32751c7f71d45390e42f8e429c2f200470b4ba18fe62e825d1c7f1174531660348c589b0701f46c14da189de3682662c89f19892dbe3e58b6e990720046414e6b8c5239aa042c33501093afe3fb88229caf0db472b4e878f863a1a616c695185938261618e089c7f0db471f4eb18f8e3ac2709c7c71c2530fe15d8c3e9ae31f1c6b84cd98c5e336266dc62f19b50a66031829882df01840b74bb18fe22ec25c6c7ff17192f263178bc8899b01942664bb78f3e2eda5cfc7f9173d393e12a8e4e9cb3226c72c4ebd86be236a759c06b1d6538761ad8e1c97c3226c5f04deb80da37aa64ec7f9193933460098cd099731f1465c4ccf8026333a273c06d09cd11c60098470804b005401244e980da13a2270c06d09c1139603684e489c701b427140a1801e0282052c00f0149028e00780a2814f003c05342b180d60ac2157c06b055d0ad603582b4856f01ac15b418180d206020c3c069030d008600a8020831301a40c44023802a008a0c1c069030502f600b80bc8183005c06040bf802e02fa0f4c01903d1078e00c81e28187005c061446d802611b2054c00f01510ace03582b2838b00440e2418580d206120f3c01903cd07ae00c81ea83cb00640f24473802611ca237c01308dd11d60098474838700440e141bf802206fa0e0c011038106f600881bc9c5301a47144df1894e12626f7cdf11bdd0f7600983dc9d771a543f64eb985ee071c3354eb7835606d411f4eb58a463592759c25305653ac61608e129d5f05b419a842e9d5b04e42df8eab807e0f82754c01f01e53a9e24a856e9d4b12543684ea3877e31642314ea1936620ba74fc5cb10613a766c8882e9d371bc44104e99892a1b2274bc17908c53a5626284bd0f1d3a4e3c484bf0f2139663fb8e589d230bc4747cd57105d3a3624a862d0e761b22745c495098d3a2629c8aee9d0f1cbc6904e8598ca17ea4b9c98512e53a0e0fe86689d03007c07a4e7f838e19a273ec793185930be3df8c2e9cf726346028d5093271afc2bb490d9326243273cc5cb160539de0db864e92df268c4b74e75824e1172739c7c31a4139c63de8d209cdf1ea45884e6d88ce1952735c6f90d92129c3264e698f7e198a733c6270cc539960ab839a91f323e45774e6389ba188262cc82118b2208a730c6f30dea010272fc2330731255e12c823e84e709cc13882f091a300b44ab88d09cbb160458146178c2e1e4272dc78909621e3a4c1c983130a257a718c15108c123e647c836906b62c3c3d78a929907320c1cc4e1f84da09ac17848f99c62387a0e5c98b11f2072a718ce491c6139661df88209caf1a7c72ac53f0fdd38c670f8e311ca71a7c3f449459326251428a4e518dae2c2a4cdcdd5152523564798049933623540244e4f831a070a726c01f01d939263df8b089c6338c45838e491c3d392e0ca81930731392644d8b111c3a1ed45494e478e36198a722c62d0cd1390e6798e419b221d6a71fc01f0a7e03ca71ec57b0bed38ee0578a589c731cec3314e3797d2359271ac53f0fd938ce12a83989c631eac3d88b0f11362c4270fce1f161d38be33481c705e938b626c861c9c5708ec1cc4e298296049c0c14e2789921212712c6950fd1388e45484df0f1d38862e385149c3f1eac3d78b07152638760dc88da9c3726844bf4e1988ce193270bc3a1073204ac47a4c7b8dee1b2a388c70518f51c3e387803f0e21360e03f8d829c2b1ffc3654e1383b20c4a708c6731aa9383e1fb837e9c1b2e1c4178e0b87d62aa2704c1df0635381e01e803b0e25313e275859f1046338c4a0c56f04ca04ac5dc80408843189c334441f8842015c20f4319865205b46b2842f189e2502188c3190f320c42636c7c718d938162e888309c0718bc3e38d389c03033c0b68af29acf0b043d38399073e10446b34dff850208fa6fec5b30b6201026fdc5ad0b5e01026fcc03d007e0f626fbc15d084537d63de888b0fcd37ce17482e5026a028a6f8c7fb10062b5a6f7cb230ffa2b1a5e7cbcf1bdb004c3284deb8962138262fc3cf18bd37a61f282f09bcf1a6c6a14de5835a193a631c01918c5378e39b8de1882a213a6efc2a30e6e1e3a6eec00f002614326edc68d0ca9376620d88509baf09741ec4dd58f761ee45834dd3940601726e8c4990ae9373e58f853315e1370e007813518e1351e00780130a1d348e42b884d080622ca68eca431a031eac5194ce988260c6a5ccc8830f7a36c25bec2970ec50b4e1708650805f28dc3aa82d30b3e00bc68e89bf006611cc511806d00ce121a169cdc3005f33a468e82d30c5a1d543ff87bf005e00cc5cc8d01148e16fc3da84eb16fa284a680c62d0eaa26fc019859f0dee348a5cccce91a3a0b4c31687550ffe1efc01789bf13ca00cc5f98a270b7e1eec37b8a130c9e06cc5cc8b7c97e7) (q (ReplayFast.packedGroup 6 0x189c63b501988d2331a80bc13301e940562e2854aa027051c5c25011800e2542807c00713a1403648d837ea01726a4804c9610bed401e29b853314ad3dce1a98f72a00b124c27050038f461992800c4690ca93ffe2348afc87f70fe41fd8b849ffb11a45104ffb8d1e2bf27fcc4690a0d3fde34c8af29f771fd42cf881f104613ac7dd89409feb1efc3364ff3953a1c7454f4ff18fea208c410870d172d3fbe313864e9ea71f047a94fed96561c745944feb95fe1a1c5a24fe98c52193a7f3c19304793f963df8b449fc73f4c5c78cbe9fab14fc7ea4fe195da0f9455f4fdf80be018c0fd4cbf8fea32fa7eec53f13993f6e4e58c71171e3f5a7eccb370e3a2cd27ebcae50e3a2b9a7eac6930fcd3f4e3fa85a519813f4629f82509f9f18c41188e149f9b02c41794fcb874a05942174fc982a2117a7e3c00500313efe31386ef1f7d3f1631486fb0ca53f0e2348afe9f83189c7dfc6790c9d3eee1e98c11177212d42bb8fbb0a1d25063fa8823103e25042b94fb9971e2082627c7f50b3e208c40f826509d6351c6278fb90dee1c2c020812b026a15dc2878fbd898237c27dcc7f50b3e208c40f826509d6351c6278fb9026a01045dc85771f7701c47824fb989d6167c285850f0a663ede25a846e9f6b1c9c3314fb38e3a2e1a483c90713713ec66038f009f5f28d446b4fad8ca2193413181bc9f5733742704fa9852e10b27d3c29713f93e963f986f71f4a37f440f4fa58e1a18a43f9882104ae1b2c36884c319a53e8e4b085f29f431c7457c4f9f8c521fcc37b881f104219342598f9d827216da7cdc1e31f33062c5e74f9795e614645774f9597d220b27c9cc6b1d5e3e4645f89b89f1f14cc5804f8d8f7e2a6a7c5c67b15353e26346864e9ec33d843f34f87852e0ccc2164f858f7e29827c1c67b1f031a4c57b4f7f86d61fba5fcc7c117f13df61fb82f29ef726c44164f799aca2ae27bbc6270cf639a27bac6270c993dce3e087ea9ee30fec1fc88d69ed31e8c18a4f658d021fa2148c7c11ed109463df8f648347068c1d38291044e09427b7c57b0a953db63df8b469ed71f0429b8f6986b21faa7b3c9050a953d5629b8f549ecb1a1c3f34f6380ca01842fd4f618a662bca7afc7f31ea216cc2d88b8f1ebb30444104f5b8a7e1faa7accb250b862c5a515ca2b000a001c4a54f57926a3d227aac36b0fd523ae47580fe84a31b8c1284f5386b21fa27a8c7f3103e208c1e98b8e9e9f253c2a54f4d8b862a527a5cb050b862c0a475c8eb17093d262be854a9e8f3d1c1a0833714d93d1e539833b151d3d167a2832f06762a2a7a2ca6d064a29ba7a1cf430b8e172c58a4f439662170c5914cbd997a2cb2781ce0b1e053d0611686ce9e7f2cb42c08b1e9e7b12f42454f3b87ca3ce61d5842c9e6f08ec70b4f358996235a799c47708f61e2a798c7a913a13cbe04f83cd05cd3cb67968a6f068a2942796c331065e2932795cab70dbe2aca794c15702293c9e0a881829e4b1c440208f2388d6194a790c281050a067278fc1dd0cd93c7673086c89e37016c2608f198da627fc11e4f178d06198a78ac67511753c4e02880550bc53c460ad80c09e1f3c0c786cf0115693c2e1f583f71551382e4188f011c153c265a786df16793c1e7808ab91aa22ada782c1570225340e6818a329e072b0464b8aa69dcb3b945a486df166d37b60088dec9e030fdc4184eff898a1d3c02b85e69dfb004400782e89df718c42f2c2bd0f4d17862f280590bc13be602a80510bcd3bde3b687790d913bd60ad80bc9de735fc17a4ef195fa2bcc2958a569db711942424ecd9db63b32777c15b01853bb6339867716713bae15e87a703220b92774c2e705da0af40df402580ce0092773cee714de0ca45264ee7867e0c9c5284ee58db21b9459a4ee38002000c1654ee1964a14ac52f4edf964a160458b4edd94b602bc5574edb8a3e148c52e4ed99dae16ec2834ed78a1a04dc2834ed5857e13b43d34e098bfe16747044ed38562097c12986ca9da3147c4ec4ecf929616044ec4da180120afc6d04ecd965a14845334ecb952e147c5504ec9807a044a763c011001e0bb2762c0190cd93b0e36489ff0e313ace32989fb831a27ea751ca4f06b22a2a727cab306b2297a704c5570b4227fc0204da1812e335617482e704c206fa662c4eb0926155c2378506987f14cc5e4c6870fd9281e1f283270859281616182c51339280e2998a018d261fb24ffc6c904b21b4a4fec16d067e10d24fdc255037927e6628842c93ef227c75149f5914233524f6c8031b4127ae3fa8cc493d3217c679400b93b6002a4f3c9cf13d927964e589ea93c7271c4f449df93be279a4ecc9d313c927464ee89e2935f27844d749a393b2268a4cec9cd1339262e4e2898a930b27044c2497993ae25e24b1c9d512c525464e18950929b27244a6494b93a2252a4f9c7c71c1127c63fb8c3e937f1efc5e4405d937e01724a3c9bf128d249e4de8926802b003400a49ef8022393a4ddc2751d6500960068024804300340104023801a008a00dc05f0035007602f801c80bb26ec02e4007800e0172002c00500b9002e500800a93db27d400549eb93e2002a4f4c9ed0015279e502800a93cb27e400549e39406002a4d7ca070015268e4ff800a933b27cc005498b93d6002a4c2c9e7001525e64fe800a92c727ec005495193d2) (ReplayFast.packedGroup 6 0x14746bd513b84a225e288ac7990f4a1e8c009800f000600040089115227e277c89e913b0fd6143440b89cf0ca645228a7c0f501e205340c2513ba276452e4e789d7139a1e8c343914aa29b19ec8a2c7b913a944f63d2913d228a1f8c3f089cd002600342445145939e1e8c8a287e5229737b48a4c7b713a9451e4f182b9138945163cc800300021f9c897d12f1339450e3a28978a28301743a18978a27f44543d280350072201c2df913d9bba44ee29989cca273100c4478850a26f1b9400551358d3e1fb2899c68112f144c63d989cea22b1e946a389cf0002000c88a87b313bd44be3438978a22b1e7c8979115113644944115115a25e44544f087a51a8e273c00180012256274c3d28d47139e14644e385c7139635ec4e0886d006a003c006800300020aec1b28f03136626dc64a89610a2a02ac0768161226217dc2be894aa2631e7c3d281850296445c2b9512f8f4a351c4e7800300020ae4895c7bb131544862608576a22b1e946a3879f0f3200dc01a8883103e208c88a82b905820f6465c835308122fe47b9884f0eca1314890912b0172036c02e827b08c144ae007800d062203b4142817500b944861a98037006a000477a8f270a860c44230869f050a0ac288ac79f1106208c4e987a51a8e273c28c8799006a000c00089c7224a272c897911507062144777911722422614057816d1aca44ac4a45121801e00347ee80eea22b44943cc80350006000477182d1222a44844c2512f8f3e220c41191250f321e9400180010b82170c5cc885112960e0c1438573225b055420e512b8652000c00088e91232033c179808707ca44a64e2912785762532892c00300020f3c1df82caa243220c77189c9138e1e6476387eb079e145c4e583e5065244842e09123815e0bcc48b88f11ac944864e38ee31d8e0f3c4e589c907ca0e8c3cc88830fd644744e9816d0652000c00080af05e6244c496842f1102276c88fcd6312f1447629c89cca23706240c086092233053c428511591061fc4007800d00022f5488a8eef01da445e0a88184a22b2e644288287083a05640a780eca22721b42e38f02a2230f5441188270f3e098c1724ec18f321e4c17382e51042208c04c82631d81443e37d86f9008144361b2910b813a0b9a884c6990919441e1ea83d700812f66410881f07aa0f5c5ec4ca59042207c3278139194944161e383c91bfa0104881c4b5103d4406627859f1046207c1e383c9096a010287fc3e3073543f626f848aa1f7137c31250f98f261e641cd83a104ae0f8287bc39b04ae0e8287ac14b0c3943ce6c6839f04fe255a878c1b90c9d43be14b86770ec143b617990d707de0122662c7ff09d642b42ca902b0ae633142bb50eb90d633946c88e10a16716a440f882304ca42cc02084b10c36189422690e982a20602859c131026a42ca873c34d0f822f7c189806f082202f2872c34d06963b32871c7fd08260e62870ca2f000e00144ec50df883602f27dac62d1f6943761a68312a1b70d7446d50d98c5e268a86bc2f304de0bd286ac1d906ae087a61ac50b0a1a04e461a4bd39e5e2f4a78cc79f0f463c62869c007002d434600780130a21433e2978f72a19b11ac68850cb8b962c5a864c5cb1641431e155878ca06b40d44d850c5913a208a861c51b0a2943063388a7ca17f25a431b50bd914e3d5285dc0d111d2252285cc8a71ee542de12e82b0a16b05fc30f50b3913216a4288850b0c4a187c3cb84bd095a1f9c23c84e2a16312ec27150af84ca0f62856c4eb0b2a142a5f8c7bf17e142ae2d78822a153187c31284bd09c542461999090a14f359453150a58dae2cfa851cd51167d426e7a885af2135428603280630ec10fe61fc8721105d30c63858c30a13f3f7c0d28a30a13304bc3125095a12a18a437b80110026194a2ffc5ff213142760078013139e16a428845ff80d201b42ff8624a1373d447dc83d11bf54266034806d0c453ee63f98fb8a12f1fd466150958fe62fbc1e989f4a1230fac8488f911061424e19d833315d142461d28fa8a11f14b42ca84eb1ff1423633e8662a1171efc34087eca0470cfc81150898c5a41626a2c57b1a89421e73f8d74a10b0cfc0b68432a107129c2375081a056143a83fc3eb2039406e33e901a996714cc349846919661942809c8b5202541f628c8b12a0f722fc4b2507981ee15e283bc7a10ca541d6275859f0a1541ce275859f1ff1409e3f9902691ab23540b750718a7e2802837c4a70aed41b632786530d2611b2835c7c1140141a62758f42a0cf19bc83087eca0cb019479a50638cf62d02830c7bf0f822ad282fc7bf15ed41767c18af4a0b31efc82c4bc98a7e2f2282dc3eb15b141663438662987f1efc61f49219242256282bc3eb1f0f0e947c3505587d620c2829c4690911413e3e08353209d41467828576a09f2d1461f8afea09b14cc56c504b8a663fe2817d02f0add4126377864ca08f194c822c9fb0da1410e27782c50f4d410633c86270e02193a81bc583206d40fe1f5903d874a3aba81dc2c3207318c43d3503781f6153281ac9350aa5399e33c8e66a067055c0405031a05615da817c1570aed12862fd84a10bed40b60f0866ca05704a403880a0a053246c49550278dee2092812c6f70ca5408e1f5901ea0431294270501f875640760b6842e9427284c0028007131539762c58e5ca037)))) (q (q (ReplayFast.packedGroup 6 0x4c007918f8b3e4626275850ea3031714418854d07c603dc1cd4923919e248a84ec0010006279c298909ca2fb37b44e849c993920fdc2e39146a2e31eec8b851798b96448a8b8c0030002279c297909ca2db2e445d35167800600042c5917909d6279a8b2c2e9086e0baa8afd125131545363de884ea28f148489151438882187a8a0c7970f3a2132894c7b51315273e3dd89cea24b1ed44ef50ed81621452771d125138a000c0008ee313a2000c00090ed230d33263378013002219c466451259dc6000c00089bc9dc7000c0008ee31316004c00889d7229a331c8a24ee382de003c0088ee2a22b42744ef50ed82de003c0088fcb879e0baa771c35f05d1180e1dc839884d315bc767416f8006000488a89d122da002c0b7886313c221ec4e9887d13ca463c30182b9197209a42ec91428c07000c000911513a245b4005816f10c6278443e89e51dc6180c205840d2281180e771879f231e05bc42c8003000244544e8916d001621f44f291251046218c4f0887b13a61e6442885d90bb6180c02e827b08bd3b8e0018001222a27448b6800b02de218c4f0887d13ca21643cf879922be213a763c27b0561387e0ec866c84e70fa47e54269a31e1e7c3cc888922ca213a0b7c003000244544e8816f13c60ae46f6416f8006000413489e5231e0bbc892911513a209cc8b3898d172205bc17980af138246046f6c7af1315356629a89cc84d3000c000911513a209a44e991891bd9049621981250859344e4438db084d335642148003000209cc8b3898d172205bc17982f122da002c689899d04d2387c05890649c3f05bc001800104e6459c4cc88bf02d610bc1d483b1225109a60e38037001a004413481c90566270c4eb868b0439344e0018001222a27441399167132e25846898ded8f5a273a6acc16f000600041399167133222fc8b6800b052a46442164d13a2fa463c3d28013001e000c000850f0b3e15ec4a58b7f8b8617ca0b7cd1313c205bc3cf879907c62dfc4284d13800600041fb894d0576262c0018001222a26f63d789d082df2dfc00180010b8245b4005911513a209cc8b3898d180a05bc4f08d511346463c4de86f70f5627524dec003000217048b6800b04e6459c4c68c0502de27846a889a305de463c3cf87a31042207c8928d1313961b241f8871b106905be139918f000600048b6800b0f3e1e8c01b8013002205bc36a865313aa1b5c4d18d59137a207c68986c90da21d046a3c3890479344e01c8d46937b35641d182ef137a272c2e08273000600048c7879f0f4600d4007800d0072221c42089d3222e1b2c36483890982125c4e482cb0bbe0f9416880c31a2603b44e04d59a31e1e7c3d180391042209442086c91a8f13046ac49bda31e1e7c89288f391122082139c2ef231e000c000911513a20c748a3832513ca27148928ec682df000c00082ef1bda45b400589bd22ce26544c689991b5e2e4445f8b7f1a8e0f8c42582f322be272c70f82730ec610cc2168141024a4644024906511e602bc0b74e1f85de212c8af89cb000600048b3898d17220f8c17881c7231e45b4005879f006e00d4006801105160a5c4e182191c3e15ec8b888229c3f00340088003000244544e89167131a2e441f182f1038e0a2c8b6800b052e270c10c82951c3e0bcc0ae899712c2170417780af13820d84771841500ba17644e98ed10bee17cc0b590eca2bf463c8b2912522be3b1a6a3cb7f000600048b3899712c226546d785c105de463c6f6916d00161e7c3cc884f0e361d6c3ac828b2326274c8be8d47232e279489291951046058471e5197800600048b3898d1722387c8b6800b052a43b28cad195231d351e8c780030002351c0b0816b13ca4656892845ea327131400180012287176c8a1805c9a8f1e94001800122fa17dc2bd858d1a8d46460018001074e0ebc89450ed800600048b3898d172245b400589bd0996419446480b121d909ce14782730eb5463e0018001222a461c4e850b182fe187c310853b216146362ea8850a317228441151898006000488a89d10f4a004c007850f0b52461e3d489dea30b000c00091838cfa25e26f6c003000245b4005911513a21e8c33786711bd92dfe0018001222a27443d287a30026003c00887a90f5a1eac4ef89e716fe27528c0c35d1d8d45fe4f183eb058225328a3c003000244544e883370656451a8bec003000244544e887a50026003c28b85250a1a279a8bdc2390d9545e600180010af6162c6a3cd4713cd45de3368978a2eb19944bc5173815e26128b4c3f105e1459e0018001222a27443d28013001e45a48b3517185a20e0c1ec516f890e26728b6c003000244544e887a3002600443d487ab13be27543808652a2bf1e7c3cc80030002213442785c107c60bec8b289c706ba457c4c2516b8cf225e28b4c5170a1a146c4e751678006000488a89d10f461f443d5866f1bdb37b44ea516588061024771516382ba055c1ce51618bb22ec288cd11722320612689c003000244544e8887f0f4a004c007852b02da10bc49889610f5a17dc68989e6a2bf000c000911513a202bc19882f3122e23c475a515d914e316a8adc7990f46456633191578cd21ccc0f15155843e088c13b82b2a2a30db43f5514b852e07d288ad11522a2452a8a9c297140d45463d2852f1bb945263448978a27f275c12889cca27b) (ReplayFast.packedGroup 6 0xbac1b181bea263000400c8947171e0f5c37886fd0dfe1fcc37b8053002a44c4159914522e60b9489f81bea2e700041eb801500aa0d8c0df82eb013e04dc239882311321f8c27284851339451600086d50de2002c37b86ff128e2e3c89889e5135e005c00c8bdf13c60f5c4b187f300a601543d282bb228a253416a836506c626144a89173104637ec5cb89d91296334c2e28f190e3643aa8b9c81711321f8c4ec850b13ce451e2e385191af5451600086f10dfe014c21482b3128e2e3c1eb86f712c6451404f87b713cd45160008019002a3ba489fd149044144c600083d70fe6014400c801700a644944e88bdf06be226c4118133026e117417382bb084d44963d58962a23b110c4f85115833e18da84dc001213543562e385f29a4f221c69350d190b2218c437887d135e277c4f287f118f1426e450909aa19f1a6483bc5390fcd273e29c8250939b1a6c3f749c5914e433a0b7c8010c5a1cf48bd400d8e72213a001c885109d0006001800102de00344e689c5069a273a812c153017940262e58d50939b27348a24587970a161c45a4efd815a173428a4ee383ca0a148d14ecf8f8e25e275cc5cb0a2933d626b878699931a1c24349e181560f8c18a49dd8a5e22343f549d58fe22214428416f939a2754001800102de276e3dc898a93a7170c28a49cb91361fa20b7c16f1df9272634490d4938f1f1c33649c383b2384c1358218938315bc215c4c50d9109be39f85dd10ad09ae13c82b280bb0a0c0f24037934224aa009c26f04d610b2008c62920490036000800312f200dc4ea800d13b6004c0088679198d00de001800100ba003e3d589d0801b000c000805d13a23b8c4e5887d0856271c01b851719ea00344e2816f001e004466482e905d61f441d1898d13322e4445f82f3085a0a5c4e1836122e510ae001800100ba274477189cb138e00344e283e5129a27048c3405d806e145c67a800d138a3b8c4e589c702de003c001800100220ba4175836306ca1f743f183a312a226144e4800b052e10ac1f183e507e201744a689e113a627043fe816d1102277c42884351d9e1704804893088573b8c4e58003000200344e2816f001e0044174836312a22724005829706ca261417583a3006e33d44e380af05e6244c496842b02da3ae24e4c001000600344e2816f001e00441748365130a00dc1758cf5138e27744f0907713be0f144e48eb8a0ef41dc01b85c71d7141de77189cb10c2271c0008003001a27140b7800f00220ba41b28985006e145c7eece37192d2776000800312f200dc4ee8eb9a23a274a4eec9c719ea00dc0b7800f002200344e282e90fba1f94397800100060d944c280af0fc627746ee892d05d60e8c77189cb02da10bc43c89df1ac617048a34ddd92263ae24eecee31396271c001800107c60f94743894c93af222c5ce49c182de003c0088039878a0baa01bc00d138a3b8c4e589c702de003c0018001002200dc1f2894d13820bac1e289df007244c24e0c0370002000c02e89d713a101760008003138e3b8c4e583e5129a0fc44f087fd0f7a223402e403799ea270401b89dd10b244fa6acc51d1ac900de67a89c11dc6272c43f803713a533d600689c502de0c7477e49c1801a271477189cb02de003c001800100222704489892d13ae277417482eb06c60d941d18951130a10bc216829702da276c4e988a3173a25e24ebc00d138a05bc009800f0006000400882eb0f521eac3d689df13aa279c8688ddd103a41da4e0c003000227044e7c9d10026000c000801113ae1eac4ea899d230a331a4e0c9c705e600344e2816f001e000c000801105d20d948b949bd912e2e7201bc00300021ea43d69114806b228c5ce400d9dc6272c4e3800f001a000c000831f006e27044e789d3137a278443683f11fba449417980ab01de05848d089b9117e00d467a8d59129946864e38ee3139626f44f089cf1a9a274a892c9cf13a626f44f08ee31396271c88cc913136635326acc00300021fdc8924035938e273c01b89c11dc6272c18f8035001e003417980ab1ab203ba777c415073135660b08185029e052c8d049bd806e270400180010f76279c6ac800100061eec4f389bd139e00dc4e08ee3006a003c00680010f7a377401c879d1106446407780c31dde05644284fdd806e27043d78fdd13b946a639c8978a3433b8c4e589c7063e05bc0018001085e33d41d191a0a34f220c1f051a584720e828d1c27d0d9546861cd894ca33f0a1c212405d9dc6272c4e3816f006a000c00083e307ca2144427894d0bb2176c2ea805ca33b08e420a83a0a13b0ecc430842c9f9b08fc1cf43ef863e0fbc7e649cfa13a273a0e5c1cb10a933d618f83e519e9464638e882ea13b00dc4e08003000213cc84e9124a2e3053406151678d121fb201bc003000226f40018001006e4492767c9d3000600048b38ece80bb3ca402e8281074100de77189cb22e2274c0b689c7063e05bc01b80350006000429080af0f76279c8c8894b0b8635ec28a89e1129232543de88830fe224644ae82f307c60f94428884f129a131479485e30742015c11f87290d72002c40f88811c7945c68b88001000644928cdc7eb0fce1a541b74039806a004c00780390a1a434427585baa333229434c87eea32f078c332519583c619b28c9c71b0cd92736009801113ae331c33e89cca323)) (q (ReplayFast.packedGroup 6 0x5840a091b1223e26140b681691aca279479a89e3058232e44a683f9135d447e29a80ee9ebb37b42d489d90b623b3c00589471eba279444080011bda16cc02885a9128e16c47ae818513ca276402a8ecf09ca167c4a5857b00161e7c00b80150b8626748d8853309161a7c4a8829701de26140b68521067e17dc4b288bf086a42141d1911f1042220c4d74f5d80021e7c44d8f5c9bdb1e7c4128ded133a1e94825853312c6142c16c89da9bdb1e7c41287a513a237b428787ab12c645fe234899ca2e7129c24b4d4784ae351a8adc25d05653ec600087990f4600648d04ded85b237b277cc0011df13b3e000879f00a201547678fb1103e20946948859112e27448ad85e70f3e1e942b98bb722df04ac089515b8002251c3cf8c2713ca26bc88f8ed113b2006400a894b0b8a20c44d98c4d0f5e046c4c5866f05720b5c168821f22b625e288fc3f122fd3ec600089470f3e014c02a911f19c245bc44b896313a23ec46f6511f8002167c4a589471bfa15ec76789d90f3e309c4f283c7129a447c4d7886d0b8a0fac6db8c6aa23f167c76780011e26447a8b7c9db0002251c6fe879f07aa338444b800e9f63000415d879f0f461c047d88dfd0b3e16c42d983d50376125c5e88ce10f063bdc888c24504cd3ec6000879f0f4a209488382d908d6143a767c79f1d8316a4407c89d103d046e3e887a90f5e277c4c580e30572279419589e281c7000400c8017101e038c15c8ecf062d038e000880f01c622244d7889b13a222844ec88590236002c1e7805100a601544f18fb1129a109c8b99111104a45bc8bd91ad13461d3438e8b87136632546268ec1129617144ce91b30f460b9c3d68eb513ce02744c251b38002278c4e8801912f2199c337868b1da2254419787d0a36304dc2db85050a0212128d6c001104a274402a91a90da212a47608496a35318b44bc517b84aa08f28bac00122f545be000811b01c6222444d89d11f6245cc1e7805100a6109c8888825101e0b9417687a30f3245bc8ba9184a34319bc8bbc66912f145d600089471bfa14147e29124a2df000400c805300aa45ba888c80f01c622244d7889b13a20f3c8ba911105c945ce000801900a601543cd87930fe645be3a69176a223000440780e3111226bc44d89d102360f3c029894722ea098c17387ab12c606e461882b1025e11627d8c001101e038c44d89d1079e251c15d87f711b60b9c7d88825226243cc09491a09f6300043fb82bb00a2251c09b8ec1022a0e7c12a91a89d83167c8c2480f8002038c45089d9111226bc44d89d110b2046c00583cf00a60c741ad835d068e110c4a8898513c619dc29587d1131a3014653894d0576203c3fb8399104a44c44ab480f80020aec4f8885900a2251c4078ec1025a04541cc8b9704aa0baa760c00100a204dc051859f129604542e289f11e022532071c00102360f3c0298055128e038c760835b056200ec12f8fb910421e6c3c987f122e53b0600080e302360f3c02989471d823ec43cf88212262097c25b82b100821c4c09b81b905d93ec60008053002a251c17282e704b604dc1588dfd008208440dc8ccf095e45ba760c00101c6046c1e78053104644443cf82b105ca084473e81b917ef44944e840e380020f3c0288019002e014c7d880e310461e7c3c98bf7230d038e00091ad079e014400c8017128e46c423180e305720c5c1738ec12365038e00083cf2362118c4a391ad1f723ec408d805100a6461c4108c31096e1c4c13182e505da1e648d980e3013a316c8dac9e70f5a27428d9c1830b52028a8d8c001079e251c8d68fb100a2014c1af834713a2461c8d08820a35b00047d883cf00a2014c4a3803b2346118c1af834713a2461c8d48c78a30f1fc48c351a3879e1104099812f104643463cf82e69f63046c00583cf08b6117c18e835f06b60d741a389d112a226144f18677234604cc7e9817d024e4344411894b13b227c43f8852b129a26bc3e885c51f61468e00083cf00a2251c0c191a1104e16a48c2411b80020f3c0288053128e227c4f591a302360d741a391ad00761c247dc8115104e46ac4f8845f048a060c13385a90376279c3db8962a35b00048d1834706b6046c44f83cf00a2014c4a391ad104e208c63887010f3e1fc43fb81bf084e0bac8d7c12f08bd46b600091a306be27444a391a8a35734ac41091878fee109a3bfc1330305046e00091a306be27444a389eb113e0f3c028843f0556115408d87f713e231e43bdc12d0229046e0008051002a251c08d91ab18e21c04383877b0efe461c09d809f08e645ba8d5c001128e209c8d4cdfd2309468e0008947113e0f3c0288019002e014c8d182ad055646a441388210f361e7c17282e7037e04dc02084b322d619328d4c00118e21c040df8ee905ca04dc3cf8822a347000444f83cf13ee116c23191a318b231c43cf812f05cd468e69588210f3e1e4c18b84269b5b0d6c6d65175a2621e8c3cc91a300021e7c8c383d710461e643d188292262014c02a9173000200643bc876722e9468e000882900a601544a38c7122e71d348b951878002251c8c391a1986244928c3c5b3230b1eb44f351458c5a1f0c3365131a26245144e8517b8e3645ce7628978a28b1bdc89251318002251c5c783d70dee1bfc3f9805300aa44c44418823172e04dc669913f057646a478c513f85ce) (q (ReplayFast.packedGroup 6 0x4a361f891769a3334646ca528b8cda4a260ca81e2982b071c60a52878cf61efc3f65285914a3dfa941c7bd111e3d52940c51f13a549fe0c681be92470f1441243b592460ed293ec2c7001d49ee29a850aa4f308ec3655277813a0baa93ac1d1062549ce1b08535013a3a0214cc42f086a09b414c52718806213a4bdc00912f549be3f8888918f149a62a2848492f7062c670472592f61c92910c5332441365e2ff8d969a2b34549348a22a4db11bc288526b9eaa316c0505269946e1edc513853300da019c91052678a6e422a932c8c500352e063e38b80a4c707140ce526185724372710c5191c41497e0c581be8dd31ba44644945928a26ca92ec7b91425496e91887a6a4b31c7474ece9d1c21495e3ec8506a4ab088c110818b038548fe43685c5192d368e378881e8eaf0fc44368949192a22fc4ae89b30ead33be0f582188bff48fc5138a2319de290c2ff8a4717e6368a929c74f1c2949460048112828b051428a524f8cee283a926c3590fd9492e4008d8ca1d70a3c87552498f8a102442852478cf61fa2922c0ab11fd490e2128193074149065ef8424a47f17fc6b745d1815a174428a523d869e384a6c2c4ef0222200c2b94ced83660baa673cd030ae61e9c15d8d848bff17fc44c8cef148517fe2ff8ced19cd48ee33f8b8099cf339c6ad52398f5a289a91bc297086948d61f88ba6a4670e6411286b0a46313bc4a34d018f5e284a677cd010f5a33ba917cc05106148b63e38a36a4570ba40378ce0a453023c0765219910e208a68ec1c70439340e90c8d031a391d562cf8754a44f04441cf52258f461e541a78314a43b02442a34d9f92721332681cd9f0c6a340c90e52238a7e14cc054521d805e1e840368067006648745138507243211bc51b92218d0e122a90fc16d1b4d4876511803309e64864239806d00ce121290dc1110aed48663138a3699cf339c2ff52179c96078a90ac7b51425484e27689469a033404511521181ea03cc03780c28cd71e54335520f8f8e1e9a680cd01146e01b4033867d0915483604e850a98570ff41a3803b241a04a40978b8b072e1164400827518560b92906c34705cd482e1568788a4131f0434d920786ae1fa2902c3c505760e62006c7c30ff20032901c6d70d5d4806431882ca3ff0c5c02e8314940f0f9450391fda0520df28fdc80104761b428f9c2e905ca04d48f951f985760b948fbc3c1078601028fac2bd0c560ba4172864f0ca204d425a91f384ca01024bdc8b712f547c620a82390e82215c3ca86caa3df1a2460551ed8f261e641cd83a10272095c02051eb86c60d9401051e98a86008424351e786be47963dd8a8aa3c715348f0c905136d477e143842700b21d328eec62b0ca5476e25b81390081476615d910aa3af15bc2b888030296049c08948eba3aa1fdc2d78dfb18e2050e1e388208247154c2a58143024623aa8eac7f71046207c1e48c70a3a71fcc5c783d71045474636d86aea39f143c32582eaa39b137c296861aa397075c33251c9956a41847b251c7858e0b244f151c5881a21428e1c8890fe21d14205884ea383223c61751bf942e001c00289e2a37b227c1568790a37746e4575886716b546e642d887315d946de3cc91b3857a39828d8c4df115218928d6c097013e0452890c4eb2242338a8d0c07b1de9460e5058007000a26128bbc31f05e11626265858921a944ee0b5858d0bed449e3d2879706260c5c887c1590179441e09a80a0a20b0bcc0578a60a20311ec66850eb852a235a5ecc62d0e72198a000c00117b1434e0009100a16700048824bd380022f4a84bc001220d3fc600090d2986300046184fe38002443a7dcc0011f713d7e0008f5e994b00046524c35800230d27e3c0012165250600089409f7700047f84fb180023f8a65fc001197d3e960008fc69ebb00047dd4f2580023c927a8c0011ea13cde0008fa49e3b000479b40538002014a762c0011e3938260008e0880a3000402840178002005a02ac00100a9006600080189cc300047624c59800231624fbc00113ed37f60008dfc8e2300043884dfb800237ea70bc0011c2d37ce00090969bdb00047304ce1800237ca661c00119c11c5e000871698e300046384c278002309a608c001198527d600089f497a3000460849eb800227aa5cbc001172d2efe0008bbe972b00045e840418002010247ac00111e92e3e0008b8e93b700045ca41418e361aba08dc139025a0e72007c0010f321e8c00c9177001e3d740a0811b0f3e1e944ed85330a6e1f7c7db88230a1e04d46f64ecf88de143a4edc9d11eba4492007c0011eba258c0a0811b0daa1e7c3d28015128e142c28384b508de276c6388b8f00163b3c4118fb10916003c00087990f46014400b80151136220c44c869f0fc227940c289af13b2254407991750b8e43ac89380a093b71e940a08f5d0a16258c04f89da9f6300047ae8963023601543be84e51132003a7aec14102361c2c380899d00021e9400a80551ff211a429684e52306121a79ac5cb10593c4e29a80a09d9f09943d287131c0e1194283850f0a6a37b616c80a08283000408d89471bfa1c344b1800f0236205c4ce85332275046e0008f5d13a23b3c0058fb11bda16a44ec887b1da2046c4cb8961131a324c60280550b6213942cf894b128e37f4123857b002e005449385c31e26274c2fb85f3133a) (ReplayFast.packedGroup 6 0x168c2d290971f714b3e01791d3103d4b368dd8b56a59700bc44d8fb0a59300bc3808e1919494b1e01784691ff219343288ed7096e098c02051678f7e459a6e6c7bd1b9927361b488a5139940ce3d187a102b640ca962c02f092601042cd81030ae54b0e3df86890cc94b060d68f20a57f1d1442b502582a6409295ec12f03014aee36c8a9ca54f057495352b98cf2199295bc67d0cc94a9e0aa8c1ea54304241cf4d478d3a351a94ec33115154a6620d8419142532b665682f0a49f05fc3115239803e151291ac735109948b634e8790a45300bc3c48787055613746fd8bd1104d484e0ac8080842b00bc10a8020a40b12ec81051fb87ee0be28cec4e30c3545ee1438312a28b056c0ae8314a227059483250ef83a6087a873c02f0d32137c29c919906d60da4010848aa1c71a6429c8482a1b312a424c4b7f8a322dfa866c31f1a1141fe0ac841ca0d715e42b7812d022540fe01d85bea04b01dc0895023951e2a2c5278a8d203f0ca41f28c629fcf00bc0028ff09f4b2c2472ec7bb1535161672e8b050b0a2c5278fc23507313c6e78a85790ade04b425785be9e2b12ec25284e49d1b0f742bc856f025a12cc2df4e3f82c238fa73dc1d50625382609a83e09bc70d5c1d0819303c936ce0ad8d409b5710646cb4da58e7e21326cbc741109d3656143874a9adf0c7c28c80af010e05b45d3890f019d35ae0178007000a277a6b0c489091612b42394d5f84f208826adc01f0445351e00f82209a830a14026c02f0099347e21491129a2b0d0468a4d19865248d245dc52b11751d264348d1e8e8f0c8c5d3466b805e04a402046678cd6199a2dcc74700b61d222dac5b5007a16e218cc521063134562958f149a070b048734cf790da408a673c86d20fd318e43c901e91770d0c45d4bf390ee4a625f0c70321992f2643e90ee949721b481f4a47898a3c6a521c5591c1109be3ff826e947f20048ce4a3b8f7e2f2251bc62f1e3d28ce3fe8de2945f1fdc9024a278c6247ea511c7ff1d1927763de89dc943f0b048714a1b8f7a3db250bc27d1fcd18fe31f8fb6941f06646a34a0b831a45ea4f0c62d21b1251e0178007000a25e23aac02f000e00144f245ff80ee4092036c739228901ae0178005000e3982034ca8503b22d0a027c02f18c501360038fa4809706f432940338f820d64838402f809e0134025802f142634545198a230066290c5f98d6a80cf0efc75f4033809e0134025802f1a0100c6234850e805f00bc0368a4300d6283c0188341143d00c668a8a33006606cc6ca80308067251c0368a43005e01ac507834514160cbc50b831d00d2019c05b9228806301b4521802f00d6283c1978a1705720c7468a8a331a0600c401982e50c9e0f3c95092a70e2901ae017831d14463454519806b00ce06e434b822280db28dc68a8a3314462fcc513802f063a33dc50787bf1792282c19f8a1f17c235ba017c06d005e287c5f0929c80db34545198a231b66290c5118d15146601b45258d5b0bfe28bc2e388651b2e34545198d030c9a350495092a70fa228fc73d8a3a80db290c0178a1f1a2a28cc51185ff1a0601b4035806900ce00c401989e1091a193495092a70e2a49bc1e78755111215141ae846293c334545198d5b14451d5e1fb82f0805f286c5218a371b2e278468a8a3314461efc3ab8d1920e2291c0178a0a9437365c50d89b3189a339c68a8a33144617fc517887f0fa235046adc4692471350668a8a331a06193432892a10372493c51f4ce79446345451985ff145e19bc3498a4310fe1f4250dcce7142e17fc5178a1b1a9a35045254a1b9436365c6b08a471abe356c5134d5f9436357a6cacd151b5628ca6b0cd951437339c68a8a3314462fcc51387571ac241c4505802f1add1d5e68a8a3314461a4c03680670eae1f74245475786ca282c94e802f9a2a28cc5118bf3144e00bc50b8d970bfe28bc026804b1b4a28fc440875714961fc4441882307460f1462f8a1b10a20f942e083188eaf02bc0b685c70eae38826cbca231a2a28cc2ff8a2f1b2e290c5f98519144d339e5118d151466339c28b8d9714860d348354ce793c2339c916929d1ab734545198a2308d217fc5178a4310fe10a468187551ab61934329866f0d2e1a3c90987d1141e28fc5058999052e05b445f84350746209495ac8270fe222c26adcd151466288c23485ff145e21fc68192a1254e28fc51d8d1f14961fc476a8947036636cc3284ce79ab6278615c8d151466288c2ff8a2f005e2fcc3498cf70f820d3451387e9141e41c442c8a0b02da496c673895d12ca325445f87b3148e36944418a3f14960a5c71089e12109496e00481b319c1339e2ff8a2f1a060134025804f19ce17dc2c5857d148e28ac3fa925a99cf17fc51785c719ce292a959c1e30cd14ac604184f4a55f0b1c3d350d59136207a632cc6521a94ab62e285810be54aae3e18662a553062c334523193f60e62673c5ff145e0134025804f0b82170c51587fb2462339a909cd15146606cc04e92130a1d4a9e68a8a330dee4a72952c7c50582104c18952a380120282950cd1514661c0494e529f85723384915800923fd4a7668c8a4697eb1fc45fa4d199a321ecc513529b8d1a2f9a94cc3ab22a533de68a8a330d2a01ac0338cf6a52f027494ac36105d133de0dc8cf6a52706e4948c35b05c94a3e3e187fd0f4d))))) (q (q (q (ReplayFast.packedGroup 6 0x4ff639887331fcd4fee576887d16a94fe63c7878704be0aba9fbc72f1126214a9fac2b90692384a9f9c13103014fc615c8349276d4fbe43f8754a7db4384002800727d721ec00553e9875241929e6c52b0cee4f349c053e7826e028a9f2c02109154f8e110821f04b60aca9f0c7f90e7e215a9efc2b9069239ea9eec04108d6141a9edc62f002d4f6667080a3007606fa9ebc25b05614f5629892e50a154f4e0d982e8a7a3078420c8312a79f22cc42653cd98961f4230cc02501e203b430c8540a797104c3fe8856a58b175c96242a38e5a0a8c3c553c998ce17e29e3c195031e08729e2c2bf057a26ba9e1c2770561204e25b881311364f0c22f845b02660dac0208259073a0e64714814b0592166408a53c3896e204c12f8041025a046c1cd8275058e0ac4378823ea7830da422d845d054e04cc02053bf8fe61b3c364819b04794ef63918048a77728cc42787351fcd4ee604c82e6a76f07643e38316a76b016c02c8041022a12549da82b50e1e099a9dac7830ef2099a9d9c3cd079601029d7d3af0ae54ec62758ce3275f15bc084849300814eb63ce87a10da627fc50b53ab89de25e29d4cca1194614fc35253a78b8a4e962908d7aa7470d641ab80209cbf20041e38e5ea74316a490cc7f124314e7e34f853306ae1fb29cec349057247ca9cdd39b14aa0cac528539b86860cc455450e98c4a43a430d53999862191409a8510a72f330c9bd9392a72b14cc34c8df4a727208440f85b1212d4e463fb87a6a71f0674172938d84ae09029c5c7c70832078495f879f06254e261e787990f260b944108c7904c612dc38953878f7e1a1c4e5538191024e029c2c1ad0ca14e0e44d8f5ea7030a5c842537f83560b929bec823103e4dee3839096a6f3339c7c8923e846f08dc00353778b52349a9bac25910414dce3d281af07aa0baa9b8c19304823c84336536f8e8a213a9b6c1df03a21aa2791d36d07aa0f5c791536d8f4a1e74175936709fa30c4412536b873e055408a53698b0246029b3c7a5013e0baa9b2c3bd0776010227dc79d0f42194c23584fb26c720949b0c3c9078e01029afc823103e0f246184c7b8f3a1e8463d4f238f4201046188f22a6bb1e743d08bcd0d96276c13284ab0e314d6e1e38dfca6b322148ea535785ca361c17548eb913a23aa9aac7970f424d4e3a1866ca6a30ff4189534795362c2453f8a6124e62bda751c5350a0e1194285866b268e262c7fc8a990136031407b8a8d0232044c78287f51282016402b856f10b237c43188b8f0462209470a83a307a21c6c54787ab1542225c441874f154a30fc6788ea3269f26c448d8e0ea69b04540208155078e4d2e1178398a6931eac54c534780fe49ea9a2c7b126871ed454c534187264b4a99fc31d05d23d1299ec72b0e5a001293dc09124f54cee599867514fd476e596857d163d00be01791daa3d700bc8f551ed805e47b28f9c02f23e547e601791f8a3d300bc8f451d3805e474a475c02f11d5475601791d4a3eb00bc8fa509b805e426a000c02f0001434e01790d2a16700bc8594bd3805e2f4a84bc02f212d3fc60178ff0986300bc6184fe3805e3f8a7dcc02f1f713d7e0178f5ea12b00bc84a4ca5805e329261ac02f18693f1e0178fc6928300bc4a04fbb805e3eea7edc02f1fb5313e0178c4e9f6300bc7d84cbf805e32fa7aec02f1eb93c960178f249ea300bc7a84f37805e3cda78ec02f1e393b160178ec4800f00bc0034005805e00124fbc02f13ed37f60178dfc8e2300bc3884dfb805e37ea70bc02f1c2d37ce0178df29bdb00bc6f64dc3805e370a661c02f19851c5e017871698e300bc6384c27805e309a608c02f182127d601789f497a300bc5e849eb805e27aa5cbc02f172d2efe0178bbe972b00bc5ca4021805e0082011c02f00450106017804091eb00bc47a4b8f805e2e3a4edc02f13b54ce61cf83990ef705543bd53378d061cc4333533596423a7c5ad5333809a199a955c72f25554cc63f986f10d9d4cbe01785a10b3a0102996c7a509da0ba40d58016a6570274098813322161e9428553298686148c3e85309813a4c22993c7f10fea2c8a992c26103854c8e31789d0a64318ac4e8531f805e425c410931d84c60baa807c02f201d34f62628d3ca6371ffc3644dd3805e17742ef8dd2a633213c6a0831aa62f00bc6fe8714a62b1e8425a84b70a1d4c4e01781b921e2194425a91f2a6232d541f88ae6a61f0fc4179530d8f2a1e5c963530b8c3e188c25784e2a3ef00bc8fb5309805e442c1748bd3260f098409c83dea60b099413182ec9cd71fcc735530381320d7477453018c5e254297fc02f0d0e121c241853f00414bf60178b8f0d954bee01787f707920f1c1c38041172e124c2ba5011805e404297cc02f212e1c0470c52f78f8e19a297ac1b905d14bce0969024a5e34bc4437887116554bc6596887516a14bbe437887315cd4bb63fe841507320a0442b4e6582ba3992975c3f107ee2bac75e8ad4a5d30a140f152e78a16143c296846ea5cb00bc2d385ab00814b8e162800917be0d340378cd4a5c316742bb52df90d60fc441a52dd8b8622ea96dcabb174e299a96cc6d10d920a0411e52d59a7e3bea470c02f000e00144a648dd8d924b5436740b38f2a211c36440898166022446e88e0a5af00bc3948ec50d9e213c96ac63125a709fc11e52d1805e) (ReplayFast.packedGroup 6 0x52665a194838f5a2c229dacb5921631ebc55250a3858e200c02d948329324484275839329a6428c31586490d2a53343d350a390060b1ca41949909d6534c8908387104a04241c993b5001219bc85885c10982174c51394df08f611fc34f84650a160104a6a819f21462d12a6fc6a515fe4d14a6dc36326fd527e1b182e4a163200c1639483293213aca699121070e20940848393276a016c02c80090cde15bc247849508de010423d847f0d3e142ca6a819f032206bc3d380a10f821f4c2128b452162536c851cb411dca527c5a390a3136626c44b4896f0c6e2cd438e86aea9bb2d6c2e38b2ea9b72d1ca6cc5c7164d535e5aa85c71655535602d805904ce0ad421f844507fa3af490880a0a9a718bc5e35499a9063e0ca4c54d1968e2b8c5938a7f167e29843a494cf9f224e02a66c7c1298b07a40ce5499a906200c2388687293253144918fa4a9972cf4a64c7b91549531ea4c94c596761edc58854c3a93e2d5442f8b2aa93f2174a4f507da0fa2cc2187c19d03d20c3c3d3549f90ea2cc2a4acb5510c22b9aa41d3b5058e200c02c949f0c561924a41912109d611a42358393070e04243d3819d0082197c9b6946104ce0a9c3545483a93e19249da880300b2520c26085d3098a52a4a5f867d0c560b1c40194950f2e159c336819303be51841cf83b9077e2a443da94c18f762c42a4ac2c710061e9c2bb865f07260672a41d49f292a520c33e94bf968a52ee3d494baa97b31ac59354bb8f662c3aa41c6490c564ed4163880308da520c2538a270aea16e41c9865d033952e65ab87af154552de2e38b2ca96b2d44a56c7af153d527e401949f22420e1c4128109072613ac16394ad08ca0104a4282c7296a1a8c0d48267042e47e49a254b5a93a4d12a59cb61167152c6598851f16b1527631781af293952be32f819ca95b1a84355862f03a606740d594aba68a5212a53c63715e9527e9da8803294e174ca4f94a9904a207c1df88b0a94f5254a4f54a58b8e2c92a51c7c90f4d528617282eb06c2028aa4fd499290952760ce865f0f4d51fe58387ab161d4ed6163880300b6104c2ee949528fe1ef49da862b0d26192433d86950f4e07a4275819d08da0e4c2538574a76b1774a4a947f0f7a100c16388030012527489084eb07260e1c084856f0f4e123c261819108de213434f93b4a93b1774a4a947f08e21a1ca4c8b44a93721dc43a8adea9331ec43d98b06a92f525c52c85211609525e28c851d14b952564019493091e4d8aa49c8030aea52461c38824a9171a8423887c30c5e13aca0b547f858e200ca3f862b0c92522c89084eb08d211ac1c9838702124a3c354819d0082081c133548ba8fe192431585dd08260b1c401805b291631a4a48869703d206741c985750ae6130c8a054918c9218ac163880308da1aa4253857507260e1c0ce820b05ca523e54d948d8f6a2bfaa45c6490c5617742018413058e016c42188b3290611ec23c867d0d2e119c30e81e9033a0e141178041025e0baca4587b51689522e55194898f522a82a41c46d094e5202a3fc5dd100651fc1c3857522420f72a3fc5dd100651fc63486a30d4211e4a44847b0c36520c9a454898bba0b1c401912109d611941c981090ade010426181a9109a099c3ca82070339521e9788b5316ae21ec59753499baa4d22a42d47916ad4d269a48aa0a90706ac163880307ba3a342ba87a107260b94105819c98d31f0c634547f8bba200c421947f0ade13ac2399481895a131aa3fc83f080622cc2ee82c71006016424784bb07ba11bc275852d215a1e9c30e92bd013a18bca3ecb4328f71ebc9a454798f562ceaa3bc3c9008151d62eb814f0c3951ce23b84ad08d951c63138946a2eb45d438e89e112f151be112879300aa014c4ab823f134600fc12b871d093220942b78d6b0b82217436c882d28db26c44b786b0a8d701b44a354698f76279aa33c4b72635519602084931d894a868fb92a0a8c705640a983a0a8c30a0c2124cb182a601dc06146cf8f261e6c3408cb08d9b1b3c3cd86cca8bf03d475d8024a8bb1a3c63b4bab89de2eaa855c1b906b60bb24fac8a1215627d2a01c0072805516e25684b30c49516615686850441515e1ea8709104100e615d8038a8ab13ac8908df10aed4f169e282eaa8a71ebc5ac54518b3e13ac7dd881f0dee30c40958135224215dc6f8850ea89f1e343c3827504a61a4415751b9a3722ba44308b58a89b01049d993b8a1df06ac877544b8a5a50aaa1ec739287951263d182e8a88f189c331866d0cfe078aa22c6270cfe510e0d68bcea88306d4176543f90a6215c3f888b2a87b1fe442b5113a22610caa1dc66d0cce189c35554398c4e19fc332543790fa0d047d454358506078aa19c3dd090d50c631789e2a85f1fc44429396a11b189c846542d858a0b0c007542b8c4e19f496354298586077c4f9831301720ddaa13c15705820e847328257047d509600c831aa8470b0c028542197ea507e41183d31861000e3f88737000550762868ed70141506e30386010a0d506634594149a27176468954178fe21e9aa0ac7430ccd504e1d9842ea8233504334523b8c4e48eaa07c34f276d50361fe839aa817076434292f6a8132f44413540790de2d52a02c2790f19431640f937b2189500e00289aea80313140ae8287000d4ffe203804f05720d1c2028fe7062d)) (q (ReplayFast.packedGroup 6 0x38540ce952b2ac237c43cc82bd28aa53a407b812b024e209451b95430d1a14dc3ef87e50a5e118c57f954115362b34a869029190d550e027800704fe18ac0ce82bd2971501e42d9406aa7b05740aa8ce30ae21ffc6f854e5a9ca18c43ff954aa9cb555c13f828300ae3ce4275830f001219bc6f8955f2aca11eca9e9561033e539434f86990a1654cca2a87930fea550c42c87eb05c2071401d926b01420d6420f5543968e17041f18831136625a4aa18b32aad30a5c57055438c6e1ec4aa15567880a0c0445787eaa9cb557ca72556189d60024ab0952b8f3654aaa9ec4eb2a7a15c2ab2d55f00ae3ce4004846f007a044ca2a87f52a09558e7c88cf6aabf0a1c02b8f3909d60024aaf847b146e1e4cab0c50b2a665152aafc28700ae3ce4004846f007a044ca2a8793146d557677295431675555e3fd95572ab718c4aa555578ff6015c79c84eb001251540899533007a4146a97846e9e730c3c79c880320a218ac32494f12aa6001c087815d0ae237c4249823b08da1b2c33e868f0e9d554e16382832a7f08d40ce54f1882a105c00350519e720b1c401830f08e60f74238803f20a20574003804f046a54fc34f94c7124653c4931554990ba5252aa1cb4d0dae2d4aa9fc803298e248c9a454f190061e8441283870aed51d63d6947ea0a3524ca634f3980123ce43cd87a10c7611cc1ee803d20a215ba79cc30f2a7e11e423d866f2a86192433e869708ce1a4c34795491be21ffcaa5800728ea05743ff954b000e05541f1857316be1e5c3d295530e9e1b2c0c98f39083e5454a4394f1297a26cc62695572aaa55667a287d0aaaf4ecc172831d0fa2555658787b316ad3ce65af815907c6101c18b88b1063a207ca4394f1297a26cc4dc8c4d117e1f445a88a8515a62ba45ab82971e71554e3d2954b000e34f420681e9033a1b148a088b3104a554684b954f95361ebc3dd8b0eaa9b1eec562554b850e09fc3655549a9d255240ae8007009e09fc0ce87a50f3e15dc0958825297d55262b88103000e013c13f819d0f4a1e7c2b75543861e54fc23d847307ba54dc01e94e9007e00240038113050e15c4aa194ff0aee1e5c51b85e72a921a7c0e2915d083e317444c94c6aa93531c412881f113a228435181ab1bf1551e454878caa8b146c58955438012044c2b887fb108a207ca635541a9362d02a9fc47108da18ac324803d094e53a6a74953782ba05542b8c5710f3a15d2a74c007009e53a413f952b8f3e0672a74c009000e013c089827f0aee1e940ce4d3d88361064003430f861e53a4a958d3d08f611a4232805900b6109c21184eb001254dc890953daa66142aa9bc4eb0a1654dc3fa953ba68a54e659d87b9154554de1619511013e06bc02055338252044a69ec059061e016ca9584270586108ca7495330c9211aca88951509d6016402d84270c5634f4a4755358f6a2a6aa5cd489297154265b68afca9131ed4a4454d5a9aa2d64a848b5a9a7b0b0c02d80590012288c3e381df0f4e067469e82410076044c2b884c31a7554ce02c830f00b654ac21382c3084653a4275800908de00f401f84a7095a044c89085710f361e4c3ff87f5098a34f412094e52a662bfc352934503a206ac0ce5533a9fa22943c687eb0872140c17392ccaa632a5c42f8aa4aa5753a4275830f00b200243fd85dd0ade448424784c3022604a409588252a5654be23d850aaa5b1ee459b552b8ff613ac237862b0a16545ca8e87bd0fbe2132a8ecaff0f522d0aa8bc7c30cda06543d355078f4e06743e281e8a9d30c3c02d80590cde53a431586492a0e123c24a906d08da11ec23f867d0d2e5474a8b8422aa53186c224861caa3b54746939527961254963d98b44aa4329fc5668ae31f0e2a6aa8ec7fb00120f8c5af94bf104a207c84b8bf510b21074161938d033a0c3417f95232a422c3ca8e8f46aa4703c4079812f014d5486a8e8f472a3f1eec550551d9332546e45f950d964e2b345718a9b207a2982a85c7bb153d4f3e3e28409279d541ea74830f00b60164a8384270846542ca86951b0fea4352a8dc69315fe54663d98b08aa1b0c3ca74805900b6541ca868426aa2f52fca8ac7f52a272f444125511a766543e1a382e4aa1b5264a85c2c30c9218ac02d8a230cfa077c236819d007e0902a84c8711661541ea748649061e016400487fb0bba428c2b781130f4a00f4094812b08da0bac33e8fa4a9d30c3c02d8059001211cc1ee8471007a11ec08990a3084e108ca748f731136531aa7fc7f5298d53a6187805b00b20f740048473007a044c8518423084e53a42ba8577098a1e843cb8d3b297e53ae412843d103d53a63ce94eb1a7a15c2851c7fb0bba15d2187c05b10060b1c85194e9224213ac1c994ff0c5619243488679061d53fe40194e922420e1c41290a329fe1a643409505a9e62bfaa81c85f164d5406a3c8b42a9ff200ca749121070e2094a7cd4f928f31ea4a3c54fd888610fc3c654d5a9fa53545ab54fd90b6219459754fb86ba442aa7ccb3929ef1ec45ab4c45988a1f42966d345168946e68dc92cca9eb2d14a79c7b1166553a685194e90d321a342384f479e8e1f42a78cb5929df1eb458954e9a14653a433c9498a9db2d643d48b5aa9d72d745a154e9a146539e2388683293153965a194e38f562ccaa70cb5929bf1eac59e54d590be2cb2a66c7b11671) (q (ReplayFast.packedGroup 6 0x54a62b9856f02aa37c4a53c05b083952163fd84390c9218ec187841b0f8a11d43d284ef0032005400b9051062e15c4a998113007a04ac093846d20da0bac23d869701de0dda23ac7a70ae615bc03e905088730c3c23a84eb2a7a10e4401945502220e1c084882520a215bca4283ff0806529c77c85d30a5e229c285926b2a0b1efc4a354a79df2174ca3cd479201d521623a84eb0872200c1879455022241442b78387104a54f4a4294a72a03014c21254a790061054ab99592a90b103c2098ef90ba6564a828c0551be110e623a953d09d610e43fa882528aa207ca99843d20ea11ec841856f108a181ca4e8422887311d4a9e84eb061e4144a428439294e109c8ef82832a0a5404a7c852f114e142ca9994550f361e4c7fa87eb06d2550423c86a4aa0354f4a53949d084d529ea9e84052a02529c4e29580a94f54042e083e30cde54a423d850329f20d4ca86955d160220c44d98969294e067ca9d954785720ba2a94d5012a7a170427594f90f820d4c2858f732a6610f4a2a879f2a52551c34f95a51df1551e3528aff268a567410182e4aa535434aae83e30cde1a1c5808831136625a4a53819f05ca54eaa80d53d09d654044e2952908f614c435590830ade15c43cf94ab281e1a82a94d53d23ae37c425d9528aa0354f427595472a021f041a995a708f6140c3528aff210615bc2b8879f2b2e080c1749344ab4f1f0427591d70a1637c484180550d3e0b14ad2c06f23fd551e202953d09d61f1caa38687210615bc2b891d70f3e565c026865d098e12b4274554789d6551c2b7857123ae1e7c23d86ab281e3f9c03b8054aa8f37c484180550d16551c6d094b8aa8f0d1ca5c51d789d6551c2b84439a90a414423a953d087222a48eb8427050e09e43c684792999568e42d8b44ab43355c41b5547aa66142a8ebc439290a11d4a9e830f080a475c2e99594a3af11d4a428439138a1014454953d09d6473484195010ade22a4ad0862123ae111400287312a8d56863c9879b0ede135c0355599868e335221cd05108ea54f421c842700b6179ca824439a90a414423a953d061e5664ad085030bce131425e94fd29f21a6c452878d055610e4774953aab435684a8088a51ee5568634094f8ab3354f427595990d321a6c34088a50f82420c02e8f730ade15c43cf9596ab335404275953d0d061a14841856f0ae21e7ca99850b0a8e0d4466a94b8a90b414423a953d09d60c3c211841f050e0a0ca829599293a5214297953b2b3b142c5ef920d012e02f2a42c4eb290a5674350934508f6567e285809700a556763e3866d0f364d14a2a80532a6601dc85693f108f61aaaacdc7b5153d566623a953d20a2108ca828279050e016c20f85e70c0a56644518c5d2a75566623a953d20a2108c14382792a0a016c2f3860505065664a2a95332159181630286070f195666a8087930f3619b2ab1d56320a954f602c953caa0b11d402d8057050e0a0c2758df10ae254cc2b7850b08f61e4c3cd866d2a09565e29b87e5062e52ae03b80bca0a311d4275830f0ff651540aa90510bba212c42285d51092013ca4994ab2b2b0014ac9cd6b2b231ec44b154ab82aa54cc13c840b0f1a52aaa4dd49b15ce21e459554ab80a601f4a55850b1b0611ec3f2868919aa5236a468a90ab1b1ee456554ab80fa52ac2858d8308f6151ca1d846f190e557aac4cacb0f562b4aaafc36105cd524e23c84ad09c1414623a87fb28aa0554a9984eb0ade129c8284475861e0f7423a94c729265624422955f11325632aafc47507ba531c401955f061e5644ac983bf1049564ea499589108a54dc45895818ba65602ac8c47507ba531ca499589108a0c3c44e958cab1f0704133558d87ba562eac584ef1df1562e401857702223be2ac4c803103d561e34487bf23295616002800aab07005c8ff5581800a55fe892900eaafb200c5d591b4aaf71a1c4a3555f88ea200c1ee830f2a8615dc5bac11100a52d9e5b38abb063e2ba25b3cb6716e953fe56d832b155943563e987a688eb0f74a9b830f08ea53fca63955f08464354a3f557990ca2caaabbc2b9196955d65aa8b3110f62d62aafc3dd2a6e55cc764955f0ae155ce2ee95718ade55ae27780549d930014764847288eb11d41ee830f00b6015ca7f95430ade11c423d94c72abe55ac2f388a1104e55be21d8624aadb227c3c6556ba9fe0f7418795430aee15bca63955f00ae11c420f947f0d0e1f046c1916f104951fea3f95658f6e1eb459c55618f562d62aafc845103d501ea038b5910ba2d42aa0c4432a8154ce0389532aab72d4c5758881165d555e5598ba714bd550e2778052aa831104312550da9862d6c5a98869165d53a602b949d80b6179a23ac479095a11d2814c7ad16213ce63d68b0a990f00f401f83de861f0c3c79c953d000e321c401949d2ab640a2a4ec62b0c92554a814cc87061e3ce4a9e8007100651541c3882509d60424163827904fe0a1c81494d3293a4b32a72cb5b16a621ac575549da9a65274a7294db0d4a119402081af04cd539634c878d299b12b4237549d8fc21f4c7755029990e200c79c9455070e2094a808c87061e3ce4a9e8007100651541c3882509d60424163827f20521194020949d297140a66438f39100651541c3882515fe1ea4a664c87861e3ce4a9e800704f209fc143804f07c65394315864908d2) (ReplayFast.packedGroup 6 0x56ac3d181110926420c1cf847b23ee142c04a8041078e4b32a3cd5d72a7a13ac4a882910ffe0c3c5d593b119c615bc029805504660e1c84188252bb251e470a862d128d51e602980552b9a51e2aecc30f05221ffc4a88bab00a60154a9e801928d5575e4a88291061e0f748c2952f00a656ac425847100aa46d4ae6c6990d0e1d3aad5c7ff26361b343d083930aed54be3ff856f0ae21e841c986d092a354bc4a8830f08d254f414887ff0c76552cad58a472b9300144ce55ab8ffe552c753899c92a30a443ff952f0c76552c1878951148e5214349815d189700142b5495185221ffca97863b2a960c3c1f1866f290a1a5c23386930d1e55bc75389e712a2274400595ab0a36409c40f95150746425c42c89e51e8e312ca1b4ea78ffe13bc7538004aadf055402884ef0ae55216ad6948508d954be14887ff061e5734a9e956f2a5e209440f95cf087a2114211552faade0c3c14895cd2a7a13ac3ff95cf2bae001489084c52a6654bcae455d7aade0c3c14895cd2a7a575c213842300aa3be44e29478abaf55bc18782912b9a54f42758b8d009e51aaae4d0832b9211baae7c4eb0ade15cc84195332a5d55be18782912b9a54f427587ff00b609fc13c84392106124c029847b08f249ec2859533012e025467180412b9e179caeb869f0382099cab790e9113256e2ab7c8a72add575e275850b012e5756a3d95d396721ee455055d1980a3c02ae7c09704f209fc2058845103e56e40e0869f297157363ff83dd2a6e10e4ad2956b0ade131423995c9807e2372ad2c3dd0ffe3b242bb84730f42521601f92d888730a1c7a088dc85230c3c21c829110065214234945502222672a42c30f08720a44a42867b0d2656b4abed18512f152161878291290a5694abe921b236953ae4018bab20a215baa42c05b1be24614029521b800a13048c2c80309de486a2b5d185201d0a462b582910fea53aa148c56b2b4a10e4324830f290a0a44234846b2b92573421380532b9619eca4755cd8cf62f4ca4755c988720a4423594850ad65694324830f2b92109c02994b92b974ecc6c4c2bf1b11572621c829108d615ac32495b5a9722f4e15c834717a60b92148c4392b6a0a42ae3cb47168221745a24475ab661ed43d98a9285235214ad28291084e016c6f8830f2a8615ac21c864908ea1e643c995c70aed55065ad951d8f6a2a9223ac475297136b61928aaa88eb0c3c21c856b290a0a4423a95a5084e016c6f8954305060a1c32495c92a3a36b423d847908ce4ecc2f395412b9536b613c82830c921aa46d6802300a60afc0479164aa3b10e4347951cab970b94176879f2a6615daae4c63b0cd911d6ad2842700b637c4aa186490c7611d42b8879f2b8f54cca5fd16529710a4614887c10f8e52fa148c56b080a10e4324830f2aaa19ec34a869303ca0a44a4755c58f6a35aa148c35317be0ae4172929f2a8e10f406c8290ab871d3403555559cde5552ae0d12b13cd56fe57e95bd8f5a2bbaaddd40716b62d5c4318b529fe73fcc55251438886450aad6c4a708d952162b58439061e1feca4284eb08d211aca2a95ad0f861ef4a8e55adab4a54cc2b5840b08121fec21c86490c760c3c23a87a70bba212c2ea807d00d6524c16593b305da42aca7e835f0d51521620595a50c7656b4a4287c30f7a52faadbd3b305d556b6277956b13be52ecac9c67b128d52163fd95a508ea1774425800500d625e22b5d5a5087218ec18783e3290a107c211805b2a8637c4ac985c10ad61fd440f88250aee21641d1812b01ee54cc08982c50f4e43542f387c70c0e41d45a388311362246c30287ad06fe2b12302c37f15a515aeac995a5290a108c02d8df1061e550c13c827f05060a1c20f84390c9218ecad6846908d6014cadc850b0ad61e4c18185772a8e041cadb456b858a1e9c2b58081060202dc33685e70046181410c852f0d5156e604b80952b6f0f6c1338040ab5b5694a42842300b637c41879543083e10e432495ad0f261f0418185772a66551ca5c55ad887256b4adac6932b5d56ce58895498f762a8aa4ad4952a9221dc5765521917e5482ad8c945106156be57f87b315dd56b6a5c94852b260c3cad28423083e10e432495ad0696551c04780529cdf1eb473755ad8c765694211828300b6179caa1841f1ad215ac15c864924560c04ad68afd2b2e40a2ad6c47b08f21a3c456805321d2569e0498080ab2f1ea457e522b857248ac18b5593ab4a5214211805b1be20c3caa18283050e107c21c863b0ade15c43cf87930fea54ccac9850b08d2565c336951caa531ea45a25485ab4a10e431d830f07c61feca4284eb28aa03dca999529108a17742ea884928a21e9c03e811300a627944ef8015002e25344ec8127083a0eac43c8d6905f60dfc94c80ed1236460c4958eaeaa531feca9487c508e952163fd84390c9218ec1879485108a1774424881f1be2569cad687a70aee01f4782803d20d956b627795ab93be1ecc4f355a7a90a212421c863b2b4a17746f887fb108a207c18795a70f4e15dc03e95ab059610646b587a91ba556ae31d8d692b53014c20e55a789de46d2ad2c0591be254daac9c793290a107c21c863b061e108c02d8287050637c42b8959300ee19b4a5f869317be523aacec3a506fd564e0298422ab0303bc18080f4a90b0c3c3fd94852a5213bcaa180510839)))) (q (q (ReplayFast.packedGroup 6 0x192414884b32c0a1654234850509fe167c3c0830f060219ec5b1841f2c12523a5b1c67b08d21924a478bd32be50c062cf850508d2192425983010d522d8cb09841ea36f0164ab64b63a972158e1a495468603167c28286490c7612cc180841f23be52e4ae591b722c90c062cf85050c9218eca5c932f09d635c415c95470ac60bac17f83010102095ca958b6313a10c3e3c082912c0a167c282843909d6192431d84b30d1a52e4aca841f2b964594187879f057a559aacac59f08d2141457e94b916c74cbc2cf84eb0572551c17582ff06060c0412b8d692a56158c3d4808113bd1e0614896050b4210e4275863b0ff6575caca878116c61ef43d38d7d0af237c4261805b109a223c20e4b63abbe0a44997859f0a0a10e4234859509d6192431d84b30d522d8cb09d5e1297158460578a52abc34ecc8554b63aa12521c3fd95d707c6107402d827f04f237c41338579074603dc57e8b63131e1ea448d837f15a9577e27587fb2bae0a44997859f0b2a10e4324863b0f8619ec3d395e10816577c6348447087a099c0cc8244abc322cc20e94bf850e21323c0c291087218ecb0284eb2b2a1fecaeb859f0a0a1654324868d2bc2524c25f878100b6213420e8799297d57863fd932f0b3e1684275961108165784aef561189d61fecaeb841d00b60a1c13f82791be21e341338579107e0f6c76a8112ab2b1fec20c87c52b29581621c86490c760a44668867d2c09583eb05960daa3e2c3ab05c7af0f5a2a4a220c4410886188ab04d1652a5e0af44bc551185725442456c8ad0c46053c95e8423050609fc13c826707b60b640479607833a014a90ad2151ad55816259906d2931580e3fd888918215806afd87ad2bfb2cb45a8888115d157ee5868b0511022b6aafcc7ad161a2c1453b8a5915b64f361a193cca49f225492752efabf24bbc5a8887715d157e65758b5710fa2d4aaf4c5230a362962ad5c34b2a8d5656aef95e50f4d559e8288578aa5f0afc8b24439aa5e1ffc14895670aae10e40ae8ccf265e3a942cf8595096656542f384231df213143668a0b2b9654eaacac59f02ba1774aca5567aa5e0a44af4847b08fe11e466784eb0b2a1684282859f265e56acafe95672bda57e402c805702b20554ae68fcf00a2020415f953aabf3107c99784eb0ffe109c143954b1f9e1e54afd836b1eaa112490855678ffe576ca7c869f0d0e1f04ab382872b9a108c75284952bca0d4c02e8579204a0c5aab3c7c11d163f3cab384231ad64ffc9a255678f821ffcaa5843900a6559cafc55db8ffe016402b95eb058618c47e795db0f4d3a963ff8231000e18c475255fd8b3e1a64a7c55fb8ffe57ec213559985725662af5c15902aa01441628080ab570a44a9795e9199e4cbc2cf850508f211fc23d95eb2b56103420595fd0e7e579aafece8b1f9e5652ad5c59f0b2a13ac3ff95ab2bda1ef434f86872bfa0a1c421841d20fe1fac0a7815501de0dbc2bc8efb0d823b5402855fd8f7a4cbc2cf85a10b2a13ac3ff8fcf109a1f84afe80511b4257fea9a8b44abfb1ffc0c2841d01ea57eeaa5843900a60304afcc7a30ac202021d6c3ad07562a3aafbc7ff1f9e21343ca87990166552c2b0841d20fe57760408050ab57106c20c95ab0d0e5774afac73f128d57767458946ab57106420d87ff279e56ac39f86c12bb957ae148952f0ffe12cc239859f0e522f04a7c5557a7660b9aa02c287280954beaab82912a5e4cbc2cf84ff0a0a165425995ef2bd61a6434f86872a7657cc1af93b31b420bb40d78978abe7107c4578c5cabe357c4597886d15d557c6430885f15bd57bea9782912bdb167ca7c55eb852257a6259846eaadb016c2135557852254bc2cf932f09fe14142d0859509d612cc2bd87fb2ada0574422884b10921774a4994f92aae579e0028d6b000e5642aabc7eb07c609fc13c841908161e340c2955d063a11bc23f869f0d0e01e431988c10322030c13380ef07462d14a4d880b134a1ec4489955680f31e9caf48ed500f2579aaf4c05301860af4af3c0ef06dd55b6a9784eb0ff6575c148932f0b3e13fc28285a10b2a12cc237847f2ada577ca7c87bd0d321a7c34395e7111e213426185791b06044aaf3c41d030a0ad4ac095e50f4e18cc46081970336064405e826717be0f6aaf2c2c3058a0152af1c51f165d57864498735218d577eaeb8df12bbb00141878578abaf01640aa8df10af156ae3e287a705860b1415c934513bd55b6148952f0ff6167c2d0859509d6016c02b8287081637c42bc81132ada21346c186870d0622caab6c7bd29f154be6678290a0df226c7b94951855655b2187c12d02aa044a148c30f05221ffc4a8906f0c761924aa5952f2a7a11a4ad595d709d61ffcaa58bab2762338c02a8233070e0e4470a82671b7e1dc4aedc65b0e9d575e27587ff2bae212c4248e15071e1e9aaebc4eb0ffe4ec46718233072238544238dbeaa5f0a443ff906f0c76552c4a8830f2a5e057490d95d70d2646d2aebd52f02ba254414887ff20de18ecaa5921b061e2672a97c2910ffe41bc31d954b12a20c3c5d5952f2ade0154ad694798cfa251a966d1f705d541be4a882910ffe575c27592cd104a0f1c1e4838720de0102966d5d72a7a2544a3c92cd24360c3caecc9630f62277aad5d21b13394b36aeb84eb12a20a443ff830f050e09fcaa5816f00a6) (ReplayFast.packedGroup 6 0x528e1fb8aac9c1f53e4b0e96291c1e11ecb1a84730fea0f742bb803d1e0a1a0c460807d2c3e1a7423f8079294658743fa963507ba15dc239803d1e0a01c40048157204a17045a385e700b60794188831d103e27ac4128859222e0e8c5ae80ef15a62cb45748a6720aa3e4467356358fea515483a963382ae54ca707d4f92c3a58a42e087f52c3e01e4337908308de11c42bb803d104a309c07b8f05204a207c1d18df900e201f442c90750a2e58cc70786850f92360a707cda1063a538478189b31362313448d87d115a6383c55d5633ac661a9c1a4856304060c42b19c7c70f4e196418d56298fea58a2ad1d5a3168558c60f0831a9fe300147f8804d063558be5968a670a4e2c3ab16cad507ee2af28b8c0f51b4245c4078562b88f611e430d56298ade584c1ee562795960fac5705625a10611bc259856eac472b541f58aeaac432b3c1f58ae4ac3f53e4694961d8b3e333ab0dc2a50f1958660028112ac2f4ecca7d8e2908bd58562ca8cceac2715bcae7960980b237c2b02cdd32bc3001c0029124a047090c14486590f4d3a961f28ae09d17408c54b443996821c7459f438386be0b9a148c5d3098d01e621c807910060a4425995dd2bc23a2c31d86490cf61a5483684eb265e0e0c7524e8babc20a4425984392bba01e4401847308de13ac2cf932f08f21a1c1198e8b1d4a1e8c31896050ac20e7c8fb953aac0b200c36682872b9a1314640cc8100a93a2e20a84171d16251aaf0c4391f065782b00c2c92bf30b1c4bc55f7858257be3e087a68707105420187bd056a0e0c3d355e1852212cc21c8079100611cc23784eb0a0a167c99786872a760aec8fb912905ce06bc3ed8d24a59b0aec96655dd8d1a1a6423755db84fe09e41334fcd881e0b047e655d795660c9454c55b58582483aacac2330da15606348869d08dd53f6212949382ba575a966c2c70381493e3d186312bb910e614884390b3e141403c84b32bde192489494b8a2cb45945978b5710fe2baa8cacaa3157a1d1c5344e8b8bba1cfc7455165a2ca2ba443c8b2ca2cb21c44398adea2530aec9665101845e25e2752c8032a9608cc62dce150da212543a748ad80aa1d3a220c3930af110e61488ccf19a219f4a4c4383871e0e0c1334079852212cc21c863b0c9201e43ff954b088222b433d869320da13ac282859f265e316c20f842722ca523a62dc4eb0d1a1ffcaa587c12bb635a43d38ea52bca44a2456c44100f21ffc21c863b2a96192414884b3115a13ac2ae8cd126361b4433e868f0e9e55ac8db82310082166c62d48ad852222b42ca9492915b0a44880844100f21ffc21c863b2a9619242598cd108f219f434794fd232a166c2cc8041115a109c3e4956d08e922b623a9511115a493aa7ec557263613143a7510189fe4402a49c44100f21ffc21c863b2a96192414891950a0a167ca49841f084e52e48b2d56d0f324592a49c7ff2972493e6b483032a8d46563ff86490c7612cc668867d0d1e316c213960f0f9255b262dd60f0572544418788b12b01110603c87ff087218ecaa58649052212cc8ca84410cf641b43de84eb09fe167c3d3924f2bfe1ef4ab6841d111e316a927c41b1ad257941619129858a44a46b551958aae212c98d444180f21ffc21c86490c760a4425991950b3616542cc804119a2440423c844109de15743688231236911063ff954b08ea559ca49841d249e4ecc220949585ca0bb415f80a2a927053cab6883f0c45465614894950b3e4654a5c528b8c761f0c33f8b9f0e724a2a8cac29100f25254997859f0a0a10e423484eb0ffe18ecaa584b32ace4654a4986a92bc21074459956d108e57daa49c4390c7601e43ff95672a96192439486c91c2a125412b949305d60bb43cc94fd2ada10728cad5670f8619fc39c8efb2329525603c87ff087218ecaa58649052212cc668910108fe19f434b868f292a5654277855d26361cfcafc95b5081a15ae003856aabf3106c69e856aab2b1ffcaa584b32b2a56d420696030b7e04b42bc84952be7001480795df8f5235aaadac3e306e2107483f814f01e65804afc960cab2b106c3e287a72bca0b0c162856aa92b1ffcaca94950f4a1574187931b0da216fc020884304ae2fbaa4ac7a71df65252acac799107e0c3cac0d2d10b7d55b63d38efb057e0142ab3c7c51ad1304644d8c10a9cb5394a958b2b10d62b7aa95c86910da2b9aa72cb3116aa220457651119626312e3dd8aa4940b2d444348b2c9177219c4318ae68603166c02040798602057414884390c92312c2ca84690a0a167c03c88bb0cf6179ca4791b7069a551a45dc0790522312c2cf84390b2a0c040ae86490966179c02d91b72b6a108a03cc29118964cbc2cf84ff0a0a168421c84690b2a0c040ae85590aaa192431d84b30af6211442588490bba1e9c02794930cda22ec34a87eb004a01e42058437087e001c88840798f4e0bec0ae911700f2107245dc849109621140ae88bb0d522814a5c95e11daa0af4ad448bb82ba17043378691218e50140129117083a001c00290e1201e1d54ac088bb1309312e180815d0522156421c86490c7612cc668906d0cfa1a3c6259555172e1664b079097000222c4a888447084e09fc1335495857e25e2625c559108a5554000954e97a7014c6254b63a92a53923c0c2eb05ca0d2c051430f826e04e417543018872)) (q (ReplayFast.packedGroup 6 0x5722b5cc04d1fce0c42b5bd69110615a86174844b05d54a469d992909e0f3c1cb508acead6b37044d956b3a57a187ab29c4ef2ca55ac603b8016a5774aec54f4fe19fc22b5ab57c6792d5b1a3c57b56ab8f2e1e4c81756a995aa2b242c58ac4ad47056cb5156a787e22b02b52d4b716b15a8e0a98570ad33175cb4c8570ad433544568569f8c16117ab4ed44f1c295a6ea948b4299e733cc6788ad513d22b22b4cc14b0c4127063ff849513810a7614e8266ad2f08dcaa756438f8e288c3ff95ad290a55a436882c313e6590c0ad857488571ffc24a842aad2b0facb49c5c715915a4657183eb15995a3e15c834905c95a364838b86acd71ffcad6846d290a1b243689669007a0024b3580590e9d5a2e0958d7cac0f3bfc2b755518ffe12542e9856eaa9f38546a096070e9d4dc6306863b00f21fecacb881f104a34a4aa8954f26e25a040958d7d0f4e20f42b784a7212e1f0c5a196898f5e2a6ab40c7fb0ae615dc2ee8df0aa9f18343fd9597104a207c31d80792d02210498d96552a9d5a1e3d78a90ad03554430687fb2b2e209403c943d0ade553e253909715ee11a4aa7567d917e454aaa8c7fb0c1a565c40f88250c7601e43cb84eb09de59f4b40916f2d0617744208e0f2aa2520c57e56859aca2982b29c7a50f2e0c6c026965300315a0e3fd8857267a15d2b40c4eb0f2e18343fd86490c7601e413795690cfa5a0498d856510ad5a06b148946acfb1834acb84eb0ff634a403c85df26e250f4b3e95beacff359452b567d89d62094aa8c4672aa159ee52c8a771f4e2b6aaf4d5e9161e147453353718bbe015c02c87fb0c9218ec6f8856f0f2e1e9427584ef10ae01443a5867d0cba11b40ce803f26e1565e306955508d2565ab3cc005020e596eb2d8040ab2f565c57f43b387662b02b3bc72910a559d615f94b8ace7213cb38c741128d59be1f28ad89ceb04ac73a566dac96374ab31c37101d9594e3d2879703b60c6ab25d0e110e235aab14c7a51e42550a8d7c135235d569604995b6aaff3d8c5165569ab5a5214b34800697a717745e9554daa9a2a32a3acae707ca2ae289ed66d155943d6ab48a7c8c1b1834764c4eb28fd3a8eab28b0e9c1f01ac51b8e608c1b53e4b0e87f51c1e183402c902f1be2124c841882517a211ec23c881f1d4622c42eb90f5183d3a8ea7c87f52c3a183481783dd210611ec83a80591be2124c412909700f2177cb2a8c1f20563a8c3d78b428c1b53e4b0e87f51d9256943068825103e573c30390ad2c82124cb254ff1800a001cabf460d9d925694b3194f92c3a1fd4707807908e611c41ee9653007a00fc23d847f0ade15dcb2086a31afa044c81285c10ba6002496c8795103e426c7f8860d01de51d45ac8b0f15762ba489e8a66ab4b3b24a7c961d0fea383c03c96290d4211ec23f95a5104a1194b25d0972ba958de0378016ab4b58743fa847307ba00f401f856f0aee59046be8113204a1704b2580090bba569496c87410f2a58dc40f882517ea21641d1818501de2d745698b2d15762ba453383e5063159b61f28adaac533b24a7c961d0fea01e451196532b9e59542f34ec9a9f25874b148ec928fe522e3fa96350c0e207a9a7c37519a93b26a7c961d2c52383c76486a108f658d4a4c4ec9a9f25874b1485c10fea383c03c8ec928fe20949df9455103e0e8c095847b01ee21644588d7d0d5648f4a7090232b124d3c783502395661eac55d4ec9a9f25874b1487f51c1e01e42ee87c31be215dcb208ec9104a41d440f8bf5025611ec2a388411afa586423786ab2916505c0eb803f1bf2090c1b0828904225122764c7c308e611c4764803d007e1a2c8e187451afa0adc51b9022acd71ffc0898237098a15d2b34c6c905021b42b33c325067a2942b32cacb170e2acab31d6150ffe1754b12856f0ae611ec23c83dd0c3a052cae74f0d9e1a2b32b25c7ff199e11cc1ee803d007e15dc8178f0500123bfcb255661ac8e014ab2fc1a9033958f63ff856f092a142cae7963d2cbb015c3a7565b8e8208b470a5659ac32595e0868050a8470b14a115655acaa50f63e1943cacab18b4511800d0bbe210403687c31c2a09f403556538c5a288c3ff8ccf08e60f7401f86d1205e08dc96c54ab8aea18740a581129fe33fc40ea831306360d54a5556518e8a075c336564f90ae4cf42b7563f836a0b92b09c2a108b552763da8a96a77f584ca2a96330a154cf62618df09c1f383c3ff94f92c3a34a4b1f949d2b021a7401e803f094e11c4b1285772c8240bc78290751b464cf430393beac7f1ffc3d084eb1b460f7477b549d9c1e58fc341847b00f21ffca7c961d1a5219bc6d189eb104a21643b6889d293a119483a90972c8258f409a83d9092a17047e7825725fa1e543d185e71df2015c0ad809103ca0c6c76694e11e1e26cc62695592ba5593656083f1154d5276b0e87ff08e60f7401f856f205e4efea4e93beac971b34a4e823cac93241c1be56478c6208dc70a56458c6208c4368563b82060434b1d8040ac87054c086831b03260142679caed19e62b7ab20c56f2c6615dab1fd0830d4e1c9c316931aac7b1ffc2b995cf0cd601c4b1dcfcf00a158e6a9982eaac6f1ffc1ee95a50d9a15dc13e90250635539e1f28abc9c1f383c27594e6a3431e943cb831b06260d2c8d0561f965258846354e0fa9f21fd4b0e880f1c1d) (q (ReplayFast.packedGroup 6 0x548cb84545f830a517cb85c0bd2e130c54a68cb47168245aca685707852213acb8184eb2a4d5c16277899cae0719ec3438470852338cc14884eb26915c064c596fd8f72258ab77c05300aa0144ae156839c6654ea988d311157145ae57183f115690a46719916b297213bc33e899d0c1a200c41284eb0cfa11b425695ad0cf2192427787a50f4201e4513968329525bc4b7785d30aea0e340ce865d05215a0e3d287970f42200cb4183a1033a159c32e8856adf31e943d096f8a46f582c57e516b89d65262880ce3329712d265a48ae5246e2a0277bc23b074138ce306880300f20aec77b91010966141499791f71c6644a2880cef709d6183415d880322d65bf4880847b0a061f943ec908305d21e9c8c281911339440630688031dee13ac8b582bb0a16025c880868729a62672880d16b0c1a3bdc401892309d65bf403c850b22025b9ab7fc7b11689440604b809f05764402b7ec2bb0c76192423587a70fb647e2b0bc2bb077253eaa37cae10dbe2b928b5cef70c1a200c8b5850328de248ca7c546f8c9211ac894516b8c1a200c4918ef709d601e4285916b28de585ca7c56c18f562b82b0bc09f057618ec324846b0cf219fc6b8928f23f247dc0208d8711560e646c682532c2d51be30688031dee13ac03c89230a16027c04b94f928de0aec401863b0c9211a42358f2523ee5b02a37c2bb100651bc15d846908d647dc02096c1873208bc4ce516b80f2183477b8803124613ac285916b29f151be350910188ca47dc0209101073145ae04b809f09d60aec401863b08d61e9c8fb804107323634119822f021e53ac2ea89af28de45ac0054ef78c1a200c03c96c10966333c66891f70cfa36340888ef6adf70bac07482e4adf3001c0e7953ead83183440189232d82531ab7bc00703b654fab78c10f0bae15c2b60c60d2de219ec40189232a4d5a0e1c682352d06428cb6056f5955a1ecc55e56f396b61ecc58956f18c1a200c4919554addf192431d96eeaa7f54fc00356ef8f2e383cb1495c2ad83177c003563d944e2672a32c72928c93bde32482bb1006119c8fb912907323634880866a8c1b18348c6960d2d821fd4b0e881f104a21643e987df0fc2225c44c889b2dde37e4239846f09d641d49df869f0d0e590409a963d098201042e096f1168e2a6c5668f0b1dee1ee44dc8b3714fa556457056f19dfe179c7e7942302b647fab77c60d2d821fd4b06961d103e1f7c4129097094e5bbc275964120e95bbeb06860d08e21a1cb76cb092dd71edc59956c1ac1a1834b6086872dcd5ba642f8af2adcf2bfcb72c7b115e95b8e0f08312adc32cf4b6fc7b116b55b761af953aadb758dc8ff56d980a6251ab6bc68729e95b5692f8c8705c95b4e3da8a90ada313acb2094551be25b3e02c95329b1f1ffcb3489c11b1d5b36b488b00ad8b1f841ac90e8a31b183403c87fb0f7a5b34b60867b0d0e420c2378471007a12cc275918d2c821e9c28586572d895b363fd860d1106313c40f88210966333c5cb82610c7641b2b65cb250f722a5ab64c6c10f4d5b163ef884ead835834a7a568d966659ae3dc8a9aac870ae41a695470f4e064466a560d9f061832362c7fb0aae215c99e87410d8a0ad413355bd95c6565e1f28ab4aab7526caad556985d60b941b280a2a31b1e942bb902f1af91db63de87fb111a4632306c60d0eda565c2cf8cd10cfa55a45a1548587aa5212ab4c59f2905556645f8f86a9ff1a3c66843b390e22d121d6c3ad07662a32a55c2bf13a1522e05c8fe6a90b1fec3e282b91ad213bc3c053718f5a29da3b6c60d26e2565c3fa881f104a521433c876d116254541e7846b2c1d1db630694850cfe19e49b8876d2b2e1fd440f88252d820e8c42c863b00f219bc45094ab09d611aca2a948b285a425c07b856f276a37c402c953320ea145ca7f8ad316962d4455d8f0b06fe1c74b4654ffaab21ebc7f9966aa95719fc33c83a30c9211b46fc94ab15a62d2c5ac8b51150a2ba438e829707d633c44dc88bf22a610b455d831d0f8e0ae418a954706264db4b1b54ab95862c043d68b0b15b62c3453b83eb0e3a50dc7c88cf0a90b2d0c30695970fea2094b6095bd08d65b123b6c60d26e2565c3fa88252d8218ec03c876d0cf219fca428a8516a252aca8a83cf08d65832a55cb5915a61fd441283a3103e2164574829729fe13aca1694ab157553fe56995ad2c861b4455d8225140d52163b6860d0cfe19e49b895970fea207c41296c10c7601e43379485116254541e7846b2c1552163fa88250746207c42c88a1290a13ac2359097276a50b43d78a9f151a2a3c5368a8b052e52ae8a98a07125208946028e150e363832a16c7c7285a1e9aa42ca232b5a11b4a4296432ad21b2401e84ad0012175c38d94ab0a2e53bcb3587ad29fe1f42b35c98d1332301445f8e0d14e22b445608aa707e250da3b6c60d26e2565c3fa88252d8218ec3b686912cd611ac57e87f5104a5b1684b96889def4154571476d8fea207c41296c107462164324863b0cde1aa44f5876d1dee385425395ad044a095c84b84eb1e4a04ac09a8c1f20ea1704b628ad316b22ba41f596c7ac924152b62c5170b823d1c4c68c050f5e2a94b61ca8d20aa2a3ab60c46908ce425cb074cf7959e2d345948ae5150233dc53147858f0a1182b5fc52314ad416e82d8ac2ad7b14c490656bb800e) (ReplayFast.packedGroup 6 0x4c44433886515bd4c46598887f15d94a2e8b58830a4a71aac3e19650a3e347dc1cc49c1906227046a89310853b08ac14e51a995760fc4574517d95c2325c5595133834a2a125b9cb731e3f0cac1978a729c6712f4262878c93832b9464b8ab68fb71ef4428465f953e1eec5864395aa062d121c5c87500150a4632f82910c1a200c71983950fb60e2c2b7857329d65a0c5db8df1071a534c1e3826100b654ec31d869513810e2e3ed83950cbe0a4430688031c6601e47de91850aee40bc084838b1e3e396440f88830fa61f7c3f08897113243548978ef929a6065c18983c70082030c8998471014e11fc34f80f129a144ce2328af6a25f18ec3d350f98f7a222c5194f1f8c1a200c148865f0fb60e547de8577071638cc87c94d329ea19ecaff49c1abee53123edc3950cbe0a4430688031c6601e441287db29d65a0c163934a8fb7200c7de9185205e1f6c2ee915f058e3c7c00347db90063ef42bb8109205e46144e090f9058e392c1cc822f046a066c00384c50ba63fd4a9d90d500821a54349846b2bee1e9c1588025014e030c3ec87db01e2116ca6850f99f7a461489749c18d1a54ea1cac65f052218344018079072a27045d5856f0ae64ebc5db810f071a098487c87bd10a2215c36090d4a1f3129caee84950c1a43e4318953f2d2d43e625395dd092a014c92991a91c2927061ca865f0c1a200c03c91f113820f241e3881f0082220c44c84a72b15270603c860d23e244cc1ca917d00f218348f88291138246148d495809383270403c860d23e2197c14888031c66129c26085691b8a0f74841936508f61a1c2858389026a43e43d349c180f218348f8865f0522200c719863b0cf61a4c4e095812b5a0e242538569074236fc9b282330fb243e409a8c34872b18344018e3300f238ac41283951756457a929c74f2b9a19ec841439580f218344018e2b072a45f69459708872b01e430688031c56197c148917d24a646142bb89790f7e18b436883950f4d494e401856921060e6c34395f8a2fb45f403c860d100638ac32f82911c6618ec33d89c11b1e15a41cd839d059208e40289214a2fb01e430688031c5644ce32f868d0c1a1a64841918522652f4eadd85d5290d197e92980790c1a2f4c32f91f1052238cc8be51f19006289c2b48ef6a2fb47c46e2918522f937163d188030ad23712715c2c71c55494e30688031c662094a5c438985920e240299252ae131dc44bc55f9859225e28f8d581094e47c2ac0c8030aee553e1c686d0a3e34d84a5c4ef7858e3bda3b8c5df0592044451f921a8cbf2f4c32f82910c1a200c03c8bab0ade15cc9d784a7092a08cc3b895812bf208cc087880317562edc13091f12a9e4b363188978a3e3043c40191f1128d1dc6b848bd30c1a200c14893af046615cc087856f092a197c03c86a32e160e6464192cd0ee2099ab85c80317562edc13089790c623c747908006ae1318345e9880305224ebc1198bab0cbe01e4b8495f9abf20e62b84cbd30c1a200c148856f092a15cc08793af046618ec70a8d410c922eac32f8bb728be25e2b7bc2af0f192f4e32f8bd31c6651f2b51c6df167d586e21c882caafb1cdc449961a97a7197cb56860d10060a4431d8bd3058e1e9c324865f1c6655f4a5c94a9104a0f1cb4185d30bae5bdc3e45683900615bc2b984a702120102abec60d10060a4431d8bd3058e1e9c71980792afa15bc41e881f297155f6b40810910060b1c2538041045e0e641e394b897a7197c148860d29d63ef4abe465f8c1a200c03c865f144605bc5e982c70476001cb2ac10f07412f4e32f862d052218344018e3300f22f4cb2a862d0f32196c4128e5f0d920f242538040acab45f440194af85921e9a5e9cbd32d054a2e03c965497a7197c31682910c1a01e45e982c71e3a196c6df4bd38522197c306816f100618b4ada928b0cf2288c7199101204e52a41e383c9275e01042eb846b243651a4509465f852218344018e330cbe2f4c341868508e2420c2379455230a00fc0e2917d058e18bcb5188250f4e0e34a5756a38cbe5a0ab1ec6df15e92fde44294f897a7197c148860d100638cc03c8bd328aa043c08896a317ee5c2434596252e1658f2720cd510e3a3902b86c4c50cd95c2e0e9862f058e200c2e980072a7e08d410882890cb61e9ab84c2c71006515408486ab08ca01041178399078e54eab51c7c32c9e17745fb862f000e1d147074bd38cbe0a4430688031c6611cc23883dd007e1a2c8c2902f0ade07145e98bf72d465c1e163953ead47200c2e9963da95253e2a9fc62f2a7e07740034bd38f861774b1e87a317a558f65fb862f2a7e1974707465f8c1a200c719865f28aa11ac0848041297257061e38824a8bf08bc0ce465f8cfa183440182910c7619e43248e332b5a46142bb902f0ade2f4c67f87a70cbe52e4412838d033a570267fc799058e5bba5e9d28f058e2f4a148c60d09d60a44b81945f07ba33fc51393aa99ff517c27584731c660a44238869f0d3211fc23d803d07ba5c0c27787a50f2e1834401807919fe5c1c72c881f0fc22264b5180a7030a03d4b854cff8522517c30688031c6633fca9d545f89d60a44277860d0d2656b4b1e87a1052213ac324906d007a5c0c34995ad0d2a1a3427787a50f2e18344018e3300f25c1c72c881f11061f7c3f08899014e0094a2f96a3ad46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12bd2c7ff2542124c36852a185764a8402057a38d3a2bdaad1d5a316855e8684b8822af330cfc673493992725e62bcfc10f21ee5d0278ec631058e3c72bcec2c917555e6e208840f201d5e665c284cd02ca17e29d8d32f27615e5e15d91f72f111bce379849309b611942ce84b8af2b01840318432af27001c4b15011800a4042a3bd7891cbe51dabc8d09710495e3e12e82aeaf131ffcbc44937926e1332bc6d57f144a1494516578987360e640849788af174ecc15c83fd18560e64bc4c23300815e1e3ff8b97275d5e1624984b8ae3b13ac296971ca4ff095493f55a3ab46538a862c7f50b3222748625783913a209abc0c14b024e0602bb1d1890a6a40aab4dc59523992f0e4b78bc2ab472d1cb4d87f52b462d0cbb096ad2d361fd43ff80790cde52e43548e6f0f52423cbb28b2f2ec653744c68c052c355dfe9ff8314aefb0d041a18a4caef7025c8c45779aef206ec5cb9026aef3098437b86290366425c24992d8aeef06ec5cb8824adf725bc3578af8ad372d0cb44969b00f25bec618870d2e56520abbac31d2ea63cb2bb9cab914de50dc55457718662293abb7c4eb0a0d5db62cf960aaed701642eb8dd0aed35d1c4d8576792e626d2b7dc7ad161213ac2cf88250a1e0b8c04b96fa901f1c042cc880eaecb14d45bc576394d214acb8a57618d2e2bdabafc0b7002d5d7628b8b5f16f23b32badc2b90ca60ba43ca862b2db55d6632386f923e55d4e04c82ec96f313ac5bc4c5b9dc65d4c0ed8c5aaeaf04b42bc5081ae824cbc8404dad9b5a2a42baaca93064a2ab2b95c4eb013e5caaba9c1931dc55d4619d8345149d5d3e27585952d7901e63228078ae9b4d94a06574b887220baba4c3bb04b20e62ba3c96f0d5d5036160940cae8b448424c5743a65e44828d4d1a916b15d069978ce2ae7f18acb6c573d882a5cee20b8946ae73244c8bb52358bba48d2b9bc7350f195cd61e38b96ae670f8c41757318822103c00352278592489ab97c92303762e5ab96d1f707355cae997850eae53014cb5d4bab82222eac87b839b0af24cbc1808139095216fab92c3bb1c96517a240c6210902187a3e9c9fb0fa606f2a26c35d2899403e002900eae431e941d0571f823616fa8e3c2c1238d0c062cb8300a6371254395931aae3b165428357158fa21ea4543834514d15beea7f8652acc7141c287809d0a8d463615d84eb001204445d58097231a16740dd9128ac1b43dc99755dd84c24cbaa7fc62b12f140fe01f903e8f030c3c3c0518d8af212a48fb912f9b1a0e7c13f823ea20309841f047d384c20e72306c62b002d0a4614884b300f25c5414891010b3e12cc23982912e3a01e433e918c80f30a44259860d00f211ca362c7d90fa64c2a03cc0792c1915567858fe088f30094b31429da12e5bea03cc6490c76183414884b320da0a7489788030c9218ec14880792bba2e5cb0183c729fe1a5c23c8e5f2b2a1e64362447980f20a44aee8b971746200c2aa97210ac211e25d1c8030f4a157c87b4479853a53fcaee912f100618342aa80790af2044423c8799058e215c02a856b80a61d2a23cc47905222e5c1e388030c761554259807917460e64263822b0ad50a76324863b0c1a0a44259906d05390e268fb82bb2ad10a7689788030c9218ec3068555052212cc03c95dd172e16942cc83c71f7622c414e846d08f20e242dc971f0ad7200c4f6856aae3f131c2ae85612e41577630695548ad715ac087971300a153fe306918d99a20a42309c61308bd44be30694ff05211836aee918d052212cc30695dd0ff65c92306d5dd0ff65c7c3de84eb0d2644bc30682c72e4f0b244ce55ddabba200c30655dd8c1a0a4425995dd2e4b167c997850500f247c4a9d55ddae3e0a442ca95dd265e14142d084ff09d6155425980790c76192434a8693004a13a43068389100657dcb908561021e32c4b92829d030a03bca6857258b72131c4a355ddabba5c7a8f8d129057609548f85723839e597a1c4c8032b2a08cc2b084952e2643dc1c4839cae4315e4b8990f705924142b8fc2912e3b167c880571b8b3e52e2b8cc7bb152d5c5ea868cbf29c95c5633d9714ac2b2d4cafcc7b1166d566eacd8b52a2ff4d941ce4555852212cc2aa8473052212cc8bf85550c7619248364555ac2a45fc14884b30aaa57e4b8ac68708dd57e6b0a8291265e01e42ad8559231a57e487b455585224cbc03c917f0f7a156c2ac85550cf644bc30695f9ae2657e26eacdd515261edc54c4cbf913632fab0ac29109665c5423997172e2a58541485715a2fe0a4425986932e2a11b4b8bc2910ab6156403c932f0c1a5c4c87b82c91df15c568bf8693052212cc2ca846cabbb0a4425995dcaaf3218cabc5601abfa2c9c43f91b590f62b9a5dac3c7176945fe148855b0ab2155425980790c1a47b48bf961d172e167c8979713059246d28bfc4b30ab647b42ac855522fe11cc236912f0cfa58028bfc55b0ab24cbcb8990f7059245fca7c5713858e08bc1d057118a6e4832b87c35f05c949863e09260ae1713143a6570985761e9a14ed365053a0102b4bd5f116b62cc443c8aeca4d746bc93556518a3a295aac5c7ff2cd154fe3cf834905cd53168b79638a6df1f0c9b74cfb955a33ec52c4ea59d4a2b2a816c7c720594fee45d8b5916a221ac57448bb91764fea9a5d31116b22ba44368b2ca623) (ReplayFast.packedGroup 6 0x60b4b1c87950f3220fcc32881902560f5484b8653056e123c0d981e704860a24b2c5865904a30c43239868b0934624b958c3118722092b1cc7fb183e03dc7648b6f2c06215c1f192a7083a54ccc24933f8cde1e9c31e9639267e0e8c3e8898f1332246c45f837f30d560b660f80792ec6582ac0dcc31104a194c13083d8abcb54a46da8c1f2b462fdcbb68ec917261fec2b7960300f21f14c169865271e57943d38639104a45bc002848f212e582aaf2cd7d2bca606ac35cad114e250dc5605761ab4654a45fb976d1d925d845c9586982520baac2ccba714c560fe594816d14c5608e0dc85629b6b2fdca94976d2b463b245c9960300f21fec5cb870d2ec236d4b4483d50376194c3ca87a30c5660fc42b82eb06ea616404780509b6b2e5c38685a50b46580c3fd87c5305a61946d89813056a206cc1195e51b694e3e2cf98249d931fec443859930be6134764879709de34dc428916f271e3652764c599110e25025c9cec917254e3e26185708ad713bcab5856a981f1e5cc32938f002e0064607538f86921e943d081ab03a24e3a5c9cbf72eda2e4cc2695a30ff661a4ae79482b0d354a42cf947e97272fdc35086a32eda54a4ad187fb0cde51fc3d5947b0b3e573cbe48acb14be61a4c168ee127362b8455987d1015e0f945c9586991120d6c9c4884cb0cf381c41254a780b2529ac32c7c5083250fac16c7c5083650fabb6d52917ee60b435186f70c52568c3fd80790ca65de4bb6986389d6582abb6d52917ee60b435186f70c52568c3fd80790ca65de44fd86d109265db4c29d027183e6106130812b008160b6a9495a30ff660b403c86f70c52610432981b92c1560b6a9498532b4512062cc848130be1cfc3a0982d0ae2618635b8d26b0bf166444391411281614e3fd947f28f613ac2cf98532b9e4b4460f810d00a220ec77d5763aec65dbac2ed1e51559616e4448fb0b0b3576c20e5857972e206cc2ac1b52d1d614e275859f183e573c2b7810309262e3cb1d58518db21abac27c4ef0f4a130cab5857103665312c26c05900ae1d2ac25c26505d5612615e82bf00a5610e2ca9826a38b22548e2459b9fc61adc2cd9842b08f15e4b2296569d331fec39f8e98b08b0c04962856eb087040c2b8584189d661049979741231215bc249866ab08306dc7e2583f8f4618f4172583d8b424cbc7f18fc504aa3852c1dc49513fd60e63e293cf10ad608e7e286533046099a284c595182658ac240814b0a11603e3e28851050e603a761c4951d8560de56583ab15c160d647a825707bd60ce0a7815901e544de0028007226e258ac18c35b03560bb2aabc35b2aad519e2499466b05f102c2068d6aab9f573cc12450989d61654609852d2a661422bcec03d096e353ab4ec7370816214a98dc7fb082e0144863c4ef2f394016314931a81671fec31487290dde401405986cb2c8e5a74863957d047960b60a581272c3160ae2ca8c13231218840a59532ad5b06ec997966297ef5ab45fb5829895215e286cc57321b215e2b1cc7a10c7a58e42b9582799c646240aa9532b04b338ca999188b04718ac122581d8c52552c3658a0b0ca55d5e3fd8495303a5d5c5c657d3892a5f4ac04c6f13011608613f93310aae368ac0fc8850e521bc4c048db0b03b37b498d53bb8582104c3e293bb263158362ad960cb03700f424c53cb8f8a4f2ac0cc7b115fd605e5708b251566603452f57bd95d62cbc55e980d14d11d962cc876497ef568c3fd8bf729f25ef4a3f581597621f1402c805b0e6a10744294d2db02605546965813ac3234b23b2c7650f2e25023b2cdb10eca34a2c08c419109d603e20d8d6a97ef2fdcad1580d82da364ac05c17d0c414b5e20a8f1d00a536ae3e28daa816702cc2ee84e0a00b00f401f92d681671ca43fd884d10a61e54059931b200960263fd9809172e34a2c04c03b0e521e5497e82571a555cae01d972ab00f1e641735269804249a2a32c2eb01320dd296bc7fb28ca4b5c0205805881a177c4295803882e53c400289e6a5af1e5424992d6b003177c4a353418ff621149a08578afff019c7ae57fd8b3e13ac3fa8823103e0f1484b84b5095659048c457fb93665fe64898d18afef2e3c2d287f52feb276c41157f38a5614a458257f19e2a139425f86c8afdf08cc91357ed844a2f2abf5c5350a0d5fa61f99064afcf098412e8218afcb124c9b057e3813642b2bf0c6ff13760a6c97e86d109861d3abefc96f24055f761ad83cf0b462e5c0da82a72f6a544417282bd03d60a0c13e845b102e099a4c9c10913264a82a4ac35b079e167c5cb85a5036a5252bedc2bd22615f6635f819cafaf0f8c51757d589ca1212968c7f525a24b3abe9c9ff24255f46982932eaf9f08ec0ce57cd825e04c417350218f1a408436657cb913e209c231817918e15f2629a920caf8f208c3bc8824a8bf0b1ca2f57c5858e0e7a7e4c15d1f915f0e13f839a9a9f15bc6a78574af8308ac1cc57bf8fea5ef62cf8cc31b46207c6388dc3025651548c457bb8e120f4441357b9a6ca0ffc22f57b78012028abdac35b036a0862a57c8c1295d5ece1e382332b2a1e8c1cf57b180ca01842fe5275858649d2bd7c2c107fa5eb69b29788af570ab41ad88a92766116abd4c3c1036a0aec17257a780aa12620d4c1a90462099a9d8c36702fe118a909c7ff27612eae1648bab2426)) (q (ReplayFast.packedGroup 6 0x37cc1b4836b086e12fc0108543104658742434509aa4e2e6444187f50fb60a1c3de92350a12549c4f5988504861ef44418b990fea1f6c143841d02aa639c3d098eb9baa63a63fa96390e023292c73c7f5246a607c4a085790b461262c72cb0510be2c4ac71d1f50372088c10f82a103d563863da8b5ab1bf12ac32658dd8ffe18a46b451f5836647d2c6dcbe9194d6366259864cb1af001c00285391339634e29e98d2b1ab14f41b287eea49b1f0429e924ca08b56b482258d386da1fbac68d8ad0652293ac67c90313116336ad698cbacd2632650586d0b18f0db43f458c5960a2b6c5898a9314b20fac52598c39f2231aac60c36520e14a663de9299109962fea538856b17b053c0c358bb9a162972c5cc36d20e162d689e8aad15b6296419498b4b16f055486c58b5960a2b6c5568a5918c7318cc59cc511a153dfe453853d1efd62c63e0834d0fd1342e1948d0ab15f0f7424153258f221e3c37a87508c2f0ab4110822303164c940e1846304c6185ac56c31f06462952c55c88f0f7a1fa2c54c53f15ed6106c5382e705d2321cc20512784c20102670c2b909de449cbd18ce0b14f01c409480a2b14b0db43f658a3896e12bc3c8588189b6121abadc3cd026e601a121c24331021fd4bad84eb189e167c3ef850b19c6141c0948291171e5b42c50c7f5110658e47dd87db1732207c37b8c31056e365409590a2b13f560c7d2589d8f762c22c4dc88317321fd440f86b70ae1611ec2387a10da16266593888115c5625e5478881152d625656587b91519624e54c86d71539624654c8a6d1c222a3a94cc7db08360a1c39f92991a7a0014a34588f89de0adc2bc58898fea220c3ed881f1c0e6222c46c7f50b462e5c84b988384c620822bac12b026237442ba84bb0c415d6e1218f832dd95a6657787bb1521560e3fa8fbb2c72425a92dc69500f21fd43e0834d0572620c2779583057206cc92d93d32eb63f4e04c8c309a9f34dc2cc87f51fa62f445dc84b12d32353abeecb13160a21b456d579d8fea22642cc8d37103e425c25584b12d325e72a4ac363310a1fd465f889b18f25254bee9389172e328c0739304b1171fd4bc29790b11354dc6a75887b10a1fd465f889b06be3f4c1e78c7927122e5c9d4987f84c64c14c3f82e4b09f2264c274c5ba5964b44c4287f5057260143d084ef18b644c437e8b8f103247cc173818b0132449ac42c7f5112e515c5cb937ca6f74dec4115881b10253d2c41c695069a18e46b458819f06090ac3fc073014549161f19244b0fb0c8419c8a5093f327e48bb587b9fce0014a915879800a258a677c93f09e927be4f7822d137633bab2ec0592cb959966029664b0ef12dc38c58758c561792c39c05100aa014cc0957e7857a3bac3d381972fcd61c63de87db109a529c6ca4dcd86be3732beac0552fa95996b328b3c8c7318f431c975ab0df13ac2ca986d8a5e141aac2c0072b0961ae15e925ab0d358dc66a586384b60974175584f8a72317286ec41b1a823f9c5ef4c5b85721f043ff8c5b17be43740ac9843aa96108ac17c7b3161960b6582887516195e4e0029792a2e302741b2853722e160ae6ab82f6b00b1f04a51478591461a6434d802506d605fc29e80f30c4648440ac8784af47062c00c54a3869a3bec15c96db2c851d96a518ac48a13106c4a344818d322bda121d5a30ff6090c42c87650a12607cb2c859909021a84bbac6f7103d5966c0f965916a22cb4440985b15d15966c0f968b30b646d29f6c40d27d9580612d826108bd276642c885322ca5a74c02982f000e00144ec8871201d1d9612188592b461424b2c87651d925804351576d89d6167c4a056598a12090cad196590d3a2d0c7649761968221ec593568b90fa21fc59551b5a36a2b7ab2cc50904862164ad187651d921a84b00cdf32c0158e638585a3103d1d965a195a304862164284876513d65796593876f90fe2b8a284c24310b2568c3fd8b432aaa1dbc28483b28edf5554ad1824316865794b1c88590d4e01e41d987fb2cb21dbcc1543b387662c9ab2cc7fb3086214ab1cd7a32bcb2d0c1218b4110de2d12979c3211541386e2b792f30af136d61d58d551c36202a607c0af065a0bd2121c243168515765cb855d0dfe59125c9d657183d25b64b6897c8ad7102c206900e84872fdcad195292eda3b245c9807904861e84607984d0ad649a45cb8db5309e06ccb14874aa4d31c340d88652981f090c27587a50f2e1e84a9495a317ee5db47648b932c0601e43fd914110ae36d499f8c0f0d525794618864710326194175857101323c5493455e589de1e943cb87a1104a194c0d982dd2ade550c00b91ff0839303e3d09141267e1fec3cb885709de1e94b018c0f0372529c329870b103261946e8533f972e205c0dd86529b6b618c121d5292b462fdcbb68ec91726580c03c87fb0cde090c38d984d271e5d84af28941183e15bc421883b098635046da8b5f267e2094c3286d51862191c15c97750fa2263c4b786af167d4cfea9980f72d1604ac812831b159a4cfc3d6913cabcb2fdcad187fb2a525db47648b9300f2090cc26938f172e168c386960b03760f5432987a305d60adca9985789b6b568c3fd952917ee5db47648b9300f2090cc26938f2c150ade2618498848754a4ad18bf72eda3b245c9960300f21fec6da8941183e15bcbb086a92bca) (q (ReplayFast.packedGroup 6 0x112622491a2a1671fdc859455586f21552b75c42931a15a7644f97baad17224cb4e52698c5649a2b42c5d530bd58e62cf976ea36b5a2c8da56298fea58e2407c7f5101d489e401922698231fd46084e2b900238aa77bc8011ded2d9e1668b66aaef1e84b14551b868e55da91dc7c7247551463fa9450a7a70af49e9539f8f824e7a491c7f712454a662828cd0a3871f0c8e14be18c4e2f8284ac8a1212900be132802e9ab70d9c6ad51e980c2018c21a4fe98dee3fa283cc5c902ca17da802c41b302522b6380881e853b1bbc80241a98486549c94c829d115a06a262dcaf315b22a445258a56915b4b2c3fa88990b325e7469b881f128237e45c78797025604c43f385710c4214e424a84e2835306a457b45098c521bdc32698cd0c9d06a614e92990a12549c3fa824303524b444f78c5b06ca14fca8d87ed172e206c40b87950f32601c172808f04aa06bc70a80531159316ea93829d035247a428492cb2532316c566949729ca1554c5d94bc9a9f2ad44d98c952d09316e1219527053a27bc96885090fea0d3415c8ce118b6615c60f856f314e124c84b82e6835347a42849527053a4b2c94c94e50486375431486f70c9e353c0d4865f13f6385438d803320f1353e9658d4ea3d314245a349ef8fea18a437b97790c9d06a61b6853f0fda1e543cb81a90dee19343278467036e2e5cc2941a986da14fc3f687c10f2a007c72b92cb0fea546c2d185a5172e206c40b97e103525fc44f7848d07ba1b4214ed1e904860a743e08359180762a43f6490787d633c4483959c853b14248f48c032a4e0a7444c889b10b24a641218fa506ca2d1c21c8acd16122c9c5718b412d22536459f8ab51c1a14644d989b1136e325448d89611c42162489d80b12dd647d49d58c1f01ee0dfc1c083a704523ebac57c7a1179d626e36a8e192f21546e29f87ed0f2e15bc78a98aea3d3626c6019527053a226494c824331ce47a4a8d8acca3d31f043fa834d19c21fb460f856f1ad2629c78a95470372190c8f4551b853a2164a93889b113263a428498c52a360facc77c7bb151d63a6c7387c10a12626c6019527048644441a682b919c247d460f98a7135e551c03b81b923fd639ea93829d11324a6428498e731d22b5ac73c5092532549c14e889910b2226c2aa8b47297a26cc64a8f791226627c4dc88bf3136300c12198e731e2226444d8aa9156229449c08a6f31de2aaac78cc951226226444d8a611a1602bc7108adeb1df06e41b198ef1cdb20647369096b1df0b9417687a531d7629c60f58e78aaa2d1ca8dd51b29793de6a4b8a6529ae3de2c4dcdd51806549c3fa989b0f820d3415c8ce1183e1e9cc53863303220ba2c4dd527053a226428492993136639cc74d49715922b445298aa7159e171c71b8748b1cf4a642849527053a226cc4d84391132525c42c8e0d317726cc64a94d931435a1455a589f95b629646858aacb1372cf4c44c7b7162561c6a90882502560f62a90c4ab0e25300ea93829d04862e5c40d88171f4a54841b296ed0376300c327554d81b247faa90cfa5053a549c40b881b172e168c44c92990fea090ca9081bb0c9e19543d087a3293e0b94175846d00421f8cc5385791e2a122aa90cfa5053a549c94c8509103616942bd8899113621643fa8b472a9a2b3421c94972a4155363e0834d057233843d382e71182028aa90ce0d136e25844d98c951226548456f98bb156154862e385f714c205b46b28aa8a0f355342aa8e0d2a4226e214ec5092532549c1218575053a2fe4c588f531a9f5394c388acc8aeb1fd42cc979d1a6e207c1328d4f1bf215d41ec429daa4e0a74c4f9078aa37546c4dc5079aa4e090c4a087970fce1fa43fa881f1046099494c8713096a12c483c8df906ca0d8c8f4507986d60da48f4429d8a124a64a9387f50486168c2d28b97053a30447dd9583186253941308ca50caa1e543f38cd10a7e41e4c38ce5d31890a76a9385a3048661c46ea8365194262343f78799053961c6a9385a3253214241218dd5311a425cc38988729a161c61b1949f0f321fa294cd5270486225cc4292991baa18a4c745299aa4e27acc4288970fea4a642cc8d37103e37e463881310256188426b8dd0a533549cc42889704864a64c4498710a7e1f9c3ca98eab11327ac44b87f5103e25044118c710e0e1e5c09587e90ae237441b682b700b612ec9fc58718fea168c2d28b9718e2208412e98478f223a4c2705299aa4e225c3fa824325323eec38098e9103e1e545cb87e704ba09842a1879108ee376a94cd8851ba941e65628ac915822b5c5299147154d403654b8a8f10da2a92284d5270fea090c3de88830fd2142480692d106be0d34c38500daa4e220c3fa98472532549c44187f50fb62e64c2387bd04861fa49d183571ea632e43f385091d9236542a184bf0986121cc448fbb2c7262841d1881d194a197c3d0857901ee5534c4c88830fea1f6c1f190790f762a5c5278a8f14da4e04806892ab1132e642618ccf311141e65cc88830fea1f6c6ca84c307c62c1456d899b1526296481e8fbb2c726284495881d12363294ace87a120f1611ea93824311062e643fa87db050e639c965841d02aa626c2d185a5172e3ee45c78257308e1b046528dd4b12f625c54f58eda07a31443a358e7aa4e090c3de88830fce14243f487f50fb62e6476498711b2a) (ReplayFast.packedGroup 6 0x490615d83c530ee5e2c72f801900a6014400b9240b0ef2e5c49186fd13252eee38c98771775653e3818e18b29b00f4ca643898c9e194425a8389329b00ec38a594b8c520aec0d997ceb293162c6cd5947807606ec5ca525b96121f2c0d48fa524b65492c97c365325d651634a8363262564be15d91f723f20b9c0dd8099008139563498e54ae5f0d9472a54fd8df24a8292dc2bb1006560c1e2992f3282496cca188170b4616945cb972f2ad247e42778111244e1f844f8822b29fa1952ca1c3c51006248c618870b0e1a042495089f121e608d4212815d00b2374292dd941078a0aec401834d24b647d4172972f186204248795941900618a437b972f327f194c148864e8ac315841ce593d9f2e00cca4b4c9b947e09bcc9289468bdf15ec2168433074617bc64d882499d301347f391bf238e33a2c9dc3af20c94d06369956b26810fb687b823e851f0fb41478432b2731f041608312b26f2c040198abeb26b177cc99c41710a15fa61fa97e8b2631d6c4d68434b25f220cc96cfbb2c524d822c6c58d02d305a42fb592b8a7e35826a4c7c105823522c94c8c12085649e147875aae6b200c40f973510414b5e20b9924947f4b5c1648111147d64960878ef7324561e620a94f1082e61e2c91c5df2635648620a84170ea9647e29f98a58d3e6292c01c4153005647681f9876b23712543958bcd00a964661648e6521ee38240404de38f820b0418a8de30635645e18a831b06ae0792c8ac831105a0f8c38d8f1c9c6b1a6471a59139006015c08785730af212a475685bf073e04dc5d5849904760142c88c5390d261fbaa4ad495298d643e29e9210aa4f2a6cb769527321b2264ac1590b8d2a43c2c84c539140106a60d48b42a9571a5c8fa94ab2625617e44987fb321248d46e9856b30bd64263fd889310a248d42b545f5899217d2bbbc7010fea193c97c9776b20f06e48fa9902b20b1bdcbbc89ef00f2194ac81c223043e09dc0f558ff82da0ca4685890f1b25621e3fd888528ae2e5c9bdd37b1a5141263149048835362740d48b0915365494a4acc1125965254c4341a983521704c4e8b2716122b345718a9b0a32640c5a09899320a53a45a38df707d641544d989b71372244c64a8961117e38842c4913b015623fc55a80b10f6e2cccc7f8a7f064e454c17883a703923ebac82cb09164e2a6c5718acd035217043de87fb0bba177c4a3990508324984142884f11065492c82c7bd0a322a6c55a98fb0f6629845a288833152328ac81ca9b16126214a9259019366325471058ff86c606a4a748f83037247d40f5821b22b60acc172825f0f4643c2729c3631ca563f652f8ab331f735946bf8d0ab1bb6374c0258f98f7a1064c5d5821b042000abbac7ff0b322264bba58f786d21a7c3f758f5967a1bdc5a758f3820e04eac78ca1b0fcd43ee29c90fa8c2f0da430b89ccb1d335fc3a34e95914a0da41568e950bce057471858e78dee3fa45058e149bd71e3c6f58788b07b1f04c1e4d978816365ac68c36b0a7e4662c66ca6b1aca2afac63c35308125ae2c62c7bd081662eac24c005309162ee445985f8e6e213ac2bc36d1c49612600389e6b07b1a7c903583b912e1a6cc634e3d92c238f2c0ac4b109c95fbe83285faae4b2b6c43c8b04ad8b1fd44fa4c7589b631d29dfc4eb277d264e3ff89929757200c5d54cf3abe233ca92cc6d724b159e60869678ac871f94b62534d8f82590a7e3c009269918ee44c8fc68c7318ec31c5517a67e5c9267fc2c919fd4f362cf9516a60721ec9e6481d82ba2072409c8131cb14b2634792c8a5f31a3c97c43cd879a4c0a2c4c8690b11415e4359056af671bfcbd957e39006431aad2c2bf2b4934ee3e38d3a9b571fe46d552cf8fe64b3a615c3c318553cdea288f3699af2274a2b8dfb26f927d645089f519ae2f42a42c7390ff21ef4446884d0c5a1764427815d009e3fd29dfd3bf0a0d36d601d94848c2f22a430b429d90ee36d2059c29d0165264e4c98040ad5b13acb5649c1905227025d5c111175533ce4148cf293f30c7c4fc57d5802a5f52ab1c85f2ac559e674c9678ad8b0d4cb62534da69a0462a54c7f729514c663e293189a471ff46914fc78a5e3f1abb1c59f2ec518e631386388f0b1e147bf57258fea61223c0c2b90f0133fe3d18cfea25f0aec8975635858e5c92a8bd6352c71509e3179516a6bb08ec9ae481d80ae509a409c81d10254c7e01f931ea60700ec98145898a3216228f3c35323cd43ce15d90f2af671fccbd9459b8bae166a9ddc7fd27755f86314983caeaf1774bab533fa67e560ab06c8853029437614390dc8ab31564b0657798ffe5de28f8c03f23e1569601e95a4ada31414b68556f82ba55ba927c7a1249d4e6640e9398a75f20049d752c58ffe4b12956c85f25592dfe2be8b7ea45322a491457bb8d064aaa869c7f521a5347e1bc8d1e9f3f3cdc7cf57b58a625f8abcec7ff30754b5e3a092d6a38b176c8e2578b90025fba2aec7f30ab95dbe15397b48ee31dc46c2559590025652b71c7c72dc54a8640192a0a46b1fec91a557390025e2a5dac7f7176925463848950a9b71fecab9521ba43636129e8c2bd29b549ee276927a9b471fcc6d14d3b8c5e34ea98bc7c527a14ade31392b6a5fb12dc98b52c18c564b02970c4eb25c14afe3e192bea3471fcc97e50e389be438a615c2b91855)))) (q (q (ReplayFast.packedGroup 6 0x549c3df8bb71b0a4b041c4880309ce681c3d284712dde68343a697212ca655dc2b69987145e65f2d06c8030f7e3fd470781932ca9681ea9387bf34094b061c495270d124b04d0387a10c5e18b4d0585a32c3a13944f68015090d682e4018d850ade53ac00a8f15090d681ea9388030f7e681cd04cb9717461e9c67f996f8b464d845cb85a510062e3c119996eb40f549c3df8d85176e26fcb7758efb1de2b6ad02c8032a9f33fc3d34bb790062edc3d294770dfa124c412954f0ae12ede40187a72f0e2edc37f8824b3fb0d5c75852c1aa4e4b0431699bb13da168c6c259bb8c5e2672960d5270d12200c3df92c1172e2e8c3d382c72df30b24cfc52c19b0a1582306c6691a82198a2b0c6890f7e26fccfc4389aa4e19ec31387bf0ac222bcbf187e90c1a016c33499ff25823f5402a8663137e077c0c5873b07120dba960d5270cf61efc3f48bf11006150ca22836530ae3d4c75692168c1b549c33d87bf0ac222bc3f497e30c4e5be47ea92c10c1a0dbcd01979733fa119ccdd5a038cf6189c3df838903665bbacfed79708ce1be466e97848c1b19ec313860d1b72015cce6874ca583158445795270f7e5f8cb7c867b0c4e394c960903f1d5a67f4ce0864f035a5bbacfed7e3339a38ac029996ca583549c33d862710061efc96098df021e65b40eb8668a5835f8cce6996d2582014ab7cd5270cf61efcab8c62733fa2f3a2b0d5270cf6189c40187bf0ac2016c33499ff3406423425f95712df24bfc6c2846700aa4d8472555718c4e66040e99570b407016c31390452df25112cffc4c30cc55be640185a3172e4d845d195b5242d51164018d850ade5e8cc5750458c4e200ca2299812ad6361460f856f0212125482899d28ac3549c33d86270f7e4114b7c99ff32821582cffc67b0c4e1efccfd8b97174633fc9c859fb9006637c0848c310c9a67ec412456190065fdc37b8fe933fe206c4fd85610da15be63138803330267fcc6f810f0212570c61896f90c9a4abca7559ff8dee409c32699fb88ce4d82822d5270cf6189c40187bf33f6680ccff99412089680ea93867b0c4e168c5cb9a0188da673acffc62710063614c6f81091862193ccfed7a30cd1637e2b88dd1094e637a822c6f71fd2411432659fbaa4e19ec31387bf288a66046c299f9803219a25eac36517a967de2bc8111072267943d35803882e105450987bb3005675e73d99d6b3eb0c6c0ed8018b3af3f9cceb58d391461a6cc694e7b86ae39eacf9c03f0b2e4ebaa93d25b313a549acf8d8a7073d67be453853931ee3dfc9f24c7d900631f2cf6c259244d67ae5b18b5b16762d4c5758a8724b22d32cefc80333be5f0ab7cc05700b6550c0d696f8b2b7656cbe159e98c56014acf3caa91ab22952960c2c725823c72cf2c62b00a9678eca69978b32f175cce655258f82665a63ec2c918f9115645182ab060218842b784552a49185e451869b0c2e634c01159e18576200c6c683990212044493f9568b3bf489c1638052b3bb17fc1d059db84c6070acecd16905ea02bc52a57219006594cb908572a3db1e5c40191ed0ae564e626e860f2ed5594e6c2823500a518363e088032fc6183405e9652ac270da4b09590f86d605fcc8757278f4e4abcb934609914e42e41fe83530c121184c9c82772d71675e16087c106ae35240278314b3ab2264bfb59d3b39e19342558040b3a3016c24c542586024eba306d2af058257dc3069424b39f1944131864cb39b043cbf18ef700a1672e0dd82eaae6b0db475d56f1900622642cc8d372e6a019c1e4936109622ee4310861b2de214f40c059c988062142ce3c03d00761c62ce2ca3911ad670e51888d6b38312dc38a59bf86d2229434d87e8b37b07ac11059bb896e1932409c89b1026019acdcc4232d7166de3d1831aa55f18ac95757c3af860e7acdac7910f0e09ec15759b3a43e20c2cd8c897335f5cd48ea99ad8b4a31c2cd5c6df153940e61639038b353225c90459a78b162baacd2cabd0f6a2a2a3bac7750441668e2458489095a1392b53c2f31efa5a9acd0d7191609667e56d8a5906522ab2ccec69506c6641accdcbdf009e23facccc04d27c5665e1ab9134b32b04dc054599386ae3892919c6d5103248ca73dc2c1081e39eacc8c9b51b5e2cfccc7cb4114fe663636b8e10b3170c7c1938a6cb3131ee45455987904a12e49b05893b1262a7acc2c31f05e5660e5598ab70dae2ae2cadc135015145ae8b5995ab30316945cb8c311ced65fe13081c4b2fb098c0e2597b84f60882cbcc26507c165de1328bbaafef5fdcb9a597590364d842499184b2e7005c00c8316b2df1584aca55258f2e1fa2a4ad27f07313ade75b927ea4b765bc92d9525292965c6201888f077e019c2d193c1a782204acb7cdd52a4b2c24a92925ab2db35ac3d99848b2d71254ab58576b2d30dac2a1552598225492cb3c36b20e1527e0dc949eb26b200cc9a59658f7a222c6f34b4995ca60fc5a4582fb05e2d4acb1c7b31675623615d8803078a220c41088231c0e2e5cc468259244e55a2cb0c0090b4a2e5c0d79568a4b7496cb76595f95b62c1c5868b131616496453b595d964a2cac594925914f5656e21c8834b2b35a5c4165957882202ec47f5955811e02d4040595395da05b45355925b24a648c4a35925947e001ca789924b2a30d8c34f93e2b0ef49fc0df8261244d) (ReplayFast.packedGroup 6 0x685ca9387bf014e1a041c799b1100618340878389058e1a043df86690316064c1cf83c3172a531a1c4c38f0712029ccd882c72a4e1efc340860d0802043cd1188031d5a5c7c1cf4c4b98962c42756cead1ba23aae01e8eaab447029ca939a1d8d021efc7da4c4b8a322cba1c7d527014e1a043df865f342e029ccd883892a4e1efc340860d0802312c1648050814f200ca9380a700b60e3c3d0862f0c5a01540888d850af212a4d0e9a21a07e16fe2df823f0272489ad0ec0a710060e3c3d095270c5e015408885790986189c6c284a90c5a1e8c02d805907122e5c9b0922712ae095472c842532264b8e344865925c63752c89c66705fe0b946ea43bb8dae2a0a1c7d527071e0eecc898f1b2a4e1efc334818b1d7a11d2d0dc36b147560a624a9828b2bf0b1c40194d32a4d647638e92fab2270eec1c780a700b601641c495270f7e10940ef98ef9e3619a2c14c73b17990eee1c782c72a4e1efc9c883bb176e157c86343bb87120e3ca9387bf058e4e441dd80a700b601641f1842503be19a4344867b0d0e5394caf961d8f6e2bd2abbd0c70ae14d762618d3aa18f0b1c40185a3172e4d84664c22f073d0e3e053805b0712549c3df838f07fa3324261958733fd3326053956b100632021c7c389014e200cab5805b00b257dc21240a79006549c053838f0f4218b46649577022227b6c1489ec871f029ca93838f1e3719eca63438f87120e3c16380a72a4e1efc306840118963c6cd094fa995da3ea45444f1baa4e1efc306810f08025cc416383e3100608ec1cf8f1b2a6e00bc3684f1b874622bca9387bf0fd20c7424991f71e364d7438d950d0f7e19a44df81c73436543441789b312260bc4cd24f1b8f7e1fa400495711faa26fc1b74c4b9006549cd029912871f0e24a9387bf071e10041ff860d1896570a1c7d5270f7e0e3c6258f1b09de5bba78dd527071e312c3df8f1b02225bba78dc803071e4364625cc4b09de01448634c4baa4e1a1c3df8c4b021e0444b0e4c4baa4e1a1c33d80a70712200c3df85790ae612a4c8e85bf2a9604dc5d580512c390e3e05395270f7e0e3c306465f89de67e21c7c10f00a213bca938803340a1efc2b985791d5a12a42df99f9026e0b24be18baa814f549c1c78687014e18b4abb99bb0b4627b21c7d527014e189c316862f2aee168c66784e513da005424399ba814f0e241f188032a4e1efca08838f058e5cc4a6983bb343e6874344867b0d0e00947078ff50802043c0ac814f038e064ca72839f32be0f241e29361014e168c2b88bb90fbe03bc57c98ef0cbe3b9c78d8c4ab43f0a1c3a65a1daa4e1efc1c4838f058e200ca6983bb3425686e5aa8aed154a2afcb908a88b4331c7436b92fb8d5e5d9c41743bb858e200c97d855d047620941cf8109171d0e3e3df941107760e3c3d29543002e5bbc00c805125965fdc21287e1062d0e3e3df941110064e44afb8391183e1694b77838f2596468c028919ea82313bc164939087130e24cd897e32a4e1a043df9a112822685e3988662b42b2c1456d8d4d1559684631786272bb15046a93868110061efca0882c719b2001c0879a0f87425c7e0c98668a82366c4bf195270d020eee3df99f88713200ca938389288a5f8c66483bb28225c7ca635a09a1aa116ab8fc05b207e1efc33d866933c26704327864d031612cc11f971eb3c31cec7bb4cc9aa4e1e84317862719915046a938389288a6784a0894c6b40f549c3df9a12b40b0aec5e354118f7e5042cf0d52707125114bf19a0ea88b204c746c89b185d0eee1c495270f7e3614abb83bb1d1a5bbca228bb7298d65be3348e4b26ca12e425f8662a88b200c6c295270f7e19ec33499ff2f46392ca22865108ce4d92abbcd852a4e1e84317862d340e66ec3449a0a8777549c3df83bb342a0e245db83bb32de1c3c6c284e72aed65bea9387bf0776504633d9a1287770eec1c48bb71b0a549cce69a09218f549c3df95431cc2431ca0843bb9b0a200ca9387bf077633fca6996ee8777200c2b9810f07123614a9387bf275e0eec71580191cc2014c33490c7ab9a58725dbc89b00cd0e264019527176e0e243d1862f00aa04448638d8521ee2e5ab90c29713f10e265db83892e42531ca93996f10061efcd028b96b2df288ccb7991cae435c841c494c6ae4336145db80550712549c4df9721078a6782b90c3891ba93c6e38e8ad915ea65f4cc44e8d9b0a1cec78e8054976f0e244019527176e5f8cb9087a10c5e3326cdd8e8d1e3600546645721976e549c3df97210d0e684cbf199cd28215c865db97212fc66844a9388030f7e33fcb7787a7341a157c5de874cb4235f8ca9387bf339a5872b90cbb72a4e1efcd089721342b1a1cd09c6690cc60a143a6572189ce2edc1c49a110e1e5f8cabbc8032a4e1efc67f96ef08e21e9cd06874d2e42594cabb81090ada0e6425c9126b4235f8ca939a0f8f7e6734b0e86872821682678e873d000d5046a088e0eac3b383c960c73d2d752ede1c4952725822edc3169a070b46587427289ed25fe66ead03d5270c5a18bc3d088031b0a15bca7599bb1e2a4bfa5dbc8032a4e1efcd048bb6b40b2e8caa759878e3a2c2a7f6cfed166165f61f88e90976f4b041c488032a4e1efc6c28bb732fa1a1cd0287a52dde59543a696532aee0e641e38a2f03895956401866503ba064cb2a9332b2fb)) (q (ReplayFast.packedGroup 6 0x12bc2724389814e200ca93888d0baa1db4634841529e2001400580a9014e1db440195270baa22346349921082a5bc46b5887729e2521400289a30db21efc426871b33f2189c3f498791786600c4bf83631c224042053c8032a4e029c1c4862f0c5a10dc087815d1d59166e4528bf889a300bc3c54437886e549c1c486273362531a21bd527071218b431787a310061efc268843707fa0d4cb71997302220fb221bd527086e1a242cd84d10712189c316862f014e53a477c98771d7a11d465f83bf12ae489a21bc59b09a2549c1c4862d0c5e1e8c05388030f7e179ca748ef9098a044490d866707da078c1b48c2f139610f481f84368b371344a9383890c4e18bc3d187a1014e200c2e988a70c1230bc2cd8687004a643c06099bb022261dc00280811d7a656a268c4d113c20e24a9386870c4e4b8ccdd49e1aa4e1344343838913c266ec088862d0c5e1e8c053880329d23b4a863d7670d653b4e21283ec93c3029c2e9952709a21a2433783890f46170440189e102220014be195270712189ca638803113216649b08e95977246124f0c6270c5e2784980800b135e258c4f282970dae21ac72044d18b36549c1c486270c5a18bc3d180a710061efc268805b098a0154333811124360fb421281d905fe61dc3f488af1036644a2cdd527071218b431780a70ba61346268804f343e199a268c4d12666199c029827d18f91346b85828125410e2605388032a4e1efc2cd868109a2043c0ae83890f4a683c32f4389814e13442eb95270b361a041c48e9502ba043c02b88030f7e57dc76987271dee465a769d5271006166c26880a7021e057434087bf1d5a0b1cd074ead80ae014416483ec93db65a43f444d1aa4e1efc053859b0d0210fc1c488a509a2179a305ccd9000d134621f860b000e1342305c733054a332c72d860b2f71166e053859b10060e240ae810f2a4e51145c584748b37029ca938ead0b3613bc4f68ef93052179a4f6c5670f4a200ca9387bf0ba6431cb82868713d92eee93f839e8b370e2475692cb014e549c2cd867b2a9e2eecc1480069777549c05383891d5a4b2c2cd867b2a9e1a1cb5d92cb0cf6553c34488030f7e5c3426084c514465e740f186d31da62eec1fe82c106a60e34d04459b8f7e166a863c5d30c193ab61c480a72a4e1efc7569445176e0ff41ff855b2b865c2c8639587087d3ab6a938f1b2a4e1efc2cd80a68713029c40195270f7e0e24340843f1d5a0b1c66c8007021e0574d074fa195d60fc455e4eadaa4e200c3df83890d02197cd0299b1014e3e843df86810b37183421fc4c50cc50e2605388032a4e1efc21f838928223ab416394d30ace5c1402b815d1dee166a756d5270f7e0e24a08843f00a2029c75699d50bcd3ab6a9387bf28225bba1c4c43f014e200ca9387bf07121e942b38ead2e0a015c0ae83a11dee064c3a6866cae0b1efc003823507420a1c51b4ead871210fca9387bf0cbe1a1c7565703858e534aaa7c8032a9d0e261c49526aa9f05bc39e82390da615a4cbb99dea54331f40294ff584fa0a047fa5243adf21e9a7d0c10f33f2056c0ae991887db0fb41d044d18bae0014cfc447184f609dc332445584fa0a04332443f814e200ca9387bf00b65c3426286630d12115421f93912bee4a2222ac05b00b2200c3d2956b0ace077c921443faa4e029c2628f77298d10de11f922681531a1cb5d40a7814e5bc4a9380a90c4e531a054c0a71006549c3df80a9086e1a04451873109ae67fc3c7878704be0c04310861b0ae214f422a9780886f549c05380a92e0a0164b78954f32be67ac4538c2f086e19ec34397030e1e009421f83e307fa643c23884d11f423af40c681af25413e8657f8afb160221747d0882f1366244c3d88a992c6b2acc3a38a5e8abf2a9455f874714d511c616388030b2e0c042af9365199110fe21f84d126ca67ca21fcba3060110de45382c71006549c3df86690fd21f9c0c581930a7262bc238870f2c6a10dc21f8267073e0c0408484d1008158d6334818b33fe200cb1a830132dd134624784d0b3d7549c05396f11e3667aacf9c2c710060e641cd822f021215b42688040b3d7553c0049527014e02a4b82805b00b25bc440187bf0cd2077c0c584251c96531cd0199e30c9d665e1f88ad8b2bf657caa75987b30e2c32c9cc4d325fd553ea938803015255ac05397050f7e553ab8fcb551512384459e5705900660a424a873b2f3a55ac180856e8153029c40195270f7e02a434088a3343a5c1400482c719b2001c08787e90fce14f4c9c85610cd2380c0c9839f074210dc0a7836f0c42165c8fb5705aa4e02a4d0e86810f7e197c1c799f88b371d34d0640a9aa4e02a42cd80a69cd32d6c7348abc815302a4d0354259f422bea960cfd9167939a657583f133d502a6a9380a70152166e33d96f1298d02a6a9380a72de202a473494c72a4e1efc306859b0b7f4aa432740a9aa4e16fc343970501513ab6277805113db550cb5d40a9aa4e16fc34380a70f7e67cca1284e3015227b49608e6093db3614bc58005005e05ba054d4250076549c4019a052de2015cccb80511756053c16480a921aa14f431145bfaa4e1efc05396f10cbe0e264019a0508e9029e4019527014e66c41c487a10c5e18b4d0881111b0a0e3c2bc903f00b6123c2df438f900604444f68d848713549c05386810f7e) (q (ReplayFast.packedGroup 6 0x64d4209826f19d10bee3fd84eb0f7a01e40598dab189e0bec428826f30010bee3fd87bd31ba36ac20d8c89109a090c39f87e9000a0becb64906a9913106c2ee921481671ef403c80b32fee326c51f99350ff6322437a884c99131cfcb9e46f58bba251a059c7bd016614bc2ea82430fcd02ce0598c4f2bfd02ce03c87bd191202cc37a91eb1eb60082644c7fb10a2213c13785df2ce102ce27587fb00f21ef477d80b31322529c37a85330fce090c2ef884b083a09fcacf932f0b3a155c52184e50d9a1e8c242802f04c6322237ac99109d61fec03c87bd1df61bd43148ed52ada56a237ac0b300f226443de84eb0ff61a943f38437109a1d04b12841d20fe609cab681550a02493a21bc4eb0ff61ef477d89910bbe212c20e827f086e1bd4810d0831b921b3237ad77b00a510de99785571486140436687a304c6612a059c7bd00f232742ef9395246a02cc87c96ba81671ef43fd80790e52213c64e85df272a48d405984192d7502ce03c8c9d0baa177c9ca80b30f7a1fec394884f246a2644275843704fe09e481086f5265e3724283850f0a2e020c29b983715c53726841863f0da501e64c887bd09d61fec03c805b0bba48d43ed884d2eda130c2b78579265e644ccfb8391070e0e4c3d38dc92f5254eacadc53722a15ea61b197a89b935db438782b51b92099ac89c0790bba1ef41219912a8270bcc6289412b2571fec20e884b316d01e603c84eb0ff6251c2ef98b70fb510de3de87fb1782213c2ef841c80f310dc03c939515ed64665928a5f156663fc565583794c22c9c56698ff15694a0e593887915c5450e40587b1306d44e631f8290886f13ac3fd859530de17546f8856e80f31ef43fd8437109e10546279139083226443de84eb0ff6450c3d38af70a661f9c3f580790d3e0b541b75143882a10648a18c4f13221ef43fd99e90e1e2bdc29987e70fd601e434f93bf06de0b7c17095db265d450e62789910f7a1fec8a18ed5250510de3de84370a6e44e4c46d0d32c7144e629b8ca32bfd01e63f384eb20ea143403c98c4886f0a0414387bd09d61fec89c9681086e1e9c57b853317da1f9c3f5870f0522507416a850cadb34cbc8c453c78d2a66749e382caa9ff441c1ce44378ff60a1c14091392d021ef421b96130ff60a1c14091392d022bfccf496e4886f13ac01094ff0e1e2bdc29999a30522121421b8506ad0313ac2cf97fd1046434c883850ea2731ef43fd899118fa313c89c8ed520864a0e941948f2c2714cc34f87e6a59b13acb409188a5070dbcc7787eaa2731ef48a1407989d61f9c03c850c9323223c4c8913924d71fec2ee8c68a2731fec447899118665b64c3c87bd1ad644e47bb87b12f2544e60028007227202a4cfc51398cae1f9c29996ba9867102c9b74991adb2223c3de87fb1322177489c8243184657fa4c8c991186661e444787bd0ff600146cb914391822bdc5f6c69317d92646c3c888f0f7a13ac3fd89910bba44e4c8c4991a59a5b648a1988d30f24a0c44787bd0ff6251c2059613109e008413d8af70a66668c9358990adb3223ccb88f5ca59b4b3461951438b2a14bc2ea876d22862772619d879111e1ef427587fb0f4e30cc00482c72db2001c2ee9919909a130c83556d98f7a223cc3c8c332db21fec27587a7058e313c15e8009311a4a0c205876d109e09ecc8c91af01415b663fd8d97000e17746d24c338ff61ef427587a730f2223cb6c807d186664ac2ee9121109a1674c47592b89d61ef444798792db21fec3d3807d18660b246278073311a4a0c00290d908161754427827b32332644c89c7e731df14cc57b499189d6264403c98c58e1e0a424c8c50f0a1a1dfc4c84c338ff6365c00285dd18655b6602a96d8b15f5cac020561386d2223c3de840b2c260a84428846102623c9ab6cd8792db16236c3c888f0f7a1fec91a9395318a5aea769c6811da561e644787fb0bbe10343ed58778f7e1832c0cc2bf178d472e39e91cab0072f3c7d681bd2f7300fc236576791321f9a2bac8990ae95c163da8a8ca7b34f6466a56f1b3ce2b6ab3dc73d0da51d3600c805333f2199c316874cacab0bc455c4389aa4e1efc40180a70712105c08799351106648c31782c70742064cc774389814e549c3df83890d02222c87c92351da71cbc99943899da60e22ae1c05319d13b4e05388032a4e1efc447840332e244e49b785dd32d918263d98d6a8713029c40195270f7e18242ee83890cf61a1caa78ed3000a10549b7888315de6064cb1554f800e28de3a28a369da7029c304952707121a1c7694389814e18242ee95270f7e4c041c480050e8a105463e827d0ccd50461b28a3aa60318bc163800729e21d14b2a4389aa4e1efc1c492e38c4e67e28cbc41526dd44ae440800a8713029c30483891da71774b944389814e18242ee85c10712549c02990e130921d54999800b0e722204769988d22553b4e3df8ce921c261243aa8d6b0a32652400a992b230518261c480a71006549c65f8ed30c1219ec8cb80070e864a865cc94c6a44f5f340c25197aa4e1a1c1c48ed32a4e200c0538cbf00aa5aea769d5271006029c65f800909de04446c280050af21d0c24a848f1732688265fc415257d182630480072a4e1efc31780a70e86198a4f0cb052cf62c32304c3892a4e1efccfc87a10c5a189c00a8055133a682c6678487086f) (ReplayFast.packedGroup 6 0x469c4c88245118227742bd859f21035574aad9080b16735544b69202b11f0f94c599380b0031c6c6aa8a74afc71d0cc5f51a78f7a222c7b25081a1023d6e5a98f5b15cd420657f8ad9228626ac45f8a7515562fcc5614437932201e446080230bba177cae187bd2a9e09bcbf195b9086d09be03c89910f7a13ac3fd970304de189c33d92870f4e6814ce787e90a6e0b247d6908111162104011943900aa177c0eb999884df2304137899100f2008c2ee85df2b861fec2759703234e5f8e6d096b8a34f091478885df0bba01e44c887bd09d61fecbf182c90222001404097c30e8a105404a884f21ee469abf1c7fb09d601e4b8196b980a658c62ef85dd2d75570e3de86890fd2222c42099992637075c3334d3d8e5e2f02137c2451182008c1378d3d0ff613ac03c9703263636844ce531ba63656e6441953aab1f0154999531b80f21fec65f87bd24d664d4802d25d2f2534f603c87fb197e26443de86890fd2220c44593e303a6006427582c902224c6c0608d850a020202137c07909d61fec8b3826f340a3684cdd48c18f7a14dc5bc826fac7254ea122c0790f7a13ac3fd984b048a18b439c90431cc109163fd84eb00f2612c3de88c104de01e427587fb048a420c69e90030bba177c237803d0b3a4b84b3996190fc64e2a801c7fb2c4934f684187fb09d601e4c2582ef0f7a11bcb12859d0bba177c8c295c2848b0d341ab83590ff601e469e82450fc649ac9c590030bbe5aea801c7fb00f24e2c93587bd09d64204428803f00764012122c7fb09d601e4c2581c10f7a58e4283850d283a167481582c500de09142ee85df000a1064b184245932213ac3fd90d9311e016c5e08245056a1c3cadc4d3d869a0d6417780790f7a1fec20982c11a7a1f8c9359935271633a269ec4eb2c72141ca0e85592fc509be3fd84eb00f2612c3de826f1183189c33d904333f109be3fd84eb00f209bc460984b0f7a34f484196d1200613fca2a856f205e536c2ff958f0fd218344228f68a007422c3f69075318934f63fd84eb00f209bc46080230f7a600469e85dd0bbe563c3f4884510825ae40f090032dc5563e2ef85dd0ff61f7cb5d938b88324dba69ec7fb09d601e4c2589910f7a4e2c69e87e91106222c38790dd056a563c15c8da132e5563e1ed958f2101612e16194d2ab1f0914ac750dd83b24f8a69ec0790f7a1fec3ef926b10a2213469e841b21ba0014b80580180f21ef427587fb0fda1434c00941d0572534ccb95801858a410c0378659062d23063de84132bee0b043178315262e17fc1f6426f8f7a3dac5bc8883291901e6137807911061ef427587fb15ee4e7cc0088c1294654eac1bc533091160062998a010d265f9e23497d1a7461222460c26f00f2220c460834d2a755cd62ff831a918301e444588830e1e2bdc29987bd0fda0a44b9a87fb0f7a09bcc948af70a6613ac460941cae6b2de4b4656718f622b2aafac41910ad567e1998a4ca10313ac840559785862eca86fd4552ef5230613787bd09d61fec15c87a71182437c0cb8018a1bf0d3415c87bd17be437c189426f80f2220c5a2826f00f2222c44684eb0ff653cc57b85330d2611a496395f50bba679408885791e2a120aa09c5372e694f1e27587fb0bba12546404d5f800a005237ac185025e04cc285426f84de1ef45bc968d0dea2bda17dc629258d09be03c8883168a2644571826f0dea01e444682fb2b511bd629993c7048601e4445888d13221ef427587fb209611a4afa92c70b3a143402c94a70c526794a99988f10ad0bee03c888d278e090c3de826f0a661fb418e885905f641fc37a959715991bd6b38941285f701e4445888313221bd2137c99115c609bca9a8079111a222c7ad8023333a0bea137c079111a222c01193c7110626443de84eb0ff6567c6af953b0ff61ef442b824306c609bc02b984d27c63bec0f5426f8ff6215c121973d04de130c2bc8d8320d55cf6ccc8d4132f5357e6af953aa8272a9c5298a8d015e05b4a094d5f848613ac1b18d5f00ae05549f197412fce07aa6afd4a7083a013c6af53c780f2222c44687bd0bba5cf49e3567389d659ca14dc22d05360a22b9ecb7915ee5a3434995f4ad9302442864b798a6e13ac906809d06ca5f4429b836516f20a443f65673ac82142ab38d5a914c2389455a55a98f622c92acfc2fb1eb54f1e2ee80791116220c44695a92b3e1a54afa93c715fd57d62758533209611a42ce84e509054f1e03c888d11161ef44c888830bba4f1ca9a55a98f7a264403c888d1106222c2ee953b278f4f1cacf907f00466672acfc02115ee13ac29986932096122c2ce84e4a78f1bd4b73907f8a6631227adca6515722cac5688e25b166407a37acb4515c62d0417dca6114fe2b3455a80b3b1662fca03cc7bd00f202cc37a82fb1b560d5c3f4824319131774c0046f58f7a1fec03c8a3f326a1bd4afa884c85f71ef403c899109d61fec62782fb19121f6c42682430e821f9c20e81550af215cc36085a109fe674ca9d4c898f7a01e43fd85dd0bbe59cc2ea89910f7a02cccad85df030e313c17d83db2c26008c03c84eb0ff6212c20e8c8904fe09e431487a714861b2c36993c71fc615a4039813a9913313c17d953a886f313ca9d42fb816601e43de87fb1ca60d8c6a187eb1c4a090c2ee85df086e59ca059c0790f7a02cc1778dab05f6))))) (q (q (q (ReplayFast.packedGroup 6 0x207ca7c41998f8601e427587fb033232fc80284d10e5e358c42b84172666409499794f9255e3fd2812c7fb0ade36144ee4ff580aa04442bc84bb0cce078c154878b04ca67b2268c1990f861fec7988ff509a140163fd8cbf0f860bbc9e5841305821d0cbcf8ce89feb1fec65f84eb0b2a304c2b78d85021e5aec4eec7c313b93cc62758e618c4e4abc92144d18ff6066465f87c300f213ac268859f183e15bc6c29663021e40144eed9ff0c5e0152268c4eb033201e43e18d230e860e3c3fd84d11357043c86c44d18f864c044ce41998f8601e43fd85dd0bbe1754980856103321cbc4ee9333108a134427591890a0e151c048805293232d2c59c86df16ad230633a8a7489a34cbc2ce855b04560a7c27084d1073915863e1862713ad06660cc85610f8617742ef930100f2175427585df0bba4624283854701225ca22b0c4030f8617742ef93010ab21e8cb7c41998ac20664b1c456180f21f0c2ee85df260217543fd88b313ba1d140028f311ad5066603c85d50a8e13ac0cc859f2cc6167c3e185dd0bbe4c04275850f01225c020ccc7c30bba177c2ea87fb116627743a2960480f31ef40cc80790d0e2f642b08079033230fc34389910f7a1fec4d588c10e865f8ca0a82ff10ad23064d5819900f213ac29987bd0d0e1f9c9ca888d0ff64364460810d000a1d1495f8dc9809e199a51bcb2f157a2a1c56a8a69052e342c6289084918314cc2758687146e18bc46094d29357066403c84eb0a661ef434387e711064e542b0888d0ff617742ef8841266626ac029862f29a6065433249ab8a6613ac3438c3f285626acb68850b0ab6372463f953a9c371ec45704dc98a6650ac343860d0f46020478894112a7526ae29984eb0a0e1674272848d23d654ea2b0c7bd033214cc03c86870fce22349ca8c3f09d61fecb818561135632fc6e480590e86505433193cb03c61e8cd058055314a082408880c1091214140404dc989d60e3c51bc015334526ae2b087fb09d601e4b8187bd033214cc34387e70bba177c42288412666014c16481110ab2515428342459c36126486c803d2049066603c87bd09d61fec12281990c5a1ce451b85dd0bbe26ac0358ff51eee37243654a378e7218b43de87fb287a01b433194270506561a4d5c19900f213ac5cf87390c5a1ef42ee85df1486553c035850f00e6014a2b0c07909d62e7c39c862d0f7a1fec81c82c91cc10666122807913221ef427587fb0332189c33d87a71356275cbf190d90c1a01f433480570ac24a224ebc5dd0bbe18324d5c7fb0f7a13ac03c826f8c4e1e9c33d97032df10666122807913221ef44eb89ab033213ac3fd962504de066486989d72106091403c89910f7a1fec2ee85df1bc211bca2a9673007a1f8cb0c87452b85275e03c8a3713ae066427587fb2c4a09bc0cc90d3146e1fec27580792e06420c6f091852101434e3f0829121a61c3a840c7bd0fce210400c86669bc316742374a378ff601e413787bd0fc61f94935993513ba1d14b5d4199848a01e44c887bd1bc206644d5c88b07b71a0439795c283333784137807913221ef427587fb135658e4283850d0e1e4cbc8408b7906da02441ed915f29a606640c78267146e0ad2840c4eb1356141c2ce850d1dae3784137824500f226443de87fb21025f8cc5f902b21b162fe27582d5012e534cc39508189d626ac283857b2c723784c37826f048a01e44c887bd0bba177c840868906c61f9ca0e8841263600124d5cde130de09bc122807913221ef427587fb0a2e14dc3f187e524d6313caae955b2b861d144d5857b0a1e020cc0085df304e1f6ac00d1bf0eaa43848c198ff11c1570e3fd884d109e177c8a1c41d1d170a0c33349ab93562bfa6f0c7bd1bc23a2cb1c914309d63784745850d132258e4137824500f21fecae183632a755ae60b5842eab875c0c1b7809713393a2e03c87fb197e09bc3de87e324d664d4b5d4de184de09143de8de12c723a2c8a1cb792a753a2e27585070ab64cbc286807913221ef4745868906c61f9ca0e8845203f0b242ac4e8b8ff60dbc16a83c12f8658c26f0c5df0bba1fec03c87bd0fc61f944ee87452c6127766f09332886f0aec89483c104aa0e7a137c0790f7a13ac3fd826f086e189c33d92870f4e13fca2a807d33f223060ca8668886f09bc03c91a713221ef427587fb2106230429b84ff0a0640bc21b856f0bba27743f48c4f3189277601195c30f7a553c44187df0c1a1e8c66a953a886f13ac13787fb00f2469c46084ff2e0610dca7548c18f7a1fac3f68883318910de3fd84eb00f25c0c84184ff230a5ae2137c079234e1ef427587fb04de10dc313867b339e19343f4932f1106143c38a84ab2c8110de1378079234e277412289910f7a13ac46084370d12459c3f4851710b2220caae8aff135615ec2878083322526ae8a189ab117e2b6474595a89eb705b452f4e8b9556295c80f8ac2886f01e48d38437118209bc4ee824513221ef427598bf0fd658e42838ed710b255747ad857b0b3a2b6457f89912286269c4d58daf117e01e48d38ccd0ff61ef44c882452fc6277427587b51d163684c9498010f7a62de3fd98b710ad64a63de87fb2a9e61cac5fc437118209bc4ee824513221ef427587fb0a2e62fc287982701062144441991315d62cbc55e8ad531fe29a2c89cad90f626462c5fc26f00f2) (ReplayFast.packedGroup 6 0x46cc3d34b75a8f62dd42ef807d0ff65ff49e6883d1eba515423d805319b6360a7aec4eb00f201f4a3d97fd107a5ca442297c916ea3d7477a91892e4e0ae4cfa572996ca014cb3982bd282d5c9ebe4939b01063b34b8dc7d1132e239c3d59816ae031f444cb967591ce59d2b1ac7c3282d3a965598ea52c695be63518021090d2dd62ef85dd16ea5782b56d28f2ce718bc029444f889e114c9084b7580f22dd4a7c4f1389d6141c789918896eb2dd4491947a96eb10543879673145e27c411a8b74aceb2c9c9a38ab5301a2b8ab39c5df0bba01f43fd965509324d848c290b300a55956275846509565d8c2bb56318f2a5d5ab12c275141558163e295f4abfb15bc2b98493020637b4b1d55ed83763f12ae7c629339d4f1e39f8495179a4f1aae4c4eb0ae640ac8c455c18b3e1bfcae055c391123d7a674cce90f8a46faa3bc6cd04a61e2a90dc83d108221142cf85df09d61fec51f921b2072003ca0b94771b8a1bf43668577071a209285ac5312169561e3fd84eb0b3e15bc60f810924a64f2c2098a2f267a40ac8c754238826508aa48c2a9036a088aa1dcd8930e5508e3fd82ef0f8a0b049e590f70e6e1cd40878ce8a79f009407653bf8c5606c432752cd9862010441282610c9d494e1c68bbf10494876444976ca287027417650b3858e001c11a94f1073142be1b0931280fb01f457b501f903e208cbfe8f059c0e42ba6c1cd8322de619c782500384ca54827aec8891eb934b6a3d8afc8ac346d4afe430ba166208a0ccc10d21b101f627587fb00fa06642ca85d518262e34a1e8155009e01b20ccc07d0e7218b43e1830b033234b4bf0419980fa06642b0943d0e7218b43e187fb304e34b68af86628ac301f42758b9f0e7218b43e185dd0bbe290c2b08e0f22be01cc8c4430b80fa1ce431681990f8613ac3fd830b287a2134b128d2d2eae01b4331804f05061a143bc815508363854ba0823103c534b6a1e87fb304e275e3fd87390f862134a1e862d00f24cbc2cf979d21a622cc4c5c40d00d50c2e03e87390c5a1f0c2ee85df09a20c2c4eb87390c5a1fec036804f04fa00343bc86ca861717742ef807d0c5a1ce426880790f86494c306407d83321f0c27587fb131634b480186270f4e0c2c03e8595204a4d4c2b7430b8f861fec397884d10ae4b3433288930616450a03ed01f0ff61f0c801862709d61e9c696898b033201e486993530ade15e42d0807d1afa508c90e92890cd14d4e31399ff1be21934ca699d2a03f400c3138d2d131606643e1807909d61fec2cf96030ade407ccff8df0a007262c03c908100f257b480151438f86450c42b52cd8f860164c5b524383b2199a801c0791316066427587fb0ade420cb31900329f148768028b8300a145fe153845903fe099a802c62f00a1400e3fd84eb0ade420c2b98d632eda2224802938e9a5b262c0cc87c300f213ac3fd90030c4e19e433f87a722be45fc2d0859d0b3e16548698d2d243a1d0cc0985950b3a13acb8d96ad30ea572c028521d8ff601e486987c310ae4f3c944943a9a5b01e48bf8595200619e42cf87fb1316434c2ce85a103321f0c27588b324d634b4428517fa006457c3fd87c309d6189c3d3898b033215bc2b9807d304e609442b8051031e0adc2558652a2bf1914148501f89d615ccb3198250206606a801d003203d445e65894f8a03f01e4af6901ea1a71f0c3a292bf109a102c459501f80f2262c80f9081a9f24096443976ca03f01e4a7c80790ff613ac4c5856f2106598c2b981992eda2224ae79005b0e2016401f84989317262c80286790ac140164c5900399623fd603c94f89cc32164619916499632214bdf498b80f2262c2b095ed196137863a2931a996301e4b1894f900f217540cc93cd0a8e17744c587c30bbe553c3fd874500a6470c3338091038e013c0eb81e1231e4b34427802519623edc0838859104a445c1d180ed063a2bf4ac48ccd2a121f444c68999172222fc4ce94752ca9267656c8aab22a629d24c5c7c30bba177caa795c900f2262c2cf94f90c4e1f0c2ee85df2a9e1fec27587a72cea014a4c5c5dd0bbe5aec3e185dd0bbe553c2ea819900f21fec4c5862722724efc029921d2311262e3a287c30bba177c27587fb0f4e383c039807d259906663e187fb033218b439c8a3f09a25f4ca1e841700d513463e185dd0bbe01aa115c097086d066611584d1033201e46b1867929f113460cc822b0cf21f0c2ee85df2a9e13442cf95e70caf105480f805289a31f0c2ef85dd2a9e17540cc822b0e5e01e427584d11ba6001403591390f5e598c4c544d1a6b201e427587fb1466014c4498779059204448c282912f861264b318eaa84571f0c27587fb0456189cb93422b833201e4355822b0ff613442ca8c131b0a043ccdd87c3133a553c0e9935289a301e43fd822b0f8613ac268859f1a461d0c1c790d9021e553c4ce44d180f21fec115819909d615bc2b98d8529f21f0c93e928f0c5e195cbd3885709565242115c5dd0bbe5aec3fd87c30456189c27587a70592177c2ee954f00a508ae0cc822b1f6e0a42115c5df0bba5aec03c87c30bbe1774aa785d509d61fec20a936f0456014c08892cd243a141a115d32f0b3a167c2ad822b22fe22ca0ccc7c309d61fec0cc8e61200606643e180790ff617742ef8fbd26021834313863f1bc2461402993331082)) (q (ReplayFast.packedGroup 6 0x1fec03e846908ca42cc03c84eb0f860adcc1c82b9267a1e9c2b785a104890ade3fd807900fa11a423290b321a61f0c38782912da213ac4ee85a109fe179478a933d1be20adc42b97e3282a4144245952f0402078a2f2c7c309d61fec2bc8d7d021a40142f280509afb1fec27585790f8641acb0c8d7d00125f8ca0a955703c527763e187fb0ade593c99e8df12926107442689dd2766110c15f82e6a1675b44275859f183e15bcb0496548cc33bbc0d8823522da42ca122c0790ff660e43e284eb21a61d0c33090d9048a0c6c0aa9618a2db5cac03e84eb0ff645b4121918d0f2a674cce7932f0add4636121972b09d61fecc3a918d265e16740dd8655005e50ea8c6c4eb0ff615cc63e9824a2db1f0c33e862730ea3b54cfc50b380f253e403e8eef2eca06c411a807909d61fec2cf8c1f243a4e3c8c7975d010642cc63e87950f8a545c9cd8b652e3542ce3fd84eb0b3e463c041807900fa5d74bbd938f243a5d943e190052a2e505c15c87ab1e6364645704eef80fa01e477784691e62574a805c46929f13cc603e8eef1e2711a4a3d4eef846a1fec03e9599039d3aa633e8627339d0ade15b942698fb61340aa885696df016424c4b6b86ce3aa2115d7a7042f00f40288112839f13acbf595c8836308d43fd8c7d039e4634789821700fa11a415d87fb265e16740dd83c105aa06c489490b30a025f5210bc235039e31f403e84691e261fec8c684eb0ade15cc8c48217007e06c424c42178cd612ac4bc81b323b908562cf8c311245073e63e823500f2073c10a94f900fa11948fb8079165a1fec27582bb0b3e487449197c92d062ba412c826323e6299cac38cdb07320c7455d808307c63b3432b916d11c5085603c81cf18fa08d4a7c807909d61fec2cf89230ade5dec25582b716de27420e7c7fb18fa08d403e81cf08ca08543878217265e141421b9129022206bc892421780fa11948fb82bb00f213ac3fd856f29d65a0c2478499098608bc0d78d230732099c8fc879508063bbc15a421598fa01f40e7846523ee0aec166823500f213ac27987fb0b3e307c90e89230ade5f24a7596831c52098c24c84c32b0e336c9ab8b6b284e020c0f68ecd16ca5c020e7cc7d00fa1fecbb28f310e1e073c997859d042a402c088822a842b0aec1e08d5d045e06bc1cc826723f244a420182b5042a140410b8488a0171fec63e82bb039e4cbc1e08d5d05aa3cc402a95e69abb1054be041cf9e621c3c03c823518fa357403e9765057613ac3fd856f2ef63c540e7803f07825e9c15b822f035e348c8fc82670f2a5be4777c2052cbd123e3fd96531ddd073e27587fb0ae6043c2b78f15231201f4bbd9765057601e4335848f2df225e4a7880072166073c0d5965307720674459879510a13cc603c823518fa35745b2807d2eca1fec27582bb059a13cc2cf8c1f243a0f14491918f2b0e15bc714939b2a42098cbae80830fa24d5c4cb81ed2ce9357615d807909d61fec3e18cbf251e18bc6ae8d2332461d0caf34d5d89d6167c491856f2ef612acbd341b180b601f423484eb0ff6679402a99cf036208bc16386972a0d31f603e82351aba1fec234959918f93c4e03e87fb0f8619f47984d5d80f2575263ec4eb0ae636140848f1296df509c5a142d58ff6105c08790f6846b01f403c85c105aa11a45b78b4b16a22cb411a8c7d2eba5d945338d5d0af64cbc2ce859f03762d5c36c93df2642572c6c48ae9074605b4805880aa7bf673c77ac67d1685357603e846900f25d7427587fb23123bd4b2094f7168531f603c8b6f046a0b545508c7d0b3e1ed45ab4c7d80f201f423485dd09d61fec8c49641093212ac80d8b42846b01e45b782d509d608d415d8b748caf05b41948d92846b01e45b78dd30cae01e45b782d509d608d41648b75a9fe2d0a11ac7fb00fa11a403c8dd3082a2dd411a89d096df01f416a84690bbe17742e0807909d61fec5b7932f0b3e156c63e975d2eca06ecaf087950f465c4c04b80051b12020401780ab1e22195420c93df0cde3574b8a57138c4e5cfaaf0d567339e19bc34b9715131a324cb0155998b3e01e4a5c4b6f80fa0b5423484eb0ff646245b78c7d1dea5664af09640ac071ea45348eb515795786a7b9528ab3313ac16a8c7d057653fc5b78ef52a5153fe313928e9deb01f42758ff90a6a11a4bbd8ef52e56462404185df0bba580ca2895171862211441e87a30c5667a449180190636600263ec07918fa52e2a7bc7c30cfa4d4a63ec07d05aa5144420883d211a5a225bacc7d29fd0b5603c8b751672578416a8fbd00fa1194acc807916ea177c3fd945529ee5b44a7c9655af22381c3898d7d19b50b5603c8b75167257842ef95992e5601f4bb2818316ea01e4533975d1ba62cb42ee84eb0ff65dec8c48b4301061f0c3a293230cda1e9c027827703c20aec16a82d915762b4c22c98ff15d153de59c85df0bba1fec8c289d121664d84a7b55e18b3e53da32bc4150cad566603c8b752ba54c6e345931a96eb01e43fd807d16ea21048d994f88caf156c99787fb2e26195aa7fc4eb0a0e462429a902b29fd46ce2cf97fd103e208cb2a82650e253d763e2841927be213cacc88b296eb2dd42cf8ff496eb177c2ee95e100fa01e43fd947b16ea0afcbbd809708ca5154083804129f2336ebc8909726392dd65ba947b2a5213ac3fd87c32ce6) (q (ReplayFast.packedGroup 6 0x8b44498848845b155c99781b104561ca42d08ded1f9e1fec14f866100fa1bcc65884eb045a0b543b880512c760afc04b808102b2215c3ca98350d96282c6c4477180fa06c4115872900f220f42ab932f0b4237b43b8829f196257ca16ac22d00fa06c4115872900f220f42ab932f0b4237b43b88fcf053e19843798cb125ae0b546af85050a0212223b8c4d5092a51da2abc29f0cc201e403e81b1107a08ac39484eb0ff62e34afe8baa853f01e403e81b104561bcc658829f0b421dc431494f8853f1fec33081b104561ca4b02968b147e015c03e86f300f213ac2b99533045a5f24c12850b053e041c09580531df60af4c03855705d521261558788853f37b4020829f1e651dc66f6965a8d830ecc5a145e58efe117a115c07d0d8208aa16ac1b100fa01e43fd82bb23ee508c894843705aa0b9c0da81af022206141ba8015002e447a115c22b265e1684116807900fa06c441e85e50e221dc2115c07900fa08ac42481b0845713ac116807d0ff619842b9856f00f206c441e8cb12ef65cac64487370e6a35f4a7c99d30c5608aa6bec1b1196201e408795f2991308b4275807d2e561fec330856f00f206c441e8cb11912609c42b879533a653e2644c22d00fa5cacbbd84eb0ff619842b9856f00f206c441e810f0bca674ccf2862b33d2357cc4097a697574ccc4a34b938332604a4ebc1d9282921262349116908b075c00f821c8cc306c403e86611962275a41ec68317ed198633081b100fa1794347822d057e5dec04b932f17a61dc2330c07d0cc21b0623485e48cc3177c2ee81b100fa198402686c119111dc60dd86548d831cbc34186668cc308b4b9581b100fa1794cf4871128b9179603c9117036115a613e8398848b1f1420c81db05860c6a116c1b100f232c4a5c41cf9422427c50641b18362175403c807d211e42020d8c1b100f2073ca4395c30ac1073e0d8807d00f2073c23484650bca08b42b494f9001213ac2cf8b93048915a603c807d039e11a411685e508ca06c4a7c807d00f213ac3fd859f243a5e4484b97c9171e44c404f82bd0cc20bac173855783560dd2116c5e500fa073c2328469036201e427587fb0bba177c1168009057e025c0028741048a3d742ab927b1e2202042b4810700823d0413282631b11155e997855717a63d02122c09700fa1fec2cf95c32f22425c93d818731e62e3a116c5df0bba06c41228947036201f40e784650bca1dc42ef85dd08d201e427587fb0e82014cb238efb057a1984422871904be099413186c1107a21248f997c9045a0bac0c1845f1b0d1dc627587fb0b3e5e449689131107a3bea2f2c07d039e11a47fa8bab0bca002403e81cf08ca11a40d8807909d61fec2cf8c1f243a2e4c3b8927b020e3a9c5c787412cf235f43ca95f49d4b19d45414bab80fa073c234807929f201e40d881cf0bca17742ef80050e822eac5a181cf1e2601f2707cb37164a297c53e90f513fa2b826bed47b165a2a845698a6715762ba41f298ec975701f427587c30c5a2e7c039907508f6198a4ebc079201517962f281cf13ae01f4234807928f9290e7528a9882270104ae0811293af06c427587c313ae50f43168739171a54f470748458bbe177431880070e82290a2f2c07900fa06c40e7824508d251f2122c5df0bba1f0c31687391c1d073e0d88079048a073c997859f13ae21142f280971756090cae794f897a700bc98e4bab89d628fc9e38baa8bcb01f44229765036209140e789d70b3e1674997807909d61fec2f282430536573c2728bd32bce120c28095cf090e5be402881b50c620af411882e9041206725e9c22d2df117962cf81b1147e17924eec7fb0f8a410a422d599039d19863e2903a8bcb4f1cc92429b80b2125483541cf848a06c403e807909d61fec5c6856f0ae6124c78a81cf2f925cacbbd85072312010428b808305361984c12982700a250f43188efb057a06bc11882430f8a541c0ce9291090e08248f997912a521792330c1b109d6043c15d8b9f128d0a6e02b8a3f0225073e03e87fb039e09160d88245053619842ab8ff5265e16843fd86292fc23f8c7e287413191198614d8245036213ac3fd86612e564624b208493008257b47fa422d80a608b431882bd2e451b0601e803b0e32598235dc6972709198603c824529710adeb33929d149d0a6e2ef85dd036228fc026946a848b177c2ee81b100fa01e427587fb0b3e58e48c785170a6a0914b208493056e0a6cb958b8f2f210a6eae1829b0c52606c09a902685373c5404195c32df219843e2829a8cc35a242f2cb2d15a62ba455d98ff14cd0a6eae1903b0bca1e9c36086bb104a207c09a910707b2211400281d505351796039800e856f1f0c5cf862d0e7201cc7074245a4365fda0d8c07d00f213ac3fd81b110b208d45e994870b2a14b42b7861b09a637c4b8e4235a8a246ca0d8c07d09d61fec0d885950baa14b4609908f204a15bc38782351be20a4402c84d30c3618742458895024e060406f90ac846b06c4b8e807c836301e411a81b11dde179412282b71685091603c85e516863bbcb9585e5036208d403c84eb0ff61f0c33082b90f4e4c8c122859f2ef51986777807900fa08d4bae85e52eca299c0d88ad3165a2aec330916d29f1198603c921d231e2ba404198fe8bcb01e403e866108d208d40d88eef0ff6119485994f8856f) (ReplayFast.packedGroup 6 0x25b45e543dd976a156c1c7c1a70c4e27741c7848f0ff635c41ee956b00a23fd21eec2b90c4e01e40ef81b3033a36d4120438183b250e20d3c07d1ac601e41ee87fb00fa123c1c787c32fc62ed47fa8ba315d22aec0d38b67064e2a846748a84834f2e8c5a5838f15a62ba455d83e500f22c3c5968a410ff601f42478d630f865f8c5da8ff516be547c166958319d20ad45428297034e17bc4c0897f1312244c48d88bf1bd20bcc2168433038e02ac1d181611fa6210c0af80f702060e046188225104a2e5c0dd82668bdf2b4c31385ef17c62bf22f7ca85052e2aec1f281c703c606540c582f11222244c49e892d085a17bc1d192b105d5069e14b83e5091e3fd409e86350e361c7c7e98855038e231c47b82f1122a244c45e892d085a4e041d381a7003607ca5d1c7ad17450a4e36e82930eb53fd631387c3000a001ccfc867d2d753f4e3e1855699d3189c33f998121e233a4c6f4ba3976a189c3fd838f00fa1f0cbf1807916be123cc248ac515b644f4556832b2c162e8c3e8866f0cee29dc687998121e237c42b88ce9820630c25d1c07915b60cac313848f131a2e4417881c717461e9427789e703660674120870d277e457c9344ba380f2189c3e187fb0f4e61d415f89e687bb2c343d68b50871f01f46b187c300f2123c3fd838f05de4f2c20982c10e361d0c4288ce9021e27c462383a107da4d8440c8225031a064c31789f32aee129c95280b90ca60c741bb94b517461a2c1ee4ba395fa2d7c5fb8ff50fa10e3e03e87c3091e01e41c783e3082e2ed4c968627108601ac84690251fa60dc484f960b165a2e8c587509f804a150490881850b4a04bc6c280c30c313f4e03c87fb05760f14b84956b03662f3c01c82e522be0dd47e98652a10319dc53a504582da295a812c67f2089402e87584329ddb18bc5c14d6f8cae29625d1cae915762a846b78a66871f1f0c03e87fb10ae1d0c1c787a120163bb433e99fb17462e5a776c7c30ff601f442b8079091e3fc408789f126913a967768b511d4a2cda776ceed21822a12805c0792b7d3fd64c7896f15ea2f2c57c438f8f861fec03e88570e860e3c7fa900b255e19f4971500b8f861fec03e88570e86123c4d58ff18e863fc27fac7c30ff601f442b8743091e2ed495796bb021e3ab27aecafb17ef2fdc57e448f80f2123ca93807d0ff63d727e7c7b315d53d763a292bf05061ef42ab92a09d4f189c95c43dd87ba3c547a09239090519866b186609ba72b2455883e515bd2fde3388af496e31724876448f80f2123caaa48e186562dc2330c73717ee22146e991411eb9123e47080790cc23a9c4708b43082a01e42478281145e582a247c41500fa01e43fd88570f32123c1e2960a891f1fec247466191c219827aec2790f1266b44a04f419e2a50ca247c48f1aba2e5a6e9c737110a214a470c07900fa1fec3e192bf0e8a0a0c2ab947e8c135e5487588b5074e10b203ec0790bba177c03e98490c12177c2ee807d000e00146e980792a4e1ef4379979311c21d54789c0e324b923866e985dd0bbe01f403c8f0511c11bce33d86f29e0b3f9c0268bdf14263bbe3dd984891c3374c441807d0bbe177403c952707122384c2490e10a3217048df98fb23063f44b5d4dd380fa374c2ef85dd1d7f01e43d698489afb01e46be95269d1760247454ea78f5a06a2751c6f71fd2457c3294e8b8e821fec44298209afb0a0c036407d80f21fec03e8d7d2a4e223c6194d7d9afa2d0c6be8ddd8f5a1982116c88908160efc1168ebe9afb01e403e91c32aa901f603c87fb00fa1cdc6be95270f7a62ec3408e8a9afb01e4aaa8d7d00f237740d4807d310e582a6f0c7c53021377603c807d2aaa105411693589afb01f42ef85dd0f862ed433c86f299632b145ded8b516212ed603c947e95072934c7d8a6e8acf56a4597407d80fa212403c8567161a1dc63db8b368acf01e403e95271baa2a0c03e80792a4e0e242b38dd50ee21704b0e9411176a2ef4644c7b715c12ef63db98fc976b1edc5654bab951e19d63dc8ae08acf01e403e83892a4e2b1433a856695073e5ca089496909301e4a9387451eed19d633a8771869a0ae498b467595b62c143a287bd155a44f457786872822296471d999f316a3774588892d11064e047298a768acf2b6c3a287bd15260e944cd867b0c4e19940e381e103ae2ab489e972114ed01f603e8b430f5a01f4330422b80f22d7203ec07d04561f0c2ef85dd0ee22bf2115c0791d4601f603e87c30bbe17741158567166e1dc457d45678e8a19d42b38afa845719bc3e185df0bba19dc338822b0ee2378453a422b8e8a2bd498d8a7c80fb01f4115807916be1d143e185df0bba01e43fd87ad28fe2b6c56286272a9e550c6b88aad227a0cac3e8898d172232b2115c7450f861fec20a82bb1a4208ac45989f102225ab203ec07d0ab62d0a330c079161101f603e87c30e8a19842ad8b5115422b4c57483a50f722ce495b81c703c2075c55d8a8507ca5c8241ec66f0ccd1dc633e86f38c4e1832330c07d00f237543fd841504561f0c2ef85dd0cfa4c0402982c929fd159e98d8a828ab701e4b0545578c4e19b216ac8231e0a207a14fc0791ba908b65cb855b176908ae3d28567177a550a0d8c7ab15e901f691b807980fa06c403c85d511225a6a03cc1b104561ca403e8079107a155c2d0932f1bda)))) (q (q (ReplayFast.packedGroup 6 0x1fec0d386c12a4e49ac3b8838b0bbe61e469e955a8717001400390e11da60e2c6b5477190b230cc9b787450506556c34086668e6f00dc2ee85df2cd91b0601b81a7045a1b02247c3b3035108b601b9165290e21643fd87c31cc249ac5e5985f0bbe592a0d3c03710b201e43fd81a7091e08b4a93926b27163b4c002800721c2002c44098c70ea908b60d3873713d600dc0d38737197217743e287fb10b2102442789d10e9608b403c976103511cde01b8859091e1f143fd8561246a0f6c14f448f8f8a1fec2ef8dd887b71cdc6f041a7806e216403c898b2a4e49ac0d398791822470cbc98005000e3c4a0d3c03710b201e44c595270f7a069c1ed803710b201e44c5952724d6069c3fd95fb10921f6c5cc8745225a123c292877111023222424c079006e21644c595271d0e069c2e085df13ba10744248ddd1abd3a1e28b82511f2d3776afd8c892bf614944408ad1157263ec5328db5a8222bea6afd5fb0a4a542c4408baa99d33f4457d49dd8bbe00dc42c926b0ff64dbc3aa8005000e44ac870498b931627ac4c58ce91abe069c03c89dc9abf00dc42c87fb0f8649ac6b191c310a24fb42b54ce9931627ac0d38079131627444eec1a92ec200da4e8c5df0bba00dc8e1900f000a001c870887b13d6002a4c5c079006e069c2b0898b1ac627424c5c03700f2069c4c589d1abca06a24c5c0370ac217742ef829f0e6e01e442c87fb0f864dbc1418ea728fd069e0d3898b13a217742ef822d128d262e03c8389006e2164cd78560853f403c9f790e0834f01e41c4803710b21f0c9359935034e470c201900f000a001c8708e8727d5069e3e18859034e348420a9921201e21fc87041a78e8a1cbc8da900e806f01e40d39527006e1ce47bb898a80fb1ecc658403780f2069ca9387bd053e262c33d87fb00fa34f431380371b721d0c6ee8db50836197c0ef926108e900de4ee8079034e549c4c586270cf60e2414f87fb00fa34f43de8d5f1bba61e46da87a50cbe3a6401b8ce915b6669c56f4ce99d7e11d43d998c1196100de03c81a72a4e0a7c3fd807d1a7a262c33d8d5f1bba36d431387bd0cbe00dc36a864f036611d201bc07d034e01e4a93898b1abe3774c3c829f19d201e40d39527053e1fec03e8d3d131619ec4ee8d5f1bba36d43d286270f7a197c74c8389006e1ecc75fcb53146e504423a403796222b145568b0d14ee0eac5f9803710153a6631381d3035a1aec327819d096a096438a4ddd8f7a1bca4eec98b0ff601f40d380792a4e34f46ee80792a4e189c33d87bd0cd2357c5e789dd2f45377603c81a72a4e262c313867b0f7a18346da84ef2ae136d603c81a72a4e1ef414f898b0cf64d4c313807d0ff615bc2bc903f3382040cc6c80409abf1ef403c83892a4e1fec935888f2fc5348e3448d42946f2b54a738a3699d33f3c56d4bb5861e55a24c5c079053e531a10bc00521b241ac002821709310a7e03c81a72a4e01f43fd888317321f6c6348739176a055414f848f8cf6189c7dd962931be00bc652429f976a01e40d3952700fa2e6439c87fb11061f6c6b1848f0f4a13bc028898b053e2e5c1ea9960891f01f43fd81a711061f6c5da841b30f201e4a938b990e7231a41c4848f32552ed603c81a72a4e01f43fd888318d2358c3de8389091e001402680071abe1bccb5d86871e8219a43d0906a9317207c41190032a6d211e4d693808a4b1edc592438f92365672115d7f314b2149452e41a780f21fec0d3838f045606a43e187390c5a211c24a8ce8908f069c1c7807d00f208ac0d487fb0e721f0c426862d091e01ac4c5884711662ed433148478c5a50f439c8079161e1fec3db884716710a6e24a87950f2e5e74369829b001208f2674d79d0da6285c336498b8f8650f439c898a845701e411595549937224cb3b4bb58c5a1ce434287791c2a01b45c6c19303c511065828adb152640f452c406b8f8a50f439c862d083601aa115c1a7071e01e42208739045618a4c82960a88831eb40d38441091e0e3c03c8b090ff618b45da88478dee60748af98e68883069c03e985b303e0e3c03c848f287a50fc121879531ce2d721c7c1a700fa1fec5c6838f0f2a1e5c4238c9b092a1104369438f871e069c03e87fb19361cfc24a8d23179a55ac2bc81113235326e5c6841700fa123c67481a6971b069c64d87950f2e1e646da873f1d322e3401794672f1136d61c7807d034e67342478ce999d2251a64dc38f00fa069c2478ce919350e3e0d3838f0e7e01f42478ce92e7601f46da848f19d21fec4288947021e3bdc9d580512f0e65d4bc5438f80fa069c1c78db58f2e1e64bfb9787107e397a1c7c07d034e123c3fd884d071e33a44a38495179a4eaca6d9787102e08cc3664ce98ff61f0ca1e87390c5a105c426806b092a60a4bce93409813356c0c581ea97c719f45774bcb8f861cbc449884c974718bc66a496d8f8a31a44b68850834f01e40d3955493a322243fd8403077e214460487992e922e5c033496d8836612248ac125222523de0dc8e6d2d1d0f7612a823e834f069c5a181a71bb90e3e3fd810f082e215c3cb91ed0b4615ca0d3c48f00fa1fec3e181a711122144634840d1d7e15aa0d3c1a70f86123c1ee8bb5071e48ec47b900f0e86423457e48f78c4e27743e1841b285227422f7c3a507ce08a48fe8f868ab71b5c38f82291aaa) (ReplayFast.packedGroup 6 0x4a4618429f806e2d646a889b3192a2d5c57e90730a6a1db211ac235053e08d403c821716a620f4a564235842e01e411a87712d8a55523b8d08f0b2e2bfa11ac2352aaa08d410b80790f5a582c3e7866f0cee2c2453b835b0ee11f3e11a803700f2085c3d68b130b822c2c6a889b3189a582c57787cf16be1f423e7caad063a0cc41978a5914ee007c34b99070ee3189c1e787f51a1e3874855998126263ef43d29640846b085c2e08037046a2d6c5a68abd165e35444d98c4d29721dc433b8b45150e2bfc2348d0e8ee32bfc234976514d214ac3b8423589d6085c03c85c1046a1ebc41e8a9d151621146a887cf153626cc5488c95285614d46b28a4e908b20f454585c1108a586c4d98c4d152241cc28b85352ee21f4241ec59f0fea13ac1e7883d104a1e5432098751b12038a422c4eb0b82189c41e8a9d151635444d98c4d108a2a443e885172855211619283311b5a293c29a942a907b167c3fa84eb079e545c412846b1f7a51543258c312b96038c8178109057a531211ac235006e085c03c86272162167c3fa84eb006e0f3ca8b88251f7a5154618864b278a0424b204217842e2d2c01b8b5916a21c7459c85c11aa21feebef89b08edb35945334217a9f21db410b477186621f423b6c0790fea16644508c7928f5165e45085992ffd085ea3f81a70b3e13ac2e08037042e2fdc3388b3d166a2acc6a889b3192a2d84a3d8d652f92297a10bc5c1042e165c2eac7ab1565165e2cf84eb0b2e0cc43d5947b14be5f2457a4597806e1eac9608b612d6a480210bc03729c101e603c8b43042e01e45a28af70b2e423ca414597806e22c4a289482842f01e45a1807929f2085ca414235806e2d1a10bc037046a1f242cc87f516ca17042758217295e165c18594e10c0e45aca3d87ab241a26cc5708a5f189a4ca22cbc4eb2c72463ca0d85312ffa441c69b4235a8fe00dc45887f52ffa08d4696407980f2189c2ea8b5116a6165c14f45d58b8200dc2ea8b5b16ae2af457589c113663254626876d0f5a2c44a5c974f2c051db6195803716b60fc45a6871d1d22071c19594e92bc65c2c41e87d08bab01e431385c1006e165c2ea87710eda19bc01b86270b2e170433b87fb0ba6175c3d687cf16262b6c5568d7b14b2612453b8aef03ae007c3d78a9303720d8410f47fb806e189c2cb88b12b06582a3b6c0370c4e165c2e0876d0ee32c3c5ac8abb23522ba478389b31372244c45f8771116217ac2e985d71a3221148b482f301621eec3fd8aa091ab0d84a5547fb94ce29043fd8a85052e134609284d08ff7189c33f83610ff521165748abb0c4e0c745b3832715422a1433f87fba6261e643064771ab06547a3b6c6270b2e1fd42e080372c16560c45886010ba6175c3b68f07136626d44898daf1e721eb456d9849158a627c577867d313619f438e8e411aaa0a2c9b881b910891db601b94ee8bab01e43138597006e64b445886013286583a2cbc7f5006e13aca28859f1162181ca0d93cd08d651548af810925990a7e3d68b0c80f351fc03c94f9042f00dc9e682170c0e22c210bc59f0fea407a0d3c7ab166d01e603c94f90b2a200c27581a72ffa0c2c4119639231e4d842988bb92061069e2eb85d30b2a200c27585c1006e506c3038fbd28aa42b48c294e12046069c4e089b312262bd43d587b915d22a8468c974f14cd069e2328cff26c219ac412825904c60e64b83950080f353e401b88b12ffa575201bc2170ff6069c3de80370baa223442680792a4e49ac2478389290a15d414f980f0f6625b210bc7fb034e1ef401b85d5111a213403c952724d6123ca42838930f2085c6a087a1015219a214fc079034e549c01b888d24d61fec2ea848f071252143b6912d0b2e0a7c01b81a700f20e242ea9527290a15d4a63459780f200dc0d39527290a0e242ea85751e350a7e5f8862731be14e42cb9a0106010a6e3438afe845b0ca453341a7853e00dc2ea87fb034e08b402d873f0ee20a6c426422d853e069c03c822d2aa921260dd864e87171f0c64c422d806e17543fd9685045a0e2c39c8851128e00dc2cc968530c254da3b8c4950e7e00dc2ea87fb179a55ac64045df8e825812035d43d083201aa2eec67f21e10a7e2ee829f034e49ac5a1429f80f2177414f900f034e177caaa4217806e17543fd8007042d1cde3e2841310a1177603c94bb0bb91b06002800713451986539834514a917760d385dd00f240a22eec5df045a0a7c01b85d50bba19847649161128d19862ee85df053e251c01b85d50ff608b442885992d0a130c85183871a6d17762ef80370b320a7c2ea87fb24d617740028d3722de15c45dc8dd08bbf00dc2ea87fb045a21442cc81552a6e2ee4bb545dd806e08b4b42829f326a64b47f844d1852e072446a8432871700dc2ea87fb2d0a08b41438850853f0a7c03c94ba853f1fec01b85d5034e123c14f838b1689123e3e1874510990e2e01b85d52d0a19843a28ec8853f069c01b85d50ff6105465f8851168a08b63cb80370baa16644a041a780f200dc4439554806f01e43fd803710b2069c11695270f7a003439c862d109a35f4268422d845a069c01b88590ff60a7ca4387370e5221348a0963113b10a7e0d3803710b259642ee85df1f620a7a116c079006e069c51f838b045a123a1c5c1a7006e5964c2d8e8b0ac1069e01b885900f2)) (q (ReplayFast.packedGroup 6 0x655c47f993d08da0b9c1f198c107465bcc41989b71372258445f85f721661ecc56d816d14b142ce5348a8715d65e6456a50a386ca504491393ce821b189c34087bf33f20afcca2879d211a015c086903f01764aca086d08d00ae1e7444588970c4e1a043df99f9057e6514ca38711008219342538fb50cd2078ccab810d1009427e02d82aea11b1efc73387310de541ce1d5880aa0d70f0c1cb503f857e0404ad3503d8f7e399c39886270d0219a46a0903d207e2ac41a698b103be157c3b3864d165e0ae41a69973017623fc83587b3160941ae27b85032bd5043615c80bb021a23fc0409537012612cc020503f8f7e399c3978b310d02189c81f8a7b17ce2b7c33481c70e661c6c17783f1064e078c0d991f51f820d943808a5d2d2e02bcc15882ea07f379c3b390f0a07b1efc3f388a318fe2ac43f6836514ba02bc6fa8b3106be2b7c1f8831d10b21c6c41789b312260bdc0e3842120631efc3f388a3137a159a814c6650f1611c40f14e09a1ee38241cd50258fee16a418550238262052c0c2501f929e400e2c0854a9feb200c671424b8fee4d84125839a9fe33fc45584e0d9c1a59344174fd39fa65a9c7f8ca8b14a22aa45258aa6852b2d545768b31154a2afc56b8fe1219a314414a4fd3952e2b7c55883f1330933261638cc89f9f58fc0204fbb815e14844e946e98a6e13b4b6446e78dce1ba27d8c8230dfe37ea7d4c52f2ecd3e5e0dd80409e831e4c3cd92a89e7319343ef88269e371c04a2e429595da0e9481e8fa9323e29aa125c2c924f9021e1d7869f066a10d41258295059e2d540438b130a6663c444b98e098af229462b41698b0605a2789d1db161d3b265838b170afa2c9275fc79310493ade2c28b21165e15f45884eaf8fee208440f83c71bf5243e3a38521121e195a74cd10b241a3a2e01793929d031efc34487e89c9b443404e881b212e387e23285109c3318b46adc689170132dea088b4096d767fc24c44db82b6178a22bc943136214547808c6b20aa02ac55d83e318322ba2227c4b30b6d02d60208c311c31023600f836703ae634415694591ab601340ba808d04c60954130917f08c660cc44f8b6a811b007c0bc82ad06ce51646ad81d3089e0104bd18367011a02d2227c03f09b6070c233848682f3115c0bc844f0a6a32dc6bec08f1af932de1e78367196a60c415f80e29813023c0714b6b8a6a5552150cb11164215f4655417985420d9c04c81791c99133e1b3801f1812088222bc44f0a6a14fcaaa444f85420d9c00f80f1196e387c04e8e81089e115c2458489334612b4a48804088af1a7caaa444f889e387c00f868b0916133c02081b5054e356a227c05b05422dac0ba8367003e3a2c34f95251cae113c22b93d133793a2e74082a1003e0d9c078809d2aa93a06150801f06ce03c4047809d1c3e35f66be80e28bc7178c01b85e69cc312dc2db4e1f86ce02646ecc1791d013746bb780408543374415c82a11bb20d9c04e932d0a1a555c25997c89ba337641b382a124e6027499681750a1a5f2406184b31ba137ce3d98b209abf00dcad142a19abe0a8434f94989afb06ac15e83cf2941357e1508dd906ce007c6af80b902ea638c9398d609abf37646be8367003e023c6af42a19bb20d9c00f868b21de58dc6be41d783ae0a841104dd98a6a036429f83671bb214fc29a8def837251fa6eec893182d376617683cf2aa9374615f95569afb0d9c00f8e81091612240bc84ad1ad74ecca2080409abf005c0618d598356074410f4d37806e178c42940b5816a05d47264d2d8f362e02146c28d07ce4212682c6270cfa193265fc81f09621892659c4bf098a188a64cc09f160214cc2348cb31dae06cc4d7c4ed135d32261af8f2e99031a4c299930c97ef504c01280f5813e0d9429b932b01e928fe5b0864d00b609ec51f878696c319347498791147f11dc7d549d1912e0002463c3cf1136208242ac8991042207c2e4c5ad212d157e3df8d04851f2afc56b8aa5074a0f943dd855f162621646274215957e2bb4535832902da02bc2f58a49310a2d54a72821513a22b5c68598fb122e244c2e488e7125a03441479381003b2154463801c93a362145aa87f514d605b41e280a70b3e5ff441289d113ba0d8c3f18a8920ea4e04041892d11ca033a4eec2bb05ce47e404f89d984c601024e8c0a70fea0f142cf882509d612d47c78506842b62143fa83e31fc20aec51789f1078a029c08481110b3e13ac10a968124a620942b78b8f04b253a43898eb7096a0b943f18506934717ac5918f430b02366a4c5caed0bd60e24589847316463d0c2be8d9b10b25a5ca7287f70e0200024a0cb231bde029c27580972e0626ba46accc30ece2092422c7bf0aad157e552855f14d6244c4968eae907b1e643d18e1e8f9f00dc5634771832a1e643d186688edb18a47f18653037606cc96c84a90081165e281812920562e3cc45429f913a473211ac7f52da101e601b80792b760a7c5ac8b5110d221ac5968ae92d8a08d214fc03700f256ec42c88bb1be6085c11ac59728fd085eabc957480f301e410b823515762d5c14f8b0f006e2d645a885c1169635444d98c952d8a2bf43dd8aa116862aec2e080370c4e19f4a74970b1ab2299c333835d11aa47d40f1429f96a217045a58b572d8a1db428b829e8edb167c3fa80372c7241d49e694552952) (q (ReplayFast.packedGroup 6 0x1efc0f783630abe1a04605807d04d214dca63426983de0d8c2af807d04d20be655987b115790b4627582bb10062f1ca18977b21064612134c6810f7e2f9c03e8bcf03de65941b1855f1bce21642b3826905a20be41c48eb685f31efc605851706c615ec83f97a9004643bc4a082f915d6160456e84eb1b0a0c624a0c57b14d2160452d8d8513090be62bd858b0b020be43bac379135e250459196832311162e5ad94dd1fb90b4634087bf17ce01f45e781ef32ca0d8c2af85671816145c1688cb12d52162c5348aeb29ba63ea168c7bf0d02302c28b8de706c6157ccb2807d17ce41fc01182d10eea2d6c53588e39c4a2b5a3bac2d705f3171c71b8d4c85a3216452a8aed158202bc65389b312261dd48fd42698d021efc5f3807d179e07bccb283630abe379c42c85670b823c441348aeb14aa2bb42c580af15b641fc01190ef05a2155478189b312260be43bac1c705ef1dd433342699e221a043df8be700fa2f3c0f7996506c6157c2b3826916b629ac2c58329162641fc01190ef05a215546318ad684d317043df8de710b2325c3df86811816145c1b1855f00fa09a416bca5f0f6229a2168c5e109d60aec6458ef884d326cc64a8d9c83df15ec5e7868117763b3c0f78df5272a2bfc57980370f9644b20f7c57b17763b3c5e786810f7e2f9cb4b826921160c741b282d105ae29a45438aeb157a2d6c0b683f129ba48bc29080af18d624a447189b30866034448981ef05ed0b5e2bd8bbb04d20b4484583650d021efc5f38bcf1d9e5a5c2c082d71e862c8c5578a5b021a20c4818c5211c6d0b5e2bd8bbb04d20b5c84591eb173a1a043df8bcf09d6142c2838097343a407c31787738cc61dcc245501f89d6414477c805129d6475a16bc07d2dc90b46340807d206109a634087bf17ce2f3c2bd8bbb1d9e5a5c03e853305a209a457f85670a662c042c08d890a6e0b5c52a8aa914e62b7419680af0b8e13ac18c8f03158227964d989131ef90c6615d880329a6279216bc5811b1214dc16b8a6f14a22abca1885c709d6558c553880334090b5e29985370a2e35342e389b3192a59fa134cbbb0a661a043df8bcf0af63b3c03e857b05ae1e6c3d0862d0c5e06fc01f846f0a1e025c4ef8ef92f4e09a216bc66903164562168c07d0d021efc16887e306320b8c16b82611746497c3344319977601f416887e31b4214dc28b86810f7e2f9c5e7857b1d9e0c64041901f228218bcac851418d021efc5f38bcf0af62eec76785170a6e0b443f1807d0632020c80f82d909f21e9c2b385810a6e145c3e58dcf100642ce3d88f30a03f29a45758abd16b60ca4859431985d2512415e915885a30e8c5dd8533179e01f434087bf17ce1fa416f82d105ba0c647db901f007e618cc2343198d021efc5dd8be7179e15ec767969700fa143c8c490690ace14dc3e58319225b16046e7431994d22bac55e8b5b25d60c6280fd4cd33693b3e03e86810f7e2f9c2af89bd112e14cc9be879d1d9e0f5416f8815212e66d4256850e9d9f225c9be879d104e31c4383809f1d9d2eee5e7901f1775444e56d8aad14b22c4c56293791605407e2bd803711163adc3f8937a9adf36dc64b4bbb80fa35bc5dd94c69b4f325480f4bbb8576225c3fb91d5078a2084638830f025a2eea6b7cbcf00fa1a043df8be71ade5044a4b90ed310a3d0c8898da7222f2b7c55898fb1591369e8898f43292e445c6d3912b95c21edc56d5117958a2a9c56b8ac1158e21b42be8d9a9b4f63ec556816d31f62afc557886d1a3e15f46d3511394b21edc52f50ed80fa531a6b7c07d1ade0d942af94c69adf2f3c03e8543137a531a5e7c6810f7e2f3c6b7862f255135be3df8681114662c46a191590f36335c6b750d3873e0e640aa919e9fc30f8c1cc8554979f1a043df88a30fce14bc6a198b100fa2f3c8ac879b19ae531a6b7c07d0f7e1a0445187e70a5e531a5e7c6810f7e228c3f487e70a5e350cc6a807d17ce002415e862f0cc619a43988d41038e2f3c6b794c68aab3f842aa964ca19b2b2c3d88ad49e573cac55e4f099e122d6a860c5cb106d35be6b782eb07aa425c81ec4dd336935be16f80a3026e209a5e7c72f0e361a043df88a30fd20c743f3852f0a72145cc5898d500fa2f9c3b494c711d631c42d781730c4217045e78cf795da2afc53598fb15ad2f3e5618555106e26cc48990291555262e417882d0b96043655783f115b901f634087bf0c4e04340d98fc11cce1d9c3f3807d0a7214bc5e7407d8f7e399c3978681021a47d41a6862703663f043b387e70a2e1c04377871b0e062e5436a8365063a0af4328994517ce5a5c81e807d0a0632648948e0d136226e44b788bf0d5e33da03ed69700fa262c04190b30b8e65644d988e5192a5bc43d98d6f155942ceb4b8abd25d65374bde922f11c5262e1759129074632c470689b9117e1ecc859407da92e2d6c5988abf14d6262c03e50298aaa0bc2086c6270d021efccfc82bf328a0434c58846c906711c4665446d8c4e455c733410d8c4e1a043df99f9057e6514ca38be7112e228c08687a71daa01d403d846d0e2201043268467095a20cc8ab902890670afc3df8c7f069a150c17390a332ae0f7a236c8a3112e1a0431387bf33f2043476a82bf0f4e13bc75b888b1e8601ec03a8859328a2f9c01e8e670cd240f4846871b0e661d9c0f1864d069a) (ReplayFast.packedGroup 6 0x1d5407991bf0bc6319429993950912500c21284651ac2252c27586f51da6044c80f4ed3800e001400a8fe70a0a447c8fd918282271ffc275800519c6142c094953302265e5c90a4d61800e001463296bb0d320054299848521c23bbc3aa93952806122c26480f3237e03bc91f89b712c24ab49004c6581e646fc0038005002a5aec2428eef0eaa43844f38c650a7e460c8a38ed298cb001c00289e7002a5aec24290e10d323bbc3aa80f3237e03bc6b0848b211a1324a938df51456500c2be886d18ca48fa8fdc5c7274947b62e18d9a9e0b193432a87950f361fa416e88209ddf3bbc509835f03de251a777ceef2a0a5aec71ec53318ad03ce07988a517f21a64b5d40f3800e001400a80f3090a5aea079c0f323da460c3aa90e102da001400387c11e0a3f9c0268bdf142603bca01886d23f6171c3da89df001e0c6c1f1842318d6475471e89b6a3f73f9c0268bdf1426225cae244858a7212128f6c35901e64772769d40301e73b4c4a340ef81de47b48c191fb06ca284c3da80f32b0a03bc28b8007000a48064ef89bd128d47f62d48da2a3f703ccac280ef0a2e422c4a351ed81e6561400280070a2e03bc00a85212d76121487040f381e65aea8eec007000a1f04cb982c1337103ce3a980ef0a2e001c002801501e647748f687e1334622343a68946a3db03bc28b8251128d4776a8280ee81e703bc0798c3f128d44966408a02a1fb244c496843281e703bc28b8007000a00547f3804d13ce146428e90e12d76460c242800b21fa03ccc3d816102fe666cca894110eaa46fca938bd520220a5c5159403064e172c43583f1192e3e4421950fd81de5aecabd80ef000e00144f3851d23060d641b680150a2e5aec6b08ed1a2de251a657c5cb1ae9121634c90fc81df145c8078007000a3b4428d89e70a46460c00a96bb1fce449424291dd195e03ba8eec09d1a014496003800508d2449276dc4d91db5476e2d4850aa3af3dfc453902b06be1fba8e7c46900a201540298015239e14b4a3c8488a39f014402a8053239e51c478d51cf80aa014402991cf0e16406c4a351cf80aa01440298469002a1394a3c84869ff314b42d48ff8a39b00ec11991a29d37227c74d51b586c607ba2c5cb2f0bd629a4290839dad2e162a1cbc39d0f3e0e5a716c5a71c5937ae15c931296d737ac5b593f8a3671fc493788c7231b381c730517fa7ae11628b7c7bf0c4e3ddc8b6d2e90cd145663cc879506b64c4a8abc7990f2e027c8e75141879e1c0444f88208f0b12cc175830f0a0a16da362c7c11efe05fc3c2990f00b21b12896d12d14c21474584512d9af6298286fcabf162629ac5768ad721671474c7d4fdd8f261e64b964fa38f8231fa7a0c7c106ae3aea77cc8a70a7263da767ca29006e2922700c5c70b862afc01b8aae9bef1ff4ce44da79f4626da6cec4b517a135be8af986e9a9b056c0794d0d896616ea658c52f2159322e3678d3c96d7138401f82ae91c71fe46864775807616ea17bcfbb14bd0b461c48f4283df01f42af94c70abe2f3c03e856705ee499c61f80230d0207bc87794910f7e157c8d38bcf17ce0b447a194dd0a924cbc2e085c715da2afc535877511c50b4617b908b24ce1a043df87e910b2145c2af91a700322f3c5f3858b05a22bb455f8d9b14d5162e2c58a6885a31a043df8be70032157c84585170fd2216493382f7187e008c0f7949100fa2dac2fb82d113663254631c7b10a2a297c0578ab285a33c0c6358c63021a13ac99782d110060fc4d0283190c5a044486f4c6398c648fc6454b6b80fa1a043df8be712b230143d8917c85ef07bc9338c3f00461a043df87e903b20bda0f7cc3f179e2bcc3df868117ce30fc56c87cb0f7e1a045f3807d179e006484591a70abe1fa442c9267187e36840f78cb11e86145c5808b6b208a17da5b5c2b912ba25644728c95180a20c41f1926111fe077c0558cd51d72020c5b54cb18a2e32c45988aed157e2d6c4d18a6a99633d0c6588adf156235bc58a4cb18a2e373c7a18c631b6e65646a6871b2862198a645c16d14a1318e5758a551552369c6b2494195be2ac452e8d0b159107be84592670d021efc2af8bcf00fa2f9c0f7458b95d6162c55e460b8aaa2cc45768abf16b629ac56b8ee718c507be6d081ef0c5e57620f7cc3f09d636843df851733f219a415e94d303be3d04174880315fe020c85940d98cc618bc80296732b1d00660f7834d00fa03643058da112824014340801925ed2dae52d8add14f20cfc700494183de0d3403e80d90c1636843df9267057202f418b801983be0062305c1ef069a1a0415c93f503b24edc0ac93fd0ccd03660f7834d0abe469c15c86810f7e15ec5e7807d17ce3adc3058b6b01b22e049db894100ee4f6a5b5c7a11a72197a06cceb707120ae41a687bf18fe322c06c831711fe2dac0f081550845322e15c834d269a551c7a08cd496d71efc75b838905720d3418b88ff03c2077c21199550031182e5e781ef069a157c75b8389234e0ae434087bf0af601f45f3984119c225044c28681179e15ec0f787bf069a0ae42af8eb707122f9cc208ce1128201f42b985710f361ffccff860b062e2dac01f96d48c170ae41a6807d0d021efc5dd860b03be05649304bbb99aa01bc9ec498585720d34a748df724c223fc0ef9868928334b49db85730aee09a626084da83df))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9c50980a293cf29844f38b4693bf34043eb89bb071228ac49188971106226c63282bb078a1fdc1b1834d13be0bacab48a13b14e381c1cf823b1425279e5848ab5228e2c9a4efc2bb078a1fdc131927f037e28bc1cf90d313c606440aa803d1c0e1094369805b092d1f5e4ef8a2b12461c3437b83c5057626ec1c48d0118ca1fdcc53912f30d61f5c2788bb293bf00e40d98a12937728ac4918d01078a26ec618870b013e277401c87e30c9614424ddcbb51456248c680889705760f1472889bb1d1e3a744ef80410e26027c11d913e93bf340463284b5096258e44ef802113ce1f842464e9d9a02248c44b8883113622646328e9d0e2612d4b1c850713be1e843cb89e70fc23e8c33494d09d3b2e3c37e809f24d93a3e15d83c504fa064c4ab913f013e2e3a4ddcd01112e226c4dd8c6505760f143f187df0a660b944ee8023031a49fc37e823f04fa0882728cd01176a28ac49188971106226c44c82bb078a1fdc517839f02aa394417389dd235a12ac25a84eb0ade58e4a7487d5084a3baccb94e5185760e7c0aa834d23d61f843f1842500b660546b084eb091646b4711cfb70a213586283850b096a19aa5daca2b1246340444b88831136226463282bb078a1fdc01f803b04b21c34bd489dd145e0e7c4f18021069a1f843f1810f2c721094237805b334528ae680888305760f143fb8da1267228ac6fe822f142528ae5158bb49a030f143fb88231ac2340401b8da18b3e029a6b0c3c50fee208441184b712960aec0048d611f7201048798071263d358601d8137227d34061e287f71042208c25b894b05764ce412c8dfd00822ed409b818d227d319615d83c506ca0b9c04782e523b20e2404c89e314570634509c05500a6014400a49e385760f143fb89e286331edc58b405d9136017456c941115c5017644d889711062bb444c8adf10b22954895831915ba171402e857b1246277c4f3834d1552284c01e803b1c0e027c89481bf20626452509c89b11062bb444c8adf0b8a21647ed882d136632547dd49e785760f143fb82e505ce368493f809f13c74dac51749df85760f143fb836327a258fc17389dd012e027c37e90f3022a015c0aa8979847e28ba18cc3c5113644ac15d84eb06320d8c4bc82e68633226c89584eb13be1f8c6d0831893bf13ac44d907512f3025c18cc31915c501763fb83c51136226456f888315da295489585c515b225e44d98c950a660174a928fbb155125e644d888315da225c573885905761fdc6a88831129a2b9457183e3178e64543df868713e201fccfc405d8a42171415d89b31362325449a8fbb1d72153455480ab01ee0d345ef88ff073e30fc0c9805c92c73cf4cd1494d95ce3544572862d15c5252e15d83c50fee20844118bef18621c34096830f036644ba4a3c35f15b1249e5618a5715de42cc55548d391061fc41af88c7079e3734937892711a627d429c86a4924f0f3c3f888c706be220c3de93a91862191cba948d391a611743ed81331e4d234e206840b0efe118c12f82b090ef1fcc463475587aa20823a6caf50dae2be237ace51160d001600a900f2bbe00548078007000a1eacbc996bb0f5a473c4f346f3910e349c2e488208d831bdc31490468b9b1f0c210c67f084101360268eae8247172c09144d1971e2092079c7f1184d03be6fd882681c70ab434e8e22815300548078007000a02a44ef80e31a0102a600a87a9201d01364ed8fb0802b251c005c0a900161d543df801510b23192005c007000a1efc079800b002a220443b90e113be02a4bb398770a7266ea00ac007000a03cc0058fe70dea438437987550b9a500c0268a13333646fc1f8801513be22640778963128e1efc691901124b21b043f9913110a903be37a90e1000e001400a89df11321734a0186f30eaa3f9c0268a13333646fc1f880ef321a28ac2e58e9f136632546b2918306ca3954b5d40159fce0134509999b000e00542688ed12b26134600a90110b9a500c37987551fce0134509999b237e0fc4003800501e6002c4b18979226e1efc8ba8e9c802b013450986f301e6001c002801506c64524ccc404d8dea438402688992b8901362e694030de61d5437a90e1000e0014079800b1fce0134469901109a2278c3e091dd22ea1d34678894d238e5ccc18d474d93c60d643e0833300160a5c4dc88bf20ae25348e3831b07c642744ef87f70c7651a2268c6f30eaa234c8088333000e0014079800b052e1734a0186f501de249c1f8950522ea252c3a68a2b1d3e32bc76989b9016222fc268474d800a001c07986f521c254142e6874d28d235bcb7e48d3aa0a234c8df82cd0b9a500c37a90e1000e0014079800b002a3f9c8ba894b23060db4cad853d2a45252e2e694030de61d541f88e8f0e8d234e2e686f306ae47722e6c6f521c2635c4a58946871f03f40b183e90b9a02b41c788d292971bd4870888d04a25aea379cd611296373450986f3128d1d363a689789da73ae42e58f949ac31bd4c6b90e08deb03cc0038005002a17acb5d894b0f7a251c34399a30dea1d544478c6598461bcc50946f5929600dc5158007000a5aec29989e70afa14fc8c185c301de3f9c0268d9b0f761bd24a5d6bb000e001407989470f7e1a1c3a646f593c62f7c50946f3800e00143df86f32df9044e204831081e7001c00280152d76121487086991dde) (ReplayFast.packedGroup 6 0x75e051835b0436098c0dc8713271212dc0eb879b18f1086e1e7835b05da0b9404c879f18f212dc02082a70446037c23141d7879e0d6c13181b903ae1c4c25b806681470f3c02a835b01460afc10d82e483af075c6f78e8308b537be0a791b70c19075e231845d03fa477c33240a3879e028cc1880508147075c1e7805501464f9c09791d31bde305c33f8e069bdf0f3c1ad91d318f21e6c3cf90d12626028c70397cd182d086e10d8dee83af086c02a81d70cfe51fa90ec4ef00a1456615f805083af086c02a81d722b251fa898caaf0afa2ac20ebc3cf06b6075c90e82e730620afc898521d83ae2e3c04997db03ae2e3c04983cf06b60b940d5913083af075c44f8889079e01541ad820f246a189c989420f9c0e61fc38941d7913e222437e9235007e075c02d86fd1dda08fc38584b1095612d401e88a100aa086c2a2880d102e222442c83cf06b632d417298a7014643cc037940f243a48e4107848c83af015410d870b0dfa12c425584b5007e00f445085451112203440b889f10b2120c0eb52358f460af415f96ee83af48d410d835b004643bc0eb823f24721e8cd095239abd20f3c65a98a701460e7c03a9641036238da10dc7bf0d12497202ac35b00aa3f3c25a84b72472086c1e7805305c9497644d8c22a4a71c745a852418f562c5a10dc0551f9e12d425b92391a1e0d6c02881d3035618bc0ce821b0e1e1ae496194f884371a14156821aa473025c276850ea46f1ffcb2052358f8e4ffc9fa522785ce0b9404b805383560146028805298c71ec46318ab331b62b2a7e7c35b1e5e4ecc7e740558f461e6415e82bf33f219fc34282bf057a1e7c3cc87a50f46489c387956d00a701540298004a44f0afc15e800ea43b01648db845908b622840c14e3796b2299c58f8abb15a6172c71b8f00a43712d428750298a8e144279dc7ff020615da628cf3b18a240a290ac09f0a1d48469b2840108bd480629e8034a3bb1ccc3988004a3b3340428e8a5ea39f2b345718ab51a1629828e3c88f17f146fe52f8673149946ee592867314f546b658b867314f1460e59d8673150d45e63da8b529e7b1fb49d18f3ca2eb22546195149869a0d7c680512b955a2c0c5628d09218b355c74f5047a2ca1fc49a54f0b8f3a141c285846516d3027c02048bb91762b043fb904691772b648628ae711762da43d487ab0f5e1eb45758ae1151e2b6c3f8846915da3c2c89587d10cee2b8c6878a72a2572b643ce87ab15c21eb456d851728562b8a785cf0b218a2b9c45d898d180a464457287f3208d43163cd87a90f561eb45758ae115b63c6c56c509d9d3e2bb245dc8bb0f5e2a3a84cd09921d122ee5b48aa92256295484e8aed11764c448dd90c511d62b742aa852322f132363808c8ca26f062c0f1512ba13a4c448dd879d1e3e1eb456d4b6996d22b6278fc09d0a62476a5b4caa91e3e2da49cd879b20225b0288fc9b11d3d438674f8be91d7142ce99797c8a13b1fc4823c7a915d53d9e576803715b9275e20c841b13ae00124a6d52b0b8e3d9c4db882d129a1c6c82c8ae2a063285c3694f678b8e2b6c2be8f66a0230d8400f8697215e47d4c838799057e67e2807c5a9104531061b38c409fcf147c2fb4fdb8d2a62aa7d8c69718ed369600285d91b493e563de88d318453abe3fb8eaf186216bc1e488229ddf0d7c45387ee85a71a4c892846919022fb48f5848d0c22412c28887a105a53b4631486f70fe63a7640f864d1d1f12cc6524e51883600126c4c7f3104616bc7dc4d038da21b2c26184969a032b84c7e8aca98cb529c42784c510a113f66fe84fd26e528ae1af8c0c93cf12d428349df80b610924ddc2bb078a1fdc1cf912f007600fc12c85b712451f5e1a682e680bb340444c8883176a3d0c3eb889b10b2319415d83c50fee01744ef89e713762b745718627303201fc03a8d8d05ce0f8c1a68e9f17d25bc24f3c7d71a020aec1e284ed012e362417381bb0fc637f428549bb8fee0f1415d8c651a02226444d88830fae2ed47a1805d13be002444b885913ce0b9417381bb314e01d46c6912f07c636fc3e089ba93cf0f1415d8c651a02226444187d700ba527c004834d0fc245bc4f349df90b22cc45918aed14d62d1c29086271a06606458980750afa0b9c6cd834d157d0176680889911062ed47a187d7112e226c63282bb078a1fdc02e8a2b07c6277c5988a6b167a6224681c52110b213b404b82e7069a1f8c55f850b0af6366a5dac7d700123404441889b014e13ac6d08d85230a5dec9208fbc94571f5c00482bb078a1fdc4f8807123e244fa4efcf4310b20aec51589bb069a0b9c68181c713bd26eea4b89bb162a29745588e371d3d26ee4dd8a5b1606451c5574a2b8012216415d84ed012e3624173913f06c60d343f1803f04c6095421b850b21a603dc085857b084a016c24b86cd32ba28ac5da8a6514262ae25dac749136226e449a88bf1766153453c4bb3a4b24e0452f4a2b94c62adc509c5211b35277e15d949713be2c5452e8b2b164a2c9c74f89b311fa325428a8d6501562ac41a693f105ca29ec0cf82970ce60cfc0fa49df857626ec52d8b031632451c557834d061a4fc417282e724fe67c24ddce9f136626c44dc8c95126a22fc28a80ab1e9229645868e3b16124e0455693f114ed1f5e680889718ca0aec1e287f71456248c4dd87d713be)) (q (ReplayFast.packedGroup 6 0x28ec577491f8dfa21dc56d805d158a1fcc42a862d007e00f496c98cb0da21b2400482bd2ad2089438d873907462c4cbee83eb2c9220ba482c37f0aa6241448f53c18c5e19a29d5c6430a1d26be4d78b010a660bea4d7c9af275613ac16693c131c14f168b984c30d954f063ce86290dee3fa432698cb13f645cc2618c7a9437286c3568b3d274a13ac4d793c10f6a63d45ad53c1847618a4326935322e6289a9d5c1ad1fd263829d2c801207236fc9c7c2c900a14e163f687eb0d3222ba4d1c8790a42268a9bdc7870f12135c8b996250d991cb600497a30cba193a395c72b0e5a00129bcd2c5205d27b633d89ed17e14dc644c881e93bf01644ef4f658f7e3d929b5c6f10e4e4dac5a2536f85760e7a9b5c6ef0e4e53ca9a9c79d0f424d2636584c30da14d0636586d30956125a99cc84d109e28cc999c15d00094cae259850ca34b200420791a4a647026c09c850aa6370a5c33981f4a1b314dc1b2809d01e12eee1b58c0c930b1efc2f5890b130a1a2460580870a8526161a68ce11ae201749a6898531d5243e5448aa500ba2b5c53585270f7e13cc2f5890b069a0ae448787f519c21e9c6b894d3269a18b44c28bbb314e436447f90d780b2016c211490f95da0a5c0b685270ea617aca728b231e8617dc4ad8965126a22fc2a689fd06f64e02485c05d0bd6437c10a8f42852b021c580424b8afa2c8a043d33316264cac98d8aa526662c4c9cf8abf0d3e14ccc78889b15da0c7c44b8b5510b24c8c598836d143629ac0578295010e58e483a8465010640ac48783e30495021e598816d015e148418f8b231e863eec6cd8943129232542c1890b123222fc4ae90d707de021cbf7533389e6444498dc36326363a045a3531b86c64c6c589932b987e2d1a98dc8991662226c1b1805d09e6146498d8f4324b628ec98b8214a6370d8c279889b26362d1a991c8990a7263c298dca3b00ba437c98bc69f27e24fd40ec815908460a1c3334b8997124eda989c89911062c142e28b12a3cb61fc3aa51c99602145421c8bea9d631a2457b420f8b5a083a71fc88326bd00761c485b5003a206c4418859262601743fb857b1e8638fca4b911123021eec56d8b05160629646cd816d1d622ab28c0d4971526293c54b8a95151e451c0b68a8b1d6317dc160895b12b224d460291809c7f0e242da801d11063d0c42c931300ba15ec1b691c915262a5c54a8a8f154a146471f923f1d3e2a2c54d83e31d6138fe4d989b7192a258428a85f7015638fc54851c986da627451d87bb15dd395e1cf839902aa1092168c62d1c8d00761c485b500ba0074b8c801d071216d402e82d1129a66a472b91e5071216d402e857b0f76293c54a91639ada3eea72bc3890af616d498982d1129a66a41b68e5730761ef456c91c916022bc47a5cdb7247d00761c485b500ba4c4c168894d335207b45498adb155a00741b68e811611007618f8b05144a525c52c8e3b1aca05b44a488e9123203441f790d7003939ce57d888115b125364a68f4b071216d402e8e73262e2bda739d83d23c939763e09992929b25347a583890b6a017472e4ba19742458a667d31b0f76625a4a6c2ef1e960b4498983890b6a01743fb87bf0d123a043f3836d0a86253498e8ccf1ce61f6c3a185e302ae4c8c16393299a7e534a991c5b50fee3ab298fce071041333e20b8415000a1d0c776941918d212f4a238209199e121a98ec6890f7e2f6298dc7bb1b362a3a4a6c38929ca444498d9719129a325c7abcf5713614c6e3dd8a94a62f1efc3448e810fce0db42a14f4b85a24c4c56d95fb15de2c142bd8e57307a2964a4b8d9b15590b461c48f4b0b820e242da805d0fee0b443de8db110a20a1c20b80050e863972989c3890b6a017447c889b185e3972988d36511364f02980c5a12a4d4bae1cd9749025a0102974c52f251e142c971c09500a133f61df8cfca5af16547fa52c39b0a014295fc34d23ea06e495c87c1057202f48ff52b98f820ae41a691ff00ae05640f29260a56747d415c95472db64ac63138cc70c9e12d48f952adaf9a060a954c80104765f12950c8a930154a769f180572e794a4627680510f421aee23486ba851300140ee82370e7a0a22790c62f03ba3c843325273ad7e2bf280cd5e924e64a44276805103662bf433e9018a52349ccaf4851728562bf2939d2730cfa5afa947d2e527b949ceaf4851724e650acb5f527d8c9e19340dd846b008149ee04f85ab0a1549ce27680512d7e06cc80c526d94d61c74531461190421844412526b9bf6186c967881f09621c4a115c22b2c5d499e00281e32e1948e613181bea3bf18b439c903100d91c661318718a3a7260c3af4e83967a2c942e28b169bdf1e641724d7d83a606726b5c4010731302639d821b8e7a00120ebc2111d050356200800481470f3c05181d701aa1bf45c786ff01325134c18915883af0f3c1ad82ad113e31c460b81332f9503561ad83cf01aa22240eb82e7300e48d20ebc0a300aa02646be417596b23b4c58f40d586b6028c10d83cf00aa075c0ba81d927e2546cb4780d525ee084423141d7879e00dc93784b703ae04dc8558e0683af01042db82a7276105d605183cf06b6075c33f8e0718121e7c15d8c79096e35ac02082a708c6116c06f8175236e013cbb74c0986b6028c1e78cb505ca014e047805284371e8c3178c091969) (q (ReplayFast.packedGroup 6 0x3eb449a896108ce40dc2fd8ca520ca1b5411381a111dd1bd656d8a93074a2c3c58487bf1baa189c556913d1cfe27e2278cb0f097e110458984f11d123832278cb09161e13c458786f5158a0174a6382bb1612189cca28441162600dc75b8b05097e2c0c1078adb0ea62964a4b89a90b86366cc588aac9353296401b805d1d6e0aec5828b0315b6525c2e18d9b1dde2ab41d1834d188e629c17346f5960a110458980371606083c56d8b09161e0de458586f514b205b457793cf11062c4475b86d920e626a44b0949719551bd65878b0909e3504457744bf96122c3c3438aee8883083c56d8b09161e0de4585871d10d627b44da8daf088219ec3448b070dea384453b444199f627b44dc88bf1366244c1078adb161e2c243df8e791baa2a4c22088992ece3abc29e8ac5313e415c72e8a76888339e4549820f15b627b44d989131baa2bbc9e68a7706662c3c1bc8b0b0e3a21ac58487bf08822b141c48b0319f61fdc5828627137222fc41487531eee684c33484bf25fe071c2338caf19fe4d845569391006613c452c807f21fe4e029e6cb0f16121efcc8f8a591a3248ec5564e7999f627b44dc88bf1366244c1078adb161e20a458487bf00ba39e444c8b05279a2bba67dc9ed13663254489820f15b62c3c3a98b090f7e11d4a63867b19f63a1c52c8d19155a0d34c848aee9d0f0d9429e92869cf33284c588a591a322ab267dc8290f7e2c1445785c7194262c47438a591aca2ab24f6c20f15b621ac587837916161c746788d51158a0e2473c420f8ea62c3c58487bf06f22c2c1078b130e3a27b433d8cfb0e922c144538c2317f211d46088eaf16061d948604cfb961e2c2467d9a1b15dd33ee4d98c95161e2c244f6867b0ea6083c5898cfb08ea226c6088bf117f22c0c28b8aad1c763ae267dc9b112de2c3c58489ed0cf60de45858753041e2c4c38e87bf06be272cc288b1093db2c3c58494c71baa0d7c9c38aee841f2c3c1bc820f16122c3c67d89ec841f00dca638dd50fe246cc5ea835f079e49bc10788c693db223c3df867b13da308c23a912b8fe227d267dc03716062c3c4478b090f7e1a1c4e78fd1238e1fa46118b05063a375467d90898c4e39fa808c7f1110639263ed884f1c7f61346f7c4c50bc531462e193a71b3663ec589857b158a1fc471f4bbd81ce0bb243bc7950f3265121bccaef1c9221dc8448475298e18a41bc93b323ee2b145de8a770d262b6c1d18b11318229646288b051bde1fa4a4b8eef00fa222ca938b131e86558a777ca5915b62c140b68b112e4a27844578931006e25845818eb7195537be43b908908ea0de48fb93d115893146844847510ee0de49d98adb298e18a48fb8ac5177a29dcc608a59067e1a4c58885391c1a3e8c3f38b13155a21646284bbd86c6642cca281b9273a40443cc990917790de684494c708ea4f7c577853906f20d8c0dc8def1d750de67248a7727be4224a6393ed15de1a4c29c8e0d06f22b141c48b0308ea3bbc56d8fa3155a2c4c1f88b1110c2667c52c86290fce228c5868b09195e071c6dd871b2ff620ba706c7bd111a1f9a1bcd3df27da2bbc29c908908ea531c3498eef15b62c447d1913d06f22ab4ccf86291626218489587e718a3228c586829717e62c246288929038e30146dd871b1c1944ae55687bf1c76549c89553eda7be4224a6393ed08e94fbe7cb82e4a7db14f41b2928716114fae4538c22a7cf06cc0284cfb955a296467d93e39afe3eea9efc877211211d4a6393df037601040d98b1122b24f8c1c488010b6b16d402893b9012604141738d8d02760d7cc5e53e3837601040d9915927722b14028809305ce0d341af98b4a7730d949dc53dfa112531c9ef8f898c521bbc7c453df961a4f8c9ef8ac4a7c72c1484494c708ea21dc75e8801325e47e415d912915b62964c53831d069a0d8c1cd8aad14ee0f8c9c0892d122638ec17953dfa11211d49e893dd85da0b9403993db857a01429e8c34d06be4f429ecc45d08c609e415853d196220d94c5a5089a11221dc8368dd5212e4b4402e8ac51b122bbc6ea8b0316124f3e58287bf0d0e3a1c7e898b1184629645568adb278f170cc7d506d8fe618a437b8bef103e04e4020826120d9422657793c70e36422458453c795de2264582889b15b6225c5868883162621649e386f7279e37529e3caef11322c1444d8adb112e2c344418b1310b24f1c9e7c05d158a33c44d989b9122622fc58493cd96262b6c56283eb282229649c08a77262e627a9e3c899112e2c34577889b11062c4c42c88771baa1a4c7f493c7158a392422053c7a78e18a43f9838926c2125c81384c3003a27ec365444195262b6c1f58cf1137222fc82b8441317229da9e3c6290fe61b44c6589fb26c20074813487790ee2c22989c7f30dfa207c5dc84b30d814b6634980b4a3c3176c00251138b8a247e2a591e1105921de43b94c70c5a1be433d864d08ce2bba43bc7bf0c5a1bf43f988770cf639ac326864f1da21c6c39c84a710b2226c58986d1123e2b6c4fd8a931c3219a455681c7063e65f243bc7f30dfa1efc316803f007a375402e887710aa2b1456d8b05123e12a4248849317722094581885911060e8c9898b1320aa0fac4d989b11226246c1be822523461cf4002956d0f4a34fc028807b00ea4b64174831d069a0d9488952d9958a06fc16e93f1313e) (ReplayFast.packedGroup 6 0x11022afc0990abd1db644e8dfb336a209c26e90968ecb34ac6948885212e12cc2578655037266d22f8cdfb1a4d157e1a582e6897f1e1441243f9806e221c2db420f879e27d4450879b104e0de46fd40c9810a1f2ca3f8e6f2c16083c58680c9160a21ec1fc8adb079e12fc37b80a30e1630c43868b0b14ee19dc2f8855f131a30143b6944d17c61dcc02881b323ea5444adb830f0252208c9378443162627c43b291908ee7028c61887cb15de0084ad2864b0a8b1514244476d810a1bd4b05455f94ee157ca2686f5857a45622f8c20f161a0214b058e6f07f22b6c25f80a314ee19dc3e5947f0e1a1c2c0648b0510f61e7c2f8944d136631342af44bf810a1f2ca3f84bf1a0a2bba2f8c7f10fe61fd45898b0b160617146a844bf841e2c3404287cb28fe189cb0585dd14ee19dc73783f915b60f3c0648b0510f612fc3cf87f10fe61fd45898b0b160617146a889b3189a157c1ae8cb505ca023c9f3455f8f9657a468b8a58897f189c2ee8a770cee0f3c582887b0f962084412888909662c4c577867d06f2193c0208b97036604dc0968b0300a2546c2e282bf155a513465a832f2bd2110c3e889f1131a574456243f9810a1f2ca3f8be3010a0fe458987c30f9651fc3138669097e021421487cb28fe189c737960b038e157c327870b1862425c2f78051057a47d40ef94648bdf0afc04982ea8abf083c58684bf14ee0a5c04283410cee0324582887b0f96067c0fa88bd16be300225fc3f9162600dc06480850f9651fc3138e6f2c1619fc2ee81b90dee17340e984bf158a0aec4dd8039215e629a25fc0852c161f2ca3f83f9162639bc313867f0b9a071c2ee870b03724e74556832b0dee2c2c36a87c31bd224444b781410cc50fe6214820f161a02140648b0510f61f2ca3f86271cde582c41488b11296560c5628b0307d6306c4d989b5137231346d788bf097e157c53b867f07f1157e43d867706820a5c5e487d10be210ca278c94b0fe61bdc9678bef000204e43b644bfab061c6ccc387f30dee1b249678bef09523e72064c0850f9651fc5f180c888832084411870d1bf5032604287cb28fe189c737960b06f237ec0648a770bba1c2c84b921907f30214b058e6f0f9651fc31385dd01462b6c38581b9273a2ab4195820f161a21f437b8b0b16260fc48c889b312264c3c1fc879924690fe631390af1c750a4e049805081930214737960b0f9651fc31383791bf6083c5868a250cee032456d9095079e27d4450926f00ce2c2c3cf882716262b143858c3110c6661ca26811d2bd229641a287d1131e26544c6896f1b5e30148e88293105e35441fc901286f31c3442440c9841e02143e5947f1cde582c064870b212e0de490c8b1286f3021473787cb28fe1bdc58586d5161a21f433b960b330e35544bf897d12de30143588cf1105e0894beb8ac48193083c5868297010a21f41a086770f9651fc3138e6f2c162894326864f1a4e248c0cf8b13158a0fac1bc90271616661c8c889b3136226d44dc88fd189a25bc6d788bf03f61f448e88293024a10cc45a80c924c90de61f58b0d010a21f4737960b0746425ca1b84a7125624a448d8c0506fa33c4112871b0d9a661a107c0850f9651fc3138e6f2c1619e43808c8d328e083c44e8dfb104e0f3c84b8cdd3369083e04287cb28fe582c31386791cde1c0432781b3191a29dcca3820f15b60d041bc87970f861f1c5899a15155a26cc489930f22d202ac0e38aef0cce02d48ee838fa07e01421bccaef010a582c1bc82b90f9651fc31386791cde1c0432781b3328e323405a92f900a2024c173834b00420ae404982e706963c5c33491dd060a40fc3ce85450ee620821bcc0850f9651fcb0586270cf239bc380864f03663234236420f810a1f2ca3f960b0c4e19e473787010c9e06cc646864d113e27ac8a083cf0f26209c25985b7026e546c2364085961e2c240428b0d041e43b423a420f961e2c240428b0d0d021efc44b89bd041e66fc5f38bf91baa189c380864f071e28fc1bc438f8c4e1a04380864f112e2fe43df99bf24521ccc1bcd1370cd1083e5878b09010a2c342af86810f7e083c5e78dd50c4e1c04327837903fe10821bcc6270d02480444b89cf0f7e2f3c2af836f0cd2077cc01420f961202145868b0f0abe26f444b8681041e3754313870116c228fc327825b041a0aba107cb0f16120214586820f158a26f444b86810f7e3284c428b03279e150a107c9bd112e1a0447591d500ba1fdc00e8dd50c4e1c045b08e59104228fcbc741a18bb24782042cb0f16121d4c107808510b257ec4e78aee810b110458984f108ea1fc458788831612375431384bf006e1efc1bc80851d5e06841c7916f0e6e10fc40e85e2871f34fc95741a189e211d46ea844116262c3c44180851d5e2c1425f98f10a2e00dc581820f15b62c243df98571cba29646288aac810b2c3c58487bf097e110458984f108ea220c3f4831d152663c428b8dd5006e2c0c1078adb06f22c2c5128ac5074a068453b98571cba2964556989f227a0e3c0578911122e244c7bb896f11ce24b438d8085085a474487541a1841e2b6c2788a93074a11045898b0f08ea220c25f98f10a2e1fc45848dd50c4e00dc58187530f7e0de458581ed052e17bc37a8f53271629644b6838f0b8210fc00285db0836056c582854313c227cc0b6892b1262)))) (q (q (ReplayFast.packedGroup 6 0x20a4000875329ca64f43e086270c52549c21c91ff1e8620b4055894495070a4c96c4a7783ae26144f6834d14ee47d45418b0d811e0142541c34d23ea00cc15c87c130460094baf91ff11fe03b40a790a294ef2614019867b15ed27b615c834d0f820f3c44d8bf92a363dcc61682e50cf61a4c0d9954d0a8526164f68f81130a2bdcc6087950f320de496c83d7277127b64c283650f7e19ec65091f513c245ba4c2c46d1052075c02e80010ea60324a4b898529ca15544f685c718d626cc4db89b9192a258445f96f10b1244ecabf8a770f7e189c33d8f770cd20de40e3828505662a0c6ba8a510ba205b48054a838cf60c7477392870372343c111847d0a8529de236800100ba075c4c289ed10521d4ca72855518d629664d98a3f9226473a4f6c8290aaa1d4ca728adf12822b2448989b3297a26a44f5c71b1eed26160eb949708da20a402e80010ea6226c60884f11e8626147f68a5d15622b241fb89d197d635924c2c8291e8600043a980c910d23c1c4d989b1192a24d47108f491db9242ec6599ff22e511b60eb800101921eec23687bf0c4e19ec485834d170264f4c5889cb11062cc44e8890f0af615f459193271309274633d98b111060bbcc9b490b88da1efc0eb89d11136220c598907d1216630458049e18c4e06e42ee8c3110325d4a4e8c46d0cf61efc0eb805d2b06328461189d11e86437a4e8c67b0f7e348cac187f1137645ba4dec8811b3526ee69f9874909329c45398a790b862a0a236c1d700ba00043a9846d109213c45a387bd0fe240443b28f9518ca36545cc894782ba178a236c46d0d2a397447b8883160111b6236884991062d1a236c1d7327a0ae41a687c12a4e62c4349863916021fc46b488491a7e0f5c8ff8c310156207c2bd8af315e2170c6b689d283af22643b981d7168e273c58041d783ae1e6c3cf99450f262264278877300ba00043a989470cf61a4c4dd85cb08da27443f585170a7a61ac4de91ff01565a448e449bd83ae1e4c44c89d10fd614f44a3846d1376172c33d89bc93a3251c23689bb0b9619ec1a68365137b2ad48968ae288db1a4c0eb879f0f3622641af83cf05ca191c23688269377251c349990d15e126a64358cf0928f075c3c9889909e21dccc86805d00026354c58976718461fa429c8555063a251c2e58add158e2c6c76e8aaf10d646446ab8d08928f0174493894683af226442a844107ae30c2000c0c90f6e1ecc3d687bb00022d4454f8b3716a6017456881d71656643444c8773163a2d542e5906331aa62c45328ab90a3a63ec573835f13ea1e4c4e541d7800217ac0eb8925924a170c58e4925806e535a3b2c6951a85075e00080c90f5a2d443db8b3720c6000457d80c90002075c53285270bd61ecc5a987bb153e1eb45a8805d15a21edc59b876516aa249449e952b15ce142482a857d13662c7464a87f513520d347bc49a98c4e1efcc35865f1ad23de249ec35f270d24960008b408ecb017456887bd110662c46118ab931f62b9a284d52b15ce487c82a41d7800203243d98b530f762a7c3d68b5100ba2b443db8b3703ae216444d888315ce2d5482a89b3192a418c28c8515015632dc1b291f51106226c02e8b410f7e189c9438f770cd20de414282b30a12684c02c842311fe45bc2ee81b9044620645de45098fe614220ebc0c90f76000454f87ad16a20d943db8b371caa2bea000c0c90f6e1eb40008b39298e3754c42889703ae2c943b286991eb22494b978a5e924b14643db87ad16720174062914903de2cca3b2d61d01911cb6570962710da66ca0ebc0c90f6e37543d68b39179e2cca000c00103ad17ce0578ef31f75075e06487b308ea1eb45ab807d16890006000969901921eec3d681d715410fee40f8f9d1041075e380889715361a343df86271f8234145ce89cf08ee2d843c3866903ae096c39681bc811328fc12d82ae800303243d680010f361e4c0448ffb07f511b62d68dfb037656dc94c865287f703243d680010fee1e6c3c9808915a61fd458f87f116b20fec42c889d113e32f47898ae91b6e41521fdc70100021e6c32781b30c9a651c06487ad0f26022464683fb079e209c2598041026e546c2368b4287f703243d687f715a61fc45ac87f50f3e2ba43b699b507d632f48238b2d1e261324256893d1062425c0208abb136e157c4b095e90be5022664687012536225c34687e7328e1db45b08a3f055d00063808001112e1a344e88f0480031c0406487ad00022d0c3138d1080030fec0dd81b901921eb432486431686000439389a8800303243d68701228206ec324876516b2000442c864303722ba40d98cd7137a022455d893d172e5e44256805109de40bc2b791dd29d2249249ec0c90f5a2cb458f8f1308af17147a5408981921eb45ac8b2d0f760bbc3e38d710cbe2c7c78980512d4a2d7c03f89bb15a6306c22b89b3136e24f449a8c9512c213d481b8eb920f217dc0638088937b129cad69777093526a68a087011cd61b24bc88cd1172e45cc02d84d5124b0abc3c543fb8e0203243d68fc107f627445a143fb8e023f0406487ad1bb62d0a1dbc8b507f6234449283b706fe03f4477496d8dba089c35848ef919223447b88049124a08a41db837c909320844118c310c8e0c3a3b9c77307aa0f5c61885f081df22841a382e50c8e06ec07740c981922c223b9c7f1110e) (ReplayFast.packedGroup 6 0x216457480b7204e16646fd8b1f048e06ec1bc8fc50cde13d428e8ad309460504542451dab2a473426191728947000414b80c90f5a01bc52087b70f660fac4d489b1136a246c6d78d550ec2128c375897511a20ea407d837e89eb18a438d89ff168619f4ad640b780de03243d6955521362ba43dd8aa128fe13c442c86290fe61dcc5ac800107460f141eb8ad307d602dc53384f5150a0a5c19f842d125624a448d8c0506fa33c4112871b11e913d606487ad00de1eec550955528fe18a437b81418bba2d0a05bc06f01921eb4aaa909b15d21eec550947f0ee62d641e28ad309e20f5c42c86290fe6000405b8abb02822a141b089e1168505061d1829722a6281c4948225180a23d438d8cf0816f01bca3f955501921eb43dd8aa109e2050431486f706962d0c2ee87c708ea014404780b70c3111d631487f303663a8c4dd414187ae0f543148ef5016901be03794c71baa11d43f981411132031a0a0c06f01921edc599814101921edc0378af51baa531c02e84f5167a00dc441851c89eb032403787b7164a2bd46ea941114be149c23a862d298e1fcc0a08ae100ba13d41a682b9178e3384a528ec90e5913d652f8b25228e2aca23ac06f01921edc0a08ae115ea3754a63805d159600043a98b3509ea2cf4960886b2c4e26a44dc88bf08ea226459285892822297c5d9852714fa4c5c2c6447580de03243db8af508ea01bc06487b709ea2cf40a08af51baa531c02e85890d0e504412898b10a2e1636a528d008b1301bcb7644f580de03243db814115ea3754a63805d006e220c27a851d166515d64118e6110411476343941104a262c428b8f591a0113d64418475939e2cca17ac3d7263d050603780c90f6e3754a638af5127a2cca063d2cf1b1200bc42a40a79b4e4152037c06f08ea000406487bb05ea293c28e858914da15d454b8985018e1fcc1ce88591136220c5478aa5052e05b40a088bf014e4e044fe8a9507d60e8c2be9181151905064b289b90bee5b0c2be83891529031e06487bb00de15d454b898505ea293c28e847500021d4c47780c7006e1ef44418a950fd215f40a0896512923eec8f38a8f312e35da0a0c0c70f7a03243dd806f0aea2a5c4c288ef08ea220c3f48037152a15f417a8a4f0a3a00043a98141312e0d4c5458d6d1ac9050645f80c701921eec0378575152e261401b8a950afa35b406487bb00de15d454b80c7006e2a542be898511de1ef423a88830fe22a742c48a6d05ea293c28e80011f762a2c8e38a8f052e05b49c089fd0bee0f8c1d1895b109e20844b786d50281031e06487bb00de15d454b8985153a0bd42c48a6d149e147423a8001154a21a43a4858d136626dc4dc893f12c222fc0538a950afa17dc06384f4814f2a9443480a718222a34547829707d642124c2cf4d0b8e00dc552457581921eec03785751f162612477c0c90f7601bc7c5457580de11d42c48899073a3abc06487bb154a15d406487bb00de0bd4527851d0b1229b423a88991d5e2a34552887715163e2c3e0806f08ea226447787e690ef02bc1968d651afe3df22c4c0c90f7601bc17a8a4f0a3a11d400087530d2a162472e8ed1151621dc7578a8d14ee2a947f983f713a215d62e085cb0aea2a5253bc06f10ee1a544c2ce0d11df14e4b4c487781921eec03782f5149e162472e8a8b015e11d434a8ed1153a14740008753152e163455280370f7a2a547a68c2d0afa333a2c6d9010e91162606487bb00de0bd45278475113622644418a8f152e2a948a38a8b1536189c34a8b8085eb03243dd806f05ea2a2c0199698873b4c4c83642f580de5a640378475000203243dd86930a7e0a845528fa50f7e189cd0d8a3b2ece2a3c18e8a970b8e421a150c7bd11063f52037c0c90f6601bc4c282a128222d12150c06f01921ecc5348877150e261434980010ea6147417a8aeb0b122cbcaad816d073a62c4457803716420a842e1895d12ca325445f8515248a4e021cec0010ea6556c06487b3165e2bac534851d2dea0e7401b8b211d6e47b22c4c0c90f6601bc575851d130a1a4c00087530a723e8c70696f52de62d8c1f88d191af6244c2e589b3164220bc4f5952685eb01bc06487b314d226141af986b05ea229cc8842f580de2614349835f315603243d980010ea62cbca8694dd1fca01bc4c2869306be62acb798429019214743d98877150e291400087bb05ea5bd415c8a77136626c44db8c95123625bc4b085150ba216342c480ab23fe23fc61e8f7727fe2b5438d873b169a25b44774a77930a1a4c037800101921ecc3a4882d169a1c6c3148db916890bd6064851d0f6602bc6b2832d1292325448c89b305ea20b40e3871b256e2d1243bc9850d2601bc00080c90f660d8c0dc88771ca6647c75d990910b229a428b8b2f14ee62ac70e96f329ba2a0c28a8c95136631ac3a4962d169a18a46f54a83815602bcb7a968f087a23fa53bc0c90f662cbc28b991f14d2394c42c80010ea62bac457816d006e0a845908eb712b627b62e188b888db189c1b181b90bba088c12f846c930b01bcad748f78132405a236c1b922a9075e8228ad880df075c4c287c1069a0ae453b986b08da19ec34986950c724ae48ff8543017a317403d806f21aa2044173446d930a0d3453b986b03ae27b415c87c108da62c47d1854311ee4acc0dd8b2325b20f5c54182e69647)) (q (ReplayFast.packedGroup 6 0x6c0e481f282831f0c31387f103720f3c44491c3104244dc3238668827f01bcaaa811f0fe203243d687bb154204fc5ed80c90f5a1eec0378aa1057251fc28e8627016e2cb408f8037163e170c5af8f1300fe2b4c0dc8a850376555400087530ac22ba414b8afd0cfa02d41eb855f14ce05b42fb895b12ca24d445f854d13fa0dec842413f81921eb43dd806f15420ae405b955528fe1c2c61890970abe2bf40dc80210c96191c2a2411f80fe01bca3f80c90f5a1eec55081b3037655540008b59023e1c6c38e8b431696189c3f986f72ef2632c365823d00b645cc6828afc823f000403780c90f5a02dc5968b5910d201fc3dd8aa12aaa51fc08f8b4b2ef22c7c7899112823f000403780c90f5a02dc5968b5910d2555408f87f5197a2c7c789891e823f01bc06487ad16b201fc569811f01921eb40378b59016e2cb43dd8aa12aaa51fc000875315d222c44d4958313622c7c78989352029047e03780c90f5a02dca5b806f016e03243d687bb154251fc0dd9555079e041458f8b97104a1b540008b2d10d25da46a84105800201bc06487ad016e2cb4434857d222501fe03780c90f5a55543dd8aa128fe06cc03f86f70fee0f148798c3101df0414028407f81921eb43dd806f154255543fb947f129606cc0dd80b700021d4c4918b97041e03bc458811f025a0104254813f0282091c3cb807f0ef63ca4a1f424780de03243d687bb154251fcaaa894b0576000405b80ef0ea62dd4458414185760f1441d884110864bb44bc413f8d921ce45a1411f80de00043a9955501921eb43dd8aa128fe252c05b80ef116206ec15d83c50fee06e40d98c47225e5f0c89b806d168503be06487ad00de51fcaaa87bb1542252c10781bb12460aec1e2888916b203bc4f8844305ce04dc02084b315fa3bd432640ef80de03243d680b7165a55543dd8aa112462e5c58f85c50af651fc4a588590fee000407b812d0a9a010449a84a9136220b46a8871b0d922d2a05bc0c90f5a1eec0378aa12aaa51fc0778ad3023e02dc0dd86411bf6248a05bc0010ea603243d687bb00de2a84aaa947f0ee602dc08f86270b724c840778ad31296228457482bb078a1fdc5ac85ef05d630c404780711246184453389f10b3216b43008b1f093657a42e58d7b1576131cbcd411f80de03243d695550f762a84a3f80ef15a6252c4508ae910b20aec1e280010ee62d6405b8b4b0e3a29043d9811f124637ec12381bb06f2194c17582e5063a128c5428297027e26c44dc896f117e47440a0842d024a0ed20a0c2bb078a0bac1f191a913e201c43c0413f81921eb43dd806f154255540778ad328fe047c4918599163e252c42c80b716961dcc5ac90090001047e037955501921eb43dd8aa128fe03bc569894b10b20aec1e287f700021dcc5ac80b716961c7436a870b0e1a047c32582eb0cd627c49b783e3044a51b48c8411f80de555406487ad0f762a84a3f80ef15a6252c6188859016e2d2c3b98b590002047c4b989b523220f8c4f8810920122c7a08fc06f2aaa51fc618811d01921eb43dd8aa101de2b4c4a588170e1a1c2c36a88a115d2216415d83c50fee00043b98b59016e2d2c38e8a410f6648cc35883e3044a46449b789b930ca19ac45f91d10ca20b9c0dc831d150a0a5c2168249076903be03780c90f5a55542c387bb154251fc0a083b70ca606ec6fd85eb0c9a03bc0dc8a8500021dcc5ac80b7169616244d8891b137222fc38e896f12da173c574886b136a36bc3378d550db6047c1d188250fea154458f411f80020a5c06487ad00de29041bf842d08620cfc08f813f1195173e1e7858d9142209a2c3c06f01921eb43dd8aa12aaa51fc3b98b591862161c1f183eb07ee2ba455d88a102fa310a2c3c0c90f5a01bc3dd8aa128fe555436a80010ee62d6405b8b4b0e3a161c42c9583163e16344d890c08b1b01bcaaa947f0daa000406487ad0f762a843b98b59016e2d2c38e97468b0f000406487ad00de1eec550955528fe1dcc5ac80b7323a2d2a28ec0c90f5a01bc5a143b781921eb4037947f041f189c5a1414181921eb4037947f2aaa1eec550820f028237ec000877316b202dc5a5871d14821ecc28e8b1f0b0e24744b889b312da47444d48589186204741db420f8ee62d641f583f701de2ba455d820f079e0ae41a3864b05c9161e489806f01921eb428e8b1f2aaa05046fd87bb154251fc2a88ae9079e22844fa88270f3e1c2c32582e5289a544418e92da8aa3000406487ad00de1eec550955528fe1dcc5ac80b716961c74520886b13524bec4d886dd0db624d44b786b3045216342a985510b9e161a2c6c06f01921eb405b8b4b00021eec550955528fe1dcc5ac871d12de1acc1148a4101fa03ec46b45898e3a26a48c88ae910b20f3c41340ef8ee62d641f583f715d22aec1e782b901dd14760379555000203243d687bb154251fc3b98b59016e2d2c38e96c515d226a44d8896f0a3a1b54357451d81921eb403787bb15425554a3f87f5028237ecbc884f588ce2bf20a0c14101921eb43dd806f154255541ea947f03761c3401f80010ee62d6405b8b4b0e3a1e6c3d1932113ea5e44175808f15d215ec04189a9136657a467744a38d2e4a620a0c0c90f5a1eec0378aa12aaa51fc1bc8ef52f7102de06487ad00de1eec550955528fe1dcc5ac86ad0fe61bdc31484f12136) (q (ReplayFast.packedGroup 6 0x6622300c7b9151d14667a185551a0214643dc86008a3326cc4dc8913117e3f4c28c96108b1308343fa87f1112e1e4c3f380010a5e3d0c29b85330a2e1fa43fb87cb0b120d341af8dcf0caa197e88b8a5c8cab33dc4248aab0caa2b049d38a528cab21dc52b4589841a1fd43f888970f261f9c000852f1e8614dc28b87e90fee02242c483530bde18643dc8a7d15962acc320c87714bd18665368a8b151a21dc52745ef8fe2532a2c4c897041a1e4c3f380010a6e14bc29987e90fee022430c836f05de182454c96270b123e442f746198fe22c02308c3f7174d183e55b8acf150221dc53143db80b2015c3a84003a2c2000c1ed8e50841b0834000444b95ba0fac563420d912e112c10687e70a66022457a937d0c131ee454845ef964a17bc570460190522a548068e9e8bdf21b46354589964a2b2c7278a4b15c1083610688970896208c6e187970f7e0004c77850a8b0f020402845518a5e00022a2c533000114767f88abe8a33290c3dc8a8f1a16293a001c0030342275227ac49b098d1346427815d1b6102ee206845e802f02ec00b444b841a1c246fe8000841b225c40f820d0b620002106c20d112e208484b844a88eb172c58c444b8f7e0224b4642fd95161ee4559420d8896225c40f882102721fa43f3820d063a010484b8bd126c209743c887891d26183c38d98470a7e14cc1fd925b1f6a1ccc334847505fa1e9c32f89bf1c060dba17ec2fd032a0b2a23ac1c7006e002482184ef1726078c2aa85c1010e20dc4d989b9122622fc1788ff08897225c40f882102721e543d087e7041a010484b936104ba1e443c48e930c1e611c299922307f6496c7da91dd0e6640148198b92841b225c3f48139007e628c2d685b1095e112ccda801d1bce0f62044c8970d1a1c0423a80890f2a1e6c3f4881f104204e412e844b008212cc2578ddb041a66d2044c7010d1a225c32684cb0f2602243f344cb9d1e207a044c4cb08ea1a34380864f0c9a225c3c987e9041a0224225882709fe0002265c4750d1a1c04327825b0c9a225c2978dfb103e209c3c987e9041a112ca3999b488eb1c0434688970f2211d43268cdd194a1e4c3f38b610a5e51ca251caa5149e2a3c54a8a8d151611de2e598fa88eb1c0434688970f221e543cd87e7103e208430798a30272611c020847704c2376a227c28504ee1e22044cb610112193a218c7fd0f7a223c93843e78dae19cc43598b2879b0aec1e287f700720e7c038812913c50ede33986d731650ea6985803d02664672146c851081a0012123c68f329d08f615c831518860534956422b8fe2335a107c4b7005e4baa0d4cdef109d04fe3e38314820b05fc44f835d079e305c23183cd055631c46fd85ce819349848878bde816f16a4bc1407f87ce0fa41d393e880df18b490740698fe61342000c0c90f761eb40379555154201fc03483cf00020ae4a87400180de555406487ad00fe51fc000870b041e01bca3f800101921eb427a400181921eb403787bb15421bd4037955501921eb43dd8aa100d20f3c03f80b728fe56dc172835d314e04141158000820b1fcc37b862900223a8c25f400181921eb43dd806f154201fcaaa947f1696000436a8c31061e04fa000c06f2aaa03243d687bb154201a41e780010fe223ca000c1a900d203243d687bb00de2a84aaa947f00022d6438e8105163e545414895a30c4e4cfa0d4c06f2aaa03243d687bb154201a41e7807f016e51fc57e823d0c9e19543cd87a30c4e4c842338821097e56dc1728071088627c40d4423d81921eb4037947f2aaa1eec550807f00d23fa41e786d50e1630c438695110bde014415e91f52b6e0c3ca2698a7027e08ae88e894a827f000403780c90f5a2d2c3dd8aa12aaa01a49378b590e3a02dc596886915762b4c08fc3f725f5023e8b6866280d301bc06487ad28fe55543dd8aa1023e000405b807f0ea604fc789822b07ae30c411e83c507aa425c0478b2d0ac22ba458f83a314ce091c542834900d248aa047c2b9069656ac04793210ca6193c233805126da11d40ce831304fe0902123c2970a4e05b44fe893112c232aa115c0c90f5a1eec0378aa1023e0ae405b80010ea651fcaaa813f1e262ba42b0807f165a5a3c17582e5150a020c18e834b052e299c11598a702da091c56983b7270210d414683e9074e0ea48328c60876f03243d6806f00021d4ca3f95550f762a8405b811f00fe0ae417582e5069608ac041813f1e2633bc49643b587d6306c124cf912109091e4a58c471161047e000875300de51fcaaa80c90f5a1eec55080b7027e01fc08f8c31048e09241da820f841e194a1dac4bf0f0a4ad2124cc310f461e7c329844f1049091e03780c90f5a1eec5509555212e51fc08f8c31041e01bca3f80c90f5a01fc27a8652847b1d4c09f87950f321e4c32984bf09ea425a0a0c5c31379047e03780c90f5a1eec5509555016e00043a9947f027e3c4c08f8b1e827f00dc4589582823f01bc06487ad157601bc06487ad0f762a8403f955507ae17bc57480b700021d4c2b08b2d0a32170c6cd8a6701324f6c175407f80de03243d680b7165a29043dd8aa12aaa51fc0008753033e06e40dd8a8500fe2b4c08f8037163e3c4c5af85c30a3a189c09f8abb028215845748d9b15fa19f405a811d1a620c9c1f2829712b223ec4948b7f20f2132c30488c5170a) (ReplayFast.packedGroup 6 0x2164453842b135e2a6a667c7c12b2d26be786855513661ed44899194885726bc55243038df63f8c0848303199e0e24275932f08565ed465892e9012a441c9544cb79dee50045e6442b88563f8c08487ff0df632da667c3030dee52e265bc4eb265e15dc89086bf1956251c1d04993a30a0142215cfe302121ffc37d974100010c0e7f181090ffe1bec37c91f708564aa435f8303243a15e2181c6fb08561ae47f181090df247dc95487ff05765f0c01b8e65000a55ac181996b1b7e3874ab9975b061e44dc1af86470cce1f22215c62929fa5e92181c629057600dcab5842b1b7e1be47f191f72f2e264c09b98070606277a088c11100a132ae163938e93c738e40024097826e37f42cf809704aa278a652c4b708ba116c099825f008124962f5892493ff18b44ff91de98c70f3c051882098c31fc493784b7104131463ca87a3062e065c8ff4c2984f24f5a608c7f1013a49bc1ae9393260a37f2600c2bb1b792fae04d85a10a151b161b586c497c71e742d88dfd0dfe59141189353092d1b160bf990f1a9a1b12374c0f50081030e04e83650a6e009407a8d8b21b2053437480c322e20afc235910b224e0ba2374d0d906ca14dc6c5814d0dd2030a5edc09d2b552f2640095f695072a0c5a04bbd904616cc7dc4bb5a03611a440b8c3101361442591c0ab1d712a0e5918a8297670f5c7744b2396460dac5d98c3f15f52ece6748b23113660ba591c7b9166e000433d8ae716462d543df8537250e0d6455c8bb316565d9c8bc4bb3a50e0c745cb81c7223245a25cbc6270cf624c25c9c537001e167c83a809b00d12c8e5918ce896ff1fc43df862d0e720034a42838b0bde134420a92670bc613045e64b798cf63d4c5bc4b7b9ed600025bcc7bf17e2615c33d86271faa14dc8b78f990cd12dd629b87ea96c31efc9234b2391062d4c3da8a839b6a2a7a53bc15d0c19292e3fc980494873e0c3f64a0792961a924f0c4eb265e141c285945508ca19aa4e8c09d229d26f62999384937747ec53049ab86c613ac5bc8537013a48343cc955f2bba0ba24d4d07f15ed25e61738975812e01424a5c94b088e53ca4a5c00f168a111e000800f006e1efc344891d1296145c299852f004625d48da8d4306c643bca8688af088e25e41dc8b0115fe1ec459294a518c525e602882bf1b8d0b263d18dc70591111e66f844727e90ace159827b0ccd070e3448357038525d6007953a8d631ac45288a8b066a2aa24b8ca8f07e22a924b6ce011561252e007893f91a254ea0ccc4eb033215e4828941c92631efc334491f900626aa48ec53706da459a483c79b0cc5070e4e48cdf04b6070a0ccc4ef00b2066247dc7b115651f961ea87e50fbe47923bfc46308b6053c3bf48efa322587a468c7bf23dd232e1ab9166851f0a3c57642c98c5e014211ac03d1c0e5e42007c00f000103261b18b7a8143647457c400f8b3e13ac05087f5001e463cb2080c9104a12acb1c8537046a40acba24235801e58e40508c4f0b3e1fd406484eb0fc61f54bbd8eeb00a1032600796390a6e14cc011859f09d602843fa918f189e1f543f187df1132226c0448037032a08d4bbd82d90f4e01440cb94d3043e0324a6842358b3e13ac3fa9641205637e4ba24195826a098417183d8801f06540508c4f10b2167c3fa8089006e08d4a2a907501ee1f7c3f185330faa0b24235800f11a2425c46548d1806e167c3fa9455001e03dc11a88250c960bb4465ca9b168e2b0c21c890685930284627823520ea1f54299859f0fea51542758089210640bc2b78d830b3e1fd427580a1046a41d429990830ade313c44c902f0bc6226c01b90d70b82515429b85ff0faa1f8c3ef80f710b2022421f87a30c7e0c5441283a3006e155428b8cf7138226c448d837f158506560508c4f11360b2411a904d20e9003e2cf84eb0fea11ac3138669259a1e9c0ca8107001d0b260508c4f11364134b1c409181220142050c7f5118a22645da859f09d6022401b88cb0a6e1f54468918f2b9240aca7491210bce4a9c16480a1220e23bc01d8397255e08fa164c59f0fea002416448ef8142441cc3348d18fea232c299859f09d6515408888d115ed232e5da87f50b3e13ac28394550212232c477968c91e71ee459948ef8fea167c275850728aa231444c8111006e5c0c80f48d1ae060142465c46b18624d8a164c4eb006e04441648d85224253a42f392a707d9231601b8da107126234411853726c23a54b40489786da3a02424ca6327c66162247c7db18d2123c20b8004908317ec6cc8d648503220c0338e59080612dc98841438caa37f4386814280ef0b042098737109e1314c26874b26320a0450f83a1079201dc08a483b91323aba3dbc28303d11e163468df48db71a5436d47818f3a0714cbf98828ef72a3c54f83e715310ea61d4814f26151cb63d08d5a8dd71bac52a959f149d1bae3758339066a29ca375ca8f067e29b21d4d30b0752060236ec73f0e820012106c2d5231a0832125c24b16251b6e31594428d635bacc568a8e8cab1fdc9af463b8f8630a22f7c62d001a1ce41c5815d0bc6319469d8a468b5b0224297863b0fd5162647280d08a3316b45e8448198b2118a106c8211bf20fea044c0890d021202044c089112e08343c987f10fea1fdc3f487e7063a145c000852f0a6e3d0c2c48e7d2412379c68085ef0a32))))) (q (q (q (ReplayFast.packedGroup 6 0x2a26dacc730e022f447e08827036e37ea6d3cf2303660462001c7f10f8a000a6d2c4f3000136861fa8e048adb221c2b68dab1b37068442846e78fe21f0c342872f0c7631942688dc8824b19cc14b8cf9024a245402486e716f9366631796369b2f3f8c93e4d958f3a1e6c327927d0376027c28585b3265e20126c7c9750a1d36168ed809b18624a3c9df809080a3005c02885869b0706cc4ba4d778e3a480a6b6c0910a1535a644187f12299196632c81df1ab704643d349159102245203bc03700ed353e41499589083148442040a790da029a6a6c0892021165e2cf85969a4f21e4ca44d17806e363a1f3c71d07cd344608c92e8934747ec4d148d38112234a63ec15718f9156e339855a99ff1bd4c344cfb90d649621c7c119071d27fe39c89fe940f281c6af4c1b90da306a32bc5210cad33be0858eac99d3175cc224beba43a53aa1dac2bd07692f8e2758bea89db13b45f140c9857a03222afc2b90abd338627590b2853f16a414f4cd1857641aa667c0372e2d326616091a491c71ce447142178f96085a2aed775001d13b62ae921c858b4b2c007410185860b12028c10100a1042e085805080e701cc028407580ea014208cc4ed00a101c603880508013002408c41158012045205ec009017930a619f914a98273f8c9a945df8ff2016c02b85e30bbd2fde59085c3165d286e2da8afe8857286c21541318f6a2a52093c131024e4aa24d7ca8314c9267665587a692e303bc1cd484582fa42a2040c6f7010257fa3b8cfa116b51d064b88a8a8df760b458846b98ff2223c3de8d97109a214439f840d00291ade5978aeb02da29a2162c2c500a1191e6aa8ad88bcf1a4c2998469004212222dacaf315e2295c5558ad90b02050629081408adb1fe46d5841b1b490e3e2d592e881031bd404040bf86be223c9ec40939dce2954539832d1551020604087f90f7a001c7f186f90dee18a4ca28093017e47dc1c7856d0b6a18a40d9994b1e3a554c0f445b589de16d22b6c7f90e821cfc35c8015082e0e621c7c7f90f7a22341c78417082a369205fcf81017d155e4ce8ac2876b06cc0ce40bf817e2bda1c7c88d0ff21ef43ed884f0e82068205fc081017e14e470640bf876a0d7c3149945017e024c04087bd0df21bbc1c7854527c90ed63149945017e008404980810ff21ef437c86ef23e61fb4c5591f50fd2192c44684ef0a86121c1c7c4e5097a529c9f040bf81021ef4c608af6812718a404087f90f7a1e9cca2834d2eb247d48ff807b80f60142040cfe30df2020415d91f7325e02fc1a68d1b2eb20b9c04992be817f18a404088010df247dc05f83b5071e1e5c00084ef9daa01421c7c0bf0df2020440091f7076a3f8c1c780ef1b190e3e04082bb1b7e02fc37c91f7076a3f8c2778239084a05641c744ef8df2020440091f705763f8c1cf812d22ae00021dac2bb100218a411d81b31c56554c72b40bf81020aec37c992f23ee3f8c644835f30d602fa040c0071fc61be40408001013e32641da8c8906be4ecc3d282b914060bb45fb864b0c8e143c76b8c230b56145c42c8f431a9e3c321dac0010102001c7f186f70dde2d8c64c84ef115e1d945f68bf716822b3458c8a7f14c22b8c5938297076913be297830985a62bda040cfe30f2e1e64040802f026e0c3c173864b0fba3b5c00040818f321e5c7f186f9010247cc325921500010b2e5ad8ad5157a2a1c43b8a68820f118c614845c81031f043cb8fe306ca0d7c3ee808124f60002040c6f70dde2d8c5a3855514b252f2003cfe3000e0204083830924b64c04275972b013e0b2c325850b0f321f7417443098102041c3df800105971ffc31484eb1daa13ba083c10701023f8c3d487b3161e3ffcb95410780021bdc0408fe31f865caa040c6f7297218a4040800109d61bec1818565265e001c3ff80371fc61efc33d87a70aae1dc416581072e820c242f345658ffe1f1c821903b00a1155e3ff84950e7640c433443099fc63cec35b8f76860f472c4f14301b23e2a42040c6f72bfd001e0528007168602040039688857f0c043ff937881031bec00084eb014a001c6af83010ffe00dc7f186f90c525cac04f864b0102014415e91f530ea0bac3e4812b060e5f642bb4081813e13ac01b8107057e3b548f9808106121f22277d87500a1107e083805081b347d405fc29305cd02560d994b8800f000404a86fb06021ffc7f1862909d6554405f8f3b108a001a05fc6fb060213acaa880950c524b1435f86b7000e07742ab86670f32191c0ce40958df60c043ff8fe30c52000427597b52aa2014408380950aee304c8c492c50d6e457c002902d0c1a3c443cc8080814b1bec18087ff1fc618a4052800909de041c2b9955125d2175ca9387bf0cf61832052c051060600dc7f186f901b2029415e81b323e60d941af834d083e02fca93809f196102fe0d982bd0ffe18a43df8bc70cf63c842b280bf13c605cc0af40d98df60c0c3ff8fe30df218a433581031962549c3df867b0ee21e9c2b689af0e764eb433440a58df60c0431480a50f2e13aca93867b0aca15c435b80d88acb1ffc2eb85d30aca26be0058845846e59ea052c6fb06021ffc7f185770ae6554496286b70b82001466788452a4e5ed40528cb0908b077442240a59fc604bc37d83012aa20c0c01b86f90dee1bbc052904b0a5e35bc27186251eee) (ReplayFast.packedGroup 6 0x2f24400816f0232289c11d935d2e620014a3189f29d5b35546c8cd911e693a3e1288aaa9d13228c29787ee9cff0d844e84e6baebe03c2650c34b22152c2e148986e8c2f3be430b480991520ab426f922c8dbf202436f8b3290135a8c36fcee5100e1ea44c88b0b0e5e3c24404885f10c21b7c747946e90132024a3788070f5226443df8ee50d022f9c9a24809a68a2c2c38d88071dca1cbc78487a913223c1479583f1105e26e445f81ef179e0c741b286df101240747354b0b9dca201c3d489911616228c36f88a528de3ab47848f051e5632848fd8e6a9cf304442c34ca1900e1ea44c880011dca1a043df8dc706ca3b72585cead1d122c2c77288070f5226443df868119424d125cec53717392c2e4038f090dbe3b943d489910d021efc7828f2b1cd62c2c73c8be723f651ba585cb0b1cfd3b9e1b78f649617201c3d4899104a22c2a744c8070f52264477286810daa3a22756cee5100e1ea44c886810f7e1b5444587871e5206147738e79234e32847568e6a9e53222c3df87fd091e12f499c4ead9dca201c3d489910d021efc7828ee71cf22f9c8da8eac9e4722443fe8a33034221323bbc17711521ddc26e92109d133a243c34e8b8bb63a2a790c803021e2e2a789c68524853c463e381e1336e40b2782d3451dca201c76a94f89deb042c1cb4eeb91265cda3c4c7891d261d42773c807059a54ea585c7bb16153b763da8e789daf54ec76ac34d03dd3b26044953a9d5b03140448f2b06de2f3c36f8e2528dd3a566ab8ca69d133b9426f8e7e99eb22a48ee8cf51d113a3e77290e71cfd3a2e20693f69d13477400282a50f113a0625784e08dbf2c9436f8b2896172c2c36f8b069cff58f457c4405880a101c0024e7d85725dfa73cd9ab153139be0df925f017a2f7a735ca630dbe297a730c8a92766117422d817d0556010272ec1a110a5135634184d50f0d39561dc82bb18560d1c1fe8c3d0626054c1cb827d03260f7446d4153ad62054c08a4e538f2e61b26fac7951ed102ee0bb80ba9b5322748fe4d8b8fe6309a620c67f1abd30962988510976b05fc4548c40959f22644e74ac386b228ea529c00d081217ba0c2c1850001163e2978034830b06142c78021159a2b3c529458f959a294c313867b0b1e2b0c5c9d291258d2b5e44c85ac959f2b0c563c67b158b14cc8294ac18a5e30920c2c185151a2b043da8ad495832b345618a5314e3094429b8bb494a762540c2cacd158a06143e7c91d075f504406141858f9e2b341d78bcf15a214bc0c2835f15820d8c53885a91bf222649678ad717e22b3c1f38aca8f9f0ebc56a96710a5e0b4c56143ef8c9e49f40dd81b3071d0ebe0c2835f15822b145538acd075e2b44044807d21990ebe5298ac9075e47ec0a087ce830b0fbc56640b9869a30fc15c891d0a6e3dac04e8bdb221a0094078826101ea362c05c804108a6061444c8c86958b2b341a683ee8bdb0d3415c87bf03be17b24fcd84b12e917b61898bdf0b23056405e43af875e164444c8ad52e0a369456283af0a5e164444c8ad515860b4cb3845939df625d22c8cacd1b520eba2c7c53315850ebe1d78ad101122b5456680192e090ebe5648da5158a2b342c98ad70b220ebc2c7857f15aa2b1c27587f5001e18b42f6942d154d17b6564859315ae16441d7857f158e3694562858f15aa313c2f688191726294c16291fb158117b66d28ac5159a1efc564859315ae21a42c883af0b1e2b542bf8ac70fea13ac007862d0f4e0b14560849f0af62094bc8810107462a3455385550bda29c414b87b913f22b2c0e3867b0cd117b656b8ac9159a24746fa45919b4a2b142bd8acd0f7e04742c8858315aa2b1c27582c50fea003c3168069171e1e9c37a8a8d07b20984c9f958c8b272b246d28ac5159a00dc563858115aa220c2f643af9b4a2b1456683af1582164c56a889b0bdb2b0c128c53304a1164e1d78ac1159236945628581158e13ac56188071b4a2b142bd8acd187e412cb6e43ef987e2b0a1d7c8290ea62b246d28ac5159a1efc2148ac30d0e14cc3f388af07de294c1d78a71273e47ec55343af9592294c56687bf0d0e30fc43481ed052e008429085c723f62a9c1a68a8d075e164c26485ed0e361c7464f8ace8b27488456643af852e05b443489871312258445f85fb13fa4e041d797e887df2b346d28ac5187e0c74214886910522474a08835914e22a345538555052e0fbc2c945ed8ec21d7c33986d520362b2a2c9cacd1b4a2b1448e8a71052e201c4348a190b2610cc21685ed075e22d45c281c91ae9164e4968929122630148b4923f0392164a1f7ccf9125a244c1f74e4f831606f22b2c62d0ac938ee29e8ca29c731a4c63b4bed99022fb2702c53725093806c1191f512e937e644687bd0fe216b24e6cbbd1d164b3a362c52f139a63447aa80250d8937d68fd8a529b3b22642d4852f0f2e1e4c28388231b3a207a6f3c89922ba37561af9388977714fc5dd4dc9b19664fa6e3c5370fd9370e41381352c8636f62718059097a5aca6dccdb915a656243b987af151936e64438acd1b53273c5614c1f84ae1cfc6d4456d8f8a15b24aac135171d185630391da8b2f167c275918f2c72506c29886150b2e307a2c9c04912aa164a3e7c7cf15ad1c5e37a82ea81530ab426f869d01c61e4437887010e1231c438b92a102fa13147e4845f050e)) (q (ReplayFast.packedGroup 6 0x2bbc75f460f870210e438d8f772a590e0621c87bf105202fc38e8381169a183c5dd99871b8e14dc3f3836b115e1ec44248fd897771c741c087b316992126307871d07022d3421c88291d0e21222e8cda117d21742307c0010e3a183c594852f10520e045a687b10f6a3f647f982d328492bbe31789748c1f20a438e8381169a183c424c7b51fe5183e414926d284a02fc21c87bf0c1e3f5c1af85450fd9183e2f5871d070220a405f8429115e183c7f998b115dd183e38e83810f6a2d321c0c71d08721efc41480bf0e36183c7eb80011f523fb4424926d15de2eec1ab939f18da07641c080230f4618bc10f82210626070c0da826a977702fc38e800f0c1e3f5c00084390f7e3ea44148fed109249b457782ef307e08342e2886b14721c845408021052e0cfca1285331f4614847f98ac7258219cc5dd892d12ba26cc4fe85fb02d23684c9d4bbb834a23f464a81f51dfa2ffa577d1fb156d2126007820d105210e43df80bf00023ea47f685c50c1e3f5c38e871b1b8e0c741ac8365156e3fcc3dc8fd91aea189c6dd460f8e3a10e43df8829017e49747f9860f0fcb1eeccc3460f817e226c5fc8ab7105210e43df87e70a2e272c1b5831d185e003c1068fa91fda3d0c42483e31026183a070c52f11321fac2d487f7204a403c07085ac841b2c7438e8b1a817f02fc21c8687284902fe7cc871b1f2a02cc3f888830f7a2e646b484d1041a02fc2f18aef294e017454d8af70f721f92577c0bf1f32003c58c820d156a3e540598b270e361ef44418b991ad20f8c2e088d315363c9c4a18949126a24643a38a6117763d547a48aee9e4f003c58c8fbb14c22eec57b48d38f7a220c3f880b3001e234c1b18765236649bc463995b16f539be4d78b1d1cde2caa05fc6870cf61a241068f990e363e546b487bd11061fc42688b990166178c05f8d7e9d6326bc58e8b2b153e39be55c98e91f7535fe3048af4817f1ef444187f10166003c02e80bf018646cc6324d3b952a293c5458c5f9f7635fc5d34b7b9bfa00bc5bd40bf80b61ef444187f10166017417a8c5f18ca3c9c4118821017e0d7c5bdc25f0efd08367ca8f9911062dec7cc8883041a60f4758420d841a41743f2c6870d262cca106cf990e36220c3f887bd09a218d410686872cd60d3462e82f50a661f94737929e841b18d43f88d69082610243528d3b041a04644fc8608841b220c3f880b3001e150c62e820c847b0ae411e8f71080e4ab27cccf9915fe3e6c33d8f992dc93e767dd8aaa93a314bc8ae40f586ca14dc07a89d09f372bdc7ccc6932dad3e565a38f8b8d0e2c027c0c52f16161fb24fcc9f926993de608883ec9b8b13ac3ff87c1179240ec9618111193215dc89080052ade3712026c7f3113201327bacab116623fb45c34f738cf63dd25d6cbad2f8615cc2bb84c100092eb60878bac9ee30f3c08382e49b371f0c44a8c331b353d1e7a392ee9c1340ac7044f699ea606ec61a8f678dea0b9a7a9c6f505d13d363d487ab0f5e2bac57082db151d3d2e2e185c71ecd3d1e4038b630166526a79cc4690d2660da75fc80307121efc27587a69c1b3bec2774d2785760e244018cb109d64b5ca6980708faf0ae43eb42db85b6344e6fe83d51a250b6e6d382db1862027c1eb850f0c961c5a16dcda71c1a349c2838edd0ca6193417182db1e723afc413941715b23fe434788b09dbb18ac4ba4e0d9b4e143c693c46915b1344e6fe81bb0e2e37f42828d26897f1fdc0a182bb1a2637f42cf8817037612fc1758d27a4d225d2689c2bb0fee050c6d389230e0230c438588b1013e455c89493ab282d012e01f870b00952a4e3fe83a0951b200c1d049179862209a478ca9b1a4e52e448b8a931a4e2a845278a8f1516148c0578d0b151a23c4552874110ce4382478c7f70f8623c454b88871a261d0c3a28df9834264cc00248f1815e148c5478a6d10fe26144e98a1311e215ec4cb93591e8e19dc54f49179526349c5508a4f151624644cc891711e22a3c53685231d6a1ea42e085cb15462a946b18a9f0cee21f47a34a939a4e2a845278a8b151e2a5401b8aa523f62a5c3d587ad15322a4c8478a909a4f0dbc54d8a8b151e293c54887bf0d0e30fc3f687e91526145c29c8a9723f626145528d2711062a8a6f0c1b7043934863d88b3c97ab04a40a9488d84b20e5a2a8c0af21763592059c88d0aa202cc706869317e22bda247c0892dfd02ce2478bd5016637846908afe81671ec40594de18aa2123c706868717aa02cc3d88b451a4337e4000448f891e59ac0594d138ffa3484426841503411d2e3f88d1309a23784002448f911a3b743dc80b281c34d8428880e1197d02ce05983a996762ccc5678af481674d14059848f166502ce1d48b3b0aa21ef48ae8ae10e962cdc44687eb06c629f462e8ab317aa297c05981848e97154401a8b32875322342a88c5d17aa1ef48ae87f11bf2017458383a90e961f6a1d4cbd51bf22c1c02e888d0aa231743de915d07520a1c5cc874b8b8247621d4c05d111a15443de915d18ba1fc4632885501122f540d08db1075249ac56786ff0e953cee5e3807519a93cae15e932889e31cbc7bb439d89e20e72784d87d149e0cb45454f059dca3be602d80570c193b967cd86689b77071c6dd4e2f923238ba76ec9cf1521123e44687fd091e465c0d04c6d8d1231b20b7c62d0582) (q (ReplayFast.packedGroup 6 0x25fa5ccd54113af0ca459e89d7299127ae2d488990f263674729830b05a9275e12588991b4a2c4c29788551946275a42ac5a911321e4c729900f10aa12d484b49d79b4a2c4c125852f11320ca46f385a90b5a1e745a3927b0a0e2b3ca6690e886533694589824b0a5e0ca444c89d686532d6c194951c93af2fc45a343299b4a2c4c125852f05a62c0214ac3631d75092e6d28b1304960ca414a8b010a132fb489288af06d2179a194cb011b4a092c589829517da1a4c6408e87115d0a566d296e104972d1c5898f8b0495060e44d835f079e116c231814f0892060a125c00f04960a54194427b84d6337c13d90dc86531efc1948509129b1e8469c81188a132c04299942b1f46532a194cb311e860ca455287b9167a2c0461f8a7106dd0ca602e83af1435092e3df800f11362fe47438c2f18461f9c5358a891e86145cc6694cb1292189c48c8669038e300a05fc08b01661c6c05f8509041a1efc33186271775083604580b3041a2d6c2848acf1601022e125808b100e0ca428480bf0e3625341b18001121e54ea4a6c509120e0ca220dc9d706ae04047094381a0fe0002125c08b04960ca4284820d017e1c6c0008251121e34844478e1a8497092c28483292822022c284871b1eee4d12125c24b083600dc04583290a120e0405f871b0002243c4a689eb0f622c5c52f8141156527ae2c089638f622c5a4a6c08b0e3602fc2848329000256a4487c7bf049e4ada20dc08b0852201c1948509115e0944000424b811610a440383290a12083405f824b115e0944c58911084970ca428480bf0496106420d8005282a0bfc483cc3f0001092e284871b017e1efc483850906521c6c05f8ac300421efc427885704961e843d186270c5e243c6cc84db269a3cf428b853300b6022c2ff8429100e0fb41d687b31ddd243e6fa87e312c5092e3df8e4681170ca4284820d017e1c6c4a6808b04963d240008c3f069a4e8c46fcaa31e72237a3f2c9d727e9092e106894d01160ca428487bf070202fc7f68b5b010e2fec56187e51626092c3dd890e8fcb08342848329010e2b0c0108c3f069a3fcc79c87e4929b00dc0078b5a81171c6c05f850906521efc04589eb18da2e643f88be91ad2220c299815d0fd2178c02d843f282a12f431781e3238208246328487129a440c2394c6d93d60ca428487bf041a02fc7f68f4325821ee4552925d2822017450dca6b0a4233da4f5c9eb0a11022e38d85091eee022a127c533285611a408c818b198d022e1c08b4d0e3e2c84597820d16b602fc28483292aba286c61f8251111e022c2908a6906ca54e2045cb3b157a1ee4575825110b230fc18e84f31676291459787bf1546504483f8a690d6e2a1c8c18fbb02820a5c4a189490b0615fc4b388e9117e022c21a824f0c6d286e5908abd165e3adc46f8aa328221454534814115d5237e16695388653303c38d80bf0a1231b47ca8f9915fe0ca42848f9500021ed448e80c315210ca6607871b017e0e042848c6d1f2a3e6401b8a1a81170ca446688c911be01240b1808b1b253e6601b87bf17321fc46b4888307c605743f485e3063a016c21f8c650cce3ddc317805d03c6225cb658d3b0f722c5c52f8a911f3225247ce4f9992321d1c5554f9598da142405f871b1e9256bc6368037181e14243df80bf0e3627247a4955b15e62b6452b8af115fe14840b685c30b0236827a4c7bf1ad2220c3f482ff0ccd31b61068b0093930d646e3426b8f7e272463681d906ae337c3d1831304b609aa793c62721e1303e284871b1eee303a77ec65103163eb2743c36b1b8d303e10680bf160214546bf4c03981e2afa5d1c7a30c5e25d45d14be991061f9a284c20d168e2fa45a287bd017e220c3f398a9041a2d1c5f487bd017e2d14441871b17321fa43f884d101662c9c6018e8700ba0d342844e87953608345a380bf17d22d143de88830fce1eec6ddd8ef1611300e530803716320c746b483e30f7a2fec55a93e322092fa61068b47017e201c5f485152bfd2fa65718381041a2d1c0598b2710ea00dc5f48b3f16321b646018a6102da14842e181410bee2ad44ad89a1126a41cc3da880b0a9a2b3454d83a301ee1ff42098d8c98071ed41068b470f7a02fc54d836518052fa6593858116310e0610680bf16aa2fa438d83812b352fa61068b55006e2c740598b2b0e3602fc1c08b530b0226bc28a8f4715ce05b45f48fa30a2e170c6d0c5f7117322e44ad4be9817e08345aa851515ce1c6c1c08b531e8e00dc58e80b3165616044d78ab90c1f170c509451586be62aa1c0c7bd01661fc44418b9909a20e0492e805d3162142663285e287031ef44418d6907c61fa40598037153e39bc17f86671681083605f882908721efc1c089af17d22d4c007820d0a122ae430780af0b9614544a489191b42661c7d48fed23f63f5c4e5925d063a3fcc7be874715a20f8ca224da187022fa45a984391b422cac56794249b430e045f48b53135e142455c84390f7e02fc8a3950b24ba3f5a307c38117d22d4c4d784390f7e20a405f85172ece14847f64509905214243078ff28fcb1ee49604509817e14247d185332849142605f84390f7e0e045f48b5317f6003c1068829135e661c3f2805d31623e8c0c288990a2e3fb42be85c50a111f9641487e51fe52ffe4ba8cd497d310e4414871b1eee2eee3d892c09093) (ReplayFast.packedGroup 6 0x2864031806100ca409436a87631302262447e88bf1fbe10cc0cf901187ca4042812c05d143201840328825104215ec44180870b8a0fac2fc907b2f29073e80587ab14821efc80e8a3d0ce618d431681ed039e23f44c08e472141407e9c1925d144a1eec508501d81123ffa80bc869010d40563d899c2a017402c52090138d0e2882808cd1b1429403644c80c69b1322646c44fd794923f5c516500b9fe200a40158043008a009c802c7ab33853fee291851b1ff53ffe3d58a409ff7289404e8a089fe319f45104fedacae175e2eb85729a1b1bd47e748db86b6236a62ac52d0f2e315210ac04125ca314a043c2151602021c5ad87b51a193e3e44c87e8871f1934327846b035a06dc1c780409a2306b40db8d109a1b3e3c10a8aa511a22d1a4d5c36d013a442c90689ab0a1a4c8c6864f8f9f1e0002627cbbd189d3f964578d229eff14b48d84f6d9efe3db48998b389fb318a4c9f4d9b8f8622546cd884d0e8615aa7ebc7f9112a1f0c39c884d909e213420581a09fab1fe431487290d953f4e3ca879b10a13f16348920a9f8718ec5a14ec7898245cc3294a778b86152a21fc43f14ed34de27b87d48563117c1588ec700b6015c69b4fa5859a3c2453783231499279619189e51e013e8631487ff0fa93e7643a885d1f3729240598a2c9f3363445104f9591423d7a7c5c111073d2fae90e880317d63ef42bb4f7f8cf2357a5d4c803021e2ea27b6c6851abd3da637a87a69e9340bc2f1856e9e7b1934ce787149d7753b475d8b009e77369c689809d0a1d3bbe04f8c309d774ed44589561167a000461ccda708d2344c2878edd013e30c461c88269ca71fcc4e64df588de14325decde70fee4d6c5de4de790025fd440f4da589261bf42d195809b23487409a85869acf1f1cb71948b0629338e4018595021e175c6714d39812214325f1c6311a0514763fa859f10490a3e1308135008101ce27587ff0c5264fc3ea8037051e01cc457859f20ea065441240738c521ffcc9f98cb09d61f5414780730f7e124c6278d3900824cbc5f1850b0a3a19acba04d39837657fa039c4eb006e1e9c0c7807320ea143445782910fcd1f5608095ee851f0a3c62786290ffe64fcc658537092613ac01b858b0a3a333c3da88f1037606cc3ea4ccf835a06dc3eac041083e5d0228ec6290ffe64fcc658495006e53a42f18a0b1c2a1d3c3df867b16c219a4ab681ff06dd0a3e3148e390a6e008c66787ff327e632c249849509d600dc45787e30faa1f7c2cf977930a61e9c96688250b8253a4080818f141e00ec70a81bd0e364a740e3851d051e2cc228ec6b10aaa20d44dc8e91117e1472690c7f5243a04442bb97e51759341617a85749807229c4e742938c521a4c1af91f505260204327864d0376119c37a93b318060102149c69306be47d48b786930dea0d7c95881bb0f7e4fac1498d0525fe6784c0a42938d260d7c8fa84672766010414987d699ef29945738d0b1571338626c846709192f1e505805b22e520be3148fe90dee27ec32693c50da11d8631487f31fd21bdcc65864d22e6119c02d8a0b1a05092ea9387ff243a2f1a10ac76116020854417824b0002337e314869306521bdc63b482f842a20bc04498e09437449423485330d265f424cec7f30b6637f41e382c1046603ac6b3839f26a618c4038850c8c1720044ce4215967a53245808b47042a24f4b70421596022d1ca0886870ec2085476a98b1049622bc31687f318c908565808b4728221d8450d8215001e5b8210ac7611602504450d8a6b1662148437a862d1d7e08543054c9186ca549c670809d1922442a50dca6b157e2bb45988f431346286c02e8b5a98db31b4b4b4cb3813a3da2636c08929c9300e14983828ec31d845804bc989ba300a215caa5167a19ec21545bd90022f2416081190476340c9a985bc98cb0d3415c85ed1e751d863b08b469807169c8744bc382aa04525ccc4ef047623d495440c78fe6031a3b0c761167a14e434387bf2ece5b7a3b0c5390ec22a9416980008ec314e434387bf2ece6382311c687006a137ccf745bd9d5603aa239c7b114f9103e6c8876085070e648698e5705061992129d88d2a4d05ee5f6800081d70e64208840f000900d634c88a309be438c01a803f096a66d201acb990a721a6445187ef006a43ec0758484806b438c12985390d32228c5cc84df011202cc01a95270b7a00ec0bd99b50c4611cc3778bc327f232cc3a84253973214e434c88a30fde137c867879704a61434072910884a7228c86787930f2e1e5434c858f173214e43f784df0166119424280e501d632c49ea862304a62f0e02d80570bd1094e9fc8cb3092e4c943a8876b04a61b425ccc021090920be552807d168d00ce6d2824b150602fc019853f0d262e645e18f7f18ca2bac5b1877116220b4c8928469105e2a8c1b689b9150e2d1445f901b2856243c663993920ae300a632c69317322f0c7bf824b150602fc019853f10ba0004169912508d20db43da8a8b151e1d0454d8a6d105e406ca15890f198e64e44dc99e30f3a1e94d0f89fb117e0e645f9818498070614cf1879d0f4a687c9184bc386522c125ccc5eb16270ca400049d7914e30b2194cc8117da1424cb388ae84973db45cc8da51626092c297915d065241fc580432993ae2d6c5768b5506522d3c7a38b3d0dae02fcb8f8bbb9786)))) (q (q (ReplayFast.packedGroup 6 0x19cc0f88a3d034a07bc50841f7863a07cc065819f03da018c02f81f7038e24c431781c119aa33fc5868bdf14120cb450a480f948a022451e41f383e62882399d02d114e2872127c551147a2164433886510b628745168a450b521c04a0441f980021ea43d78be1148a28443808d132f2107ce0658627049e21bc52081f30f2e1e4c3e187c7149228547b1832f03f228b4a25876083f30184032851f0b8e17ec4ae8c4d1872410a0f9c0cb049e21bc52081f903da032c127886f0c4e19f43348f170e364774399818b0e5e292489b81c70e6229044f781f310b2219c48b8a1d148a05dc2038c432c0206f20f9c9ef144a067c0f985cb1452203c82141f380c6017c41689b311fa32540f990c30f5e0c741a080ab142239f450e49ef945a21942e38c672f1921be0448e8b13de2912127c67d0c4e067c4378a410f7e19a4127800090df28f433e8627005200ac02280270086073cce286770aa221bc720800090df018c02f86690cc6071c38d81f7319e42822a8c86f10fa218c43d85511489390680d86d5147a018c3cb87c32896292451682170b8e39027b1c85910b64b245224e8b8cfa09444878767203507e63138f1b2085032e0658a1103f20ce248bc85b25562922372c045008600ac0138029122d154650e8a49225628b20fcc1f9148a032c5088bcf0aa228b444c89cf144115460fc8a45011228f40e7800f14521efc3728859110228742e18550979f00a40158045004e010c33d89178f72670a2a8c05f00c21fa43f38bfb063a0dac28b8a150aa22822372c1f9148a022451e81cf001e28a43df80cb142200a40158045004e010cce280d312fa261c60289610f7228c433d90090b8629247b1851717d107e6065901c819b21e44308f9a8197073c0fc8a41122e032c17482eb063a0d7c1b283a3143a28248f48bcf125e29146d7903101a628f2065c1f91482245c3df80830dca28240668517179e032c1af90130fd9032e0e78a45206228f40698989117e2604472805f00c2287419f80cb23d20e8c68d80af14292f3e0fc8a41122e073c044805d179e28f450c8a1d01a60cfc4c488bf2f2a3e848084917922e28f47ce8a45179e287472dc86b11023e6a5e7c3cf2e1d245e3df80890d022f3c5f38a45145a21e450e40cd83f229040e780cd01a628f404490311489034e014802b008a009c02199c50ea602fc48b40cd8dca282404181f914821efc014802b008a009c021805f00c2260447280d3019a0c74196833f01560b9450a8a1d18320f3c21e8a4516c2405248bc06300ca1d7c85086d50dae19bc7f78a308dcb07e45208365052728ec51041f9a0861b940fc8859052628741e787ab1462000404f8d13122d07e674586e503f200a40158045004e010c72d90049f430e8c1e791e914393a2e18e834105ca0f3c50e4e5b8c4e020c02f80611872265c47380d3141202646188ff10c9d30e63e886770002288478d8a3c8dcb07e43728a09068a30e43d48a451f960bac50e83a307aa0f5c8f4892d189a1eac3e88a310cde288431380b498730a4c50e8c391f96291261cc293143a2164014802b008a009c021885b10de21c45248a3d145a3a2c8ee95b72d42396c33c90048dcb07e43728a1d06820a4c3d48a4505d60e8c8f4892d189a00043d587d1146219bc5108e6d18710a4e439829314891b961ae82e883f33fec0fc429390fe219c43e8a2d149208ac51e41f98a2e1ea452282eb07aa1eac51880011b4e30d20e7c1ed2016073c5228fa11fae07e481f903300c601943df835f0a2a40c49f587ed147a41144af8daf0ec61b9451882931441411628b8a2d1492171cabf503f83f23e84805904514821efc9f5903ea08b073c821c7a91489034605780d083f3073c52281f920671ea452041f9839e291402280430056009c014901503f2073c5228fa1201628848189032a07f073c5228fa1201640c451e867314622884819c9ef19bf243c39c8cdea0630114021802b004e00a403e901483f33e843df8a1d20162f3c51e902d03f219cc5188a21000214e4169502d863a0cfc3f6853d141107e67d08bcf147a02cc52487bf143a402c0e78fd7148a18b40fc91e92f2a0e8c1d583e307e228647158a15100213bc3eb924d314e36327ebca451fae28747a3887310f229045e78a2c9faf21648168a4110e2216c7eb502d8f7e308a7ccce7502a50ce63d78a40834b0694031805f03e60ccc19d8339143a29047cc8a08a04b1ec4522501f948a40763da8a109f6b1bbc1bc4fa19422073c722c7b5148927be3d98a2486f318b439386cb0f263ed20e7c1cf146218b480586f703da1cf452089ef06f2248c68987618f5a28921bccfe9182a0de437b864d0fe6632c3b084a72b5a37f4bc84c15b2825de24f7c1ed2016073c518873d1482242e3d78a108e7b1cf43df862d0dee19347f487f300ba27bc485473d8dee3fa43f9862d105e27ec365873d182a062c89b921d1f4130563df8e44839f407451e81cf182a287443e888110d63e6c5204c15839e407451e8c15148221ec4318fd6982b402c3df901e839f402c3d58a410f7e407c50e81cf063a0cfc3f68a090a7e28820e7d00b0f5629043df901f143a407451e86730fe6018c03081cf00ba403450c8a2d03f210cc8f483eb0746409476741f9a01618b4031805f125a24bc47e8daf03f23054850502580ba) (ReplayFast.packedGroup 6 0x22a40658a0d055a017c0e3833b142a07cc9058e930f221c6c6a0877714320fdc74845f18e022f4405b45a790b203440658a0d0d22017c19d8a1d10ce21cc5248a450e0223ac22785f10dce4efc0f5433380be071c19d8a150b4e0fc4b9c892c8177292405d8a2081a31d84516833301a228743728a490f521ebc5228a110e02344c69446e580be071c19d8a1503e6169c496891322d10346068889f2085034606890428ce3062c32740d1819628343488701237a03442578cdd0f36207a068c0cb141a0ab406898468667032c506869110b221fc4328871143a29245228333055a1c04c518bd11a55169e19d8a1503e6018c03083f1086516263d086688adb14c46c2451b9a26143c23590970e2d017e02280430056009c0149005146a017c06584211419038e948942a81771a7426f8ddf0342038c40482ad0e6a00140bb80bb005e1882289c7fd11223c8c51987351bf10ce676e850e866f0ab419c41f983724f72068c0cb141a00043d487af0f5629145088a31079e1a5c85581b908d23b74328405f808a010c01580270052017c7d740a9901202a43838bd080bf1e4c3e18a4900be218c0fc8a3c80bf288419d8a1501a228643e18a4907ee07cc02f8a1d2f2a15b44968929122630147be851320a9017e0688a190a36032c506833b142a1f0c52483f700be26cc5c38ca70e3628b40718a3d232228e484d904281a3032c50680d107c60cdc2c48a1d080629242d38a21146a1a2c333805f0e363a822c4c56d10fe21cc43e85888adb07ccbca805f12590cde28b833714410ce61b38d4681a30114021802b004e00a40688fae866f032c50680010f5615b451840d181a228843c987990f2a07cc03180610f8629243388a3d10c6146c02f892d136610cc74f9191143a28a451c97ad09260cdcac586c91446001438d8ba9178a0efc522405f91ca313402f83391411146e0658a0d008a010c01580270052145c28d8a250ada4012338c79303f31eac0fc8a30841f0efc3c9879900ce083c410456d8d2e4c32068c045008600ac013802901a20cec50a8045008600ac013802907e228742b690048b4f219442d88630b1328b452288eb147915b60658a0d1c3a242a19cc045008600ac01380290672401219ec0ef00810ce63cc879503e6032c50687d10f5e19bc8578a1081a329243e18fae80bf0cec50a81f300be018406843378dfa410a199c87b10e2219451e8a4514921c045fa43318b86171c76741f1865e07c20f9c1f3145a147c1988a1d066e28441958a15068628240658a0d066628f419c8a490f8a28d40ec93f10d0a4f04baf43398662287419b8a11065628540f98a2d10fe0114021802b00c2009c03280290b8e17ec4ac8c051f5e032c50693f507c620c2199c33d0662287419b8a11065628540f98a2d10fe0c740658a0d00c201942e385fb12be256419c8c050ce21d245108a31147218a4199433d866228741958a15066e28440f98a2d10fe032c5068045008600ac030802700ca00a476785c30bf6257464a89d301564fc47d743318f5229142b68a15064a0cc4508833d141115b60658a0d0f5e1eac5088a310372069219ccdaf0672428229dc893079e1fc462c8ddc83e707cc50a832506620cac5088a09143a0cf60658a0d02f228820f9c0cb141a07cc504833d0686284450e82b900021ea43d58fcf0b4e291451884cb8e16173a19dc0cb141a0114021802b004e00a419d923b20090cee02280430056009c0148fae83e70c740f9890a86731c6c0658a0d0e3a28e451a862d03b2271a0f9c0cb141a0114021802b004e00a40f98a2106721a2c7d74339803e356458643338d2e37aa197d29703560462149c7f30ad907ce0658a0d144256ac0d5853b003e39aa0f8c09d252e06d49ea41cf85824d420d2c2b9079e543a065c043008a00a4013802b01963eba069c0250a6e03d4061889b18b9032e0f88a11065e290406580891c89032e0e7832f148207cc50e81f11422032c3cf87a303da01840328a3d017e396c3dc80d31462063c33d8fad037a192c01f803b0526291400784cb259a069451488990af6292451685c527910a4e0f8901c834b220c26540d3865e29040e78a3d03e628740f88a11034a032c0698989117e47a41d28292865f07c44854293995628620f9c1f114220ce40f88a11034a032c3cf87a3005200ac02280270086073cce2829314120cbc1998a3d017e1b9403181f3111e226c4538a49148a28b436c8e4283e719ec031805f00c201945f881f317f2145c3ae8a15130202bc2c4432f865e0cce0f88089203d0cbe0f68293004228f43398a2114623ce40004293b43628820fbc8a51ec907ce36a86d70db228c4522867b1d3907c637a80ca834b032c0f88a11057228540d2832d1411069606581a514820c7414941f1819606945208333143a07c444d8e4483e3032c0d28a41063a1e645e787e8834b0cec1978a1105722852065c0290056010c022802703e6670c7ff81cf005200ac0218045004e07ccce180cb033e06940f88673147a022481241f1805200ac02280270086671403180651fbe23f44c087b1148a022451e80bf0dae1d720d2d013063a1efc014802b0086011401381f33386073c3f487ed10b21ccc28b8a2d034a24044b0957f0f62291400788831452171452441a5863a00a40158043008a009c0f999c303ee)) (q (ReplayFast.packedGroup 6 0x1efca93879306da61bc3bb81f328aa14bc6588b0b23ae21cc4a58755101d21ce0948797251e4efc038480f83e61efc1b6820b0f7a1f044a594f31cd107ce0f9836d0f7e082c242c7bf29e907ce1b687bf2a4e082c3ca80a51ade0fbcaff40358f7e549cc378795006a02946b7846b1f120e3c1f789fb101d00d63df95270a5e00d4c69869b1d1207cc1b18cc4806b121401a905e890b1efca93986f0eee1e5c29787930f2a00842428cc5210649ecb55872b1d890db683087bf0f7a021c82f836d0f3221cc6488897964e26ec571487ba3f6293a439c7bf2a4e216e82f8c810f7e5a321b6c7bf2a4e417c1b682c5190254ea1b6c7bf2a4e417c299885b0f323f3c1b6485b8f2e1674629436d858a1efca93905f19022c9c3cc8c9114c2216c1b68185168a41843de80870f7e21cc4d989130c2220ce1968a7e86db1efca93853306be46641628c810f261e641dc8ebd106649fc1b6932e90e71ef404385c70f821efc3cc8795297a3c344f483e31d7a1c6c93f8e1690df3d2c56f485b8f7e003ca93905f19022c9ca9d87bd010e1efca9385330f26278401f90610f32324453091fb15c60d7c9d9980705ca06bc4ba47d98f7e549c99787930f2e21bc3ec857728aa12acc5747d98f7e549c99787971ac21f643ee91f510b61e64235864b23e521be3df95270f261e54c9f81b310de457ca2a841f24f921be3cb879524ae1932432cad923f6295a419c7bf2a4e1ef43c987970f2a20cc01f849325c24ebc68b8eff096a2f3442dc071231120ce3de87bf0f261e643cb87952f5a0ffc20080051d861254b03480f8f7e1e4c3cb87951a061b2c3bb872b1fda4efc67448098d1a1c4493e4035b1a6634401a47778b2a549a3b7c8c115e91d864008a2709522f8a2c8c3170b220c4a3afd2e516d24b9a3aed2e50a5a3c2a3aac03515ed1cce2e588768e2f26bc9e38b2a8dcf39cc57946e582ae37ba338cab11552220443c8ab901122af230bcb270ede2d0a2d3c6d309824d022a8c037079e1fc44448d04860f1a2c31683068a270ee4925444f80b646dc8bf4333879e3dc49ec83330f3e1d521b6c1af1f150cd61b683cb06690db6000835d0f9614d404e86f5196a5134232850d02324f4ca7c433b8dea53ea19ac6f529f60002199c46304be4f62198cdb71e01036637a80d885a3611c41382ab1bf909ee15686851b6909ae1558dfa84a722243f88c62849f40040db8dfc8417549c297889904a507ce45195270b2a32c429784df21f604bccf790e883e31bd40f841eb8c5634e20f0c6830f8620cc665879b04f218ea068c67d03c2278a066c2b903b20d249f892f71b320b9a065c801082e0e6c715810a8177261454b40658476042a031c05700b203ac72b40618d3a482a02fcb1d01122c7a022cb2f16422bac55e814114d1010e01f8a1680572b7ccdf8b2a8053235c013c029004e00ac02180451f5e017c52080cb141a1efc344806110b2350c0318065148a03347ce8a1d147a275c30b406580c2216405d805f1482032c5068089185e28f44358a1c80c7018405d88290196283402f8a410d121efc5168c6d10be0da44e58a4480c302ec41480cb141a017c52086890f7e01845088c0b236a28f40318a2d208a0cc44ac8c051aa220b41688a3880c7017c52080cb141a018450887bf0d12302c29c8a2080c3391405d80cb141a017c52086890f7e018c7c789cb22ce28b450e851701a2284402e8a1907d6018403283311d0a31aa068c05f1482022403180cb141a1a243df8f8f139607ac5128a1d01a20cd4504991f144107ae50e8a2d0176032c506805f14821a2448e8c3f1412008c8fd827b142903460658a0d00be290403191670a2e1a243df89cb143a3e3c51680bb00c2019419885fb12ba259464a88bf1c425e5405583f117122852031c0bb0196283402f8a4100c6018418e836d06d20d5c5048a1d142a0fc421997f9125902ee0658a0d00be290434487bf00c2019452480b3145a034405d8a451106225c3f48a0906ae285419888408177292402f8a4103d6469c05d41eb80be29040658a0d06c6407205dca3d1d9e017c5208a49016628b42c081eb000202ec50e8a4901a2017c52080b3145a3b3c0658a0d0d12247461f8a090046183c1358a1483d7034402f8a41016628b40658a0d00c60114021802b004e0194014871b0e72671436c875f130e2584bd8851722cd02ee524805f1482223c05d8a2081a3017c52080b3145a032c50680d123822872068c05f1482396c43c880e8177017c52087bf01962834b09800080bf00a40158043008a009c8028045008600ac01380291f5e032c506862700be1774485405f9216032c506805f143a0d6c0dc80010f523d4c7778a4480bf02ec51e855100be071c19d8a1503e6018c03080d114320f9487e8de881a31d840658a0d008a010c01580270052034425a8d0f1f5d03460658a0d0372017c89491f91dba082c7fe8650817702ec3809042817702ec2d38a1d01a2032c506869100be071c19d8a1503e6018c030824f149207ac1f18433125a244c6f49177143228446478512849f02ec2d38a1d019628343488045008600ac0138029066628447938fae83d722442278e5d03421cbc7e9867103d502ee0658a0d01a222a405d80d10f5a28940658a0d0d2222a41568c73049e1b94382871125ca05f47bf8a208dcb) (q (ReplayFast.packedGroup 6 0x394246dc02f0a1d235e000846911ae143476e92c691af00043d0811903661942467c1b90d2e4002466c6290ff2632c329419b8002344c61883d703352326000846b007e00f4947851125460462460c1950ca522de689819b104d22d63f8800111122fd4410888d8b622f420cdcc310002369c04f819a90e705943f7485b8a6a14423a0c7a506860d0452f832f14f9196e31886d08ab30004bc8846b0002369c689850f1dba360c329419b8336192c28744798c4e64fa181c0bf08f1066e9b3809f0a3500c69488030833306ac46d410f8a462982074c52314bd035e06e80d70a1900d60cc810f100600dc655803501d23fd4ba0859f21ee08cc2008063078254ea074c035195613ac401815d02b6156432d902e806b32ac087805909d6200c48f815d151a33bc0cd80e9006a1e9a074c4eb100632ac02c891f02ba15648178499007a043c5468cef0336064c11294551cca056c01b850f0a0e1e9c3a0871b10b64a8c074853506221f24181866690b7066408789f129f11d0601b8ce310e613ac087880328aa143c0ad815d0b821d0442d8f2113e2027416f83110f52162a42dc03719c621cc2e0819910b521ce42c934b00ce535242dd47b0e832d645a590c710590c0e2e083030d0a522403c4479a4a62d2a181c10f100651541d1819919c61aac18183bf29710c0e3aa866f09d6141c28b803726960c0c5508741188a2a92181c4eb0a0e145c2878083006e0c0c4d9945310621ebc8d443038cde243462682cf0fa23db20ccc10f00b213ac4018303033232ac23c90f7151a1e549979741205e056c32d849919de12ac0c6993e8cb7200c087839b21ee124c77b8d9100810c0e08784eb100600d4181974102ba11e695793a519dd0dc62758803274a5152181c035021e13ac401830319564e94a4990f6860713ac4018035255e043c18190f70f460aecce786950fa6194c132888c860700dc087805909d605747fa88730cf61a34b2e97e1123d0666401810f02ba5d042758199060621cc6af84eb02ba200c087974103320c0c4398c410a1a10442008ff510b605640a78ce31d5211e41b843039006043c0ae974102b213ac8af9493060632ac9df858686e313fc75485468333043c208840102ba3fd4401974110b613ac280850510e6357c33e8199188200941b89832833313ac401810f2e823fd428288730a0216849518199274a196cbf0487380b2573c48f485b8b3a200c21b81bb23f2361c2828edd1882194242ac8030c563e2a3e0d21d325a206440d93611b4a19343dfc11117d51ef659696a50b8600dc58f4777825e026c1b993d88eab3d1454292f3157509e640184eb1759083e0d990da83e72224201820e82071efc0f98b450002040c3da8f8c820709e429b81f3020600d43e087990f2e4834886809d135604e428680c308ca16ea13cc7c102061ef413c81f30b163e143de9061006a040c13c87771e861efc3aa8581164d203e57091fb16491dde58a89a315b91d568b18b2684f307cc3df8b450f6a00d413c81f3020641843df8f8d0eaa2d14000880f164e3eec3bb853714c1203e08181f30f7a543401a8f43010e1f043df87930f32250c64a893513663c3459383b926d11dde0f9835f0f7e29843cc8797241a585c04e932b26111d561af905f0a8a46620f9c0010f8207cc3de803502063d0c04387bf18da4a2c4d9891310b601748e787930f321e5c29b83652e22443440d8e98890b0ec4b5c41f391361efc00081f32d1a226c0f99383011237521cecf9f0d2a0e720f9c1f30f2616c46fe8bd10e1a20820f9c793283e207a081c1030001049659b80891675040e08187bf03e612140928754890b1a6c1b18e8883e71efc0f9810284f31efc58c41f3811257fa081c103090a040c29787930f2e476c44c88550b52207c411895513d5049608187bf1b3a53d2081c7bf19022bda01ac7bf2a4e07cc42c8125020600d462787bd2b8d04963df81f30f7a021ca8181f310b21efca938103189e2d12081c7bf001e2d140f987bd0f7e040c3bb9503010d040e00781f30f7e1ef408182792d2e2d8c4a58754804f009c0924725804e1c92091c0270245072e01381ca8fdf009c87547dd804e24e23ecc02727791c0e0138b848093009c02446c5804e22da335c027119d00b6013802c88c7009c4664395804e22d21b6c027119109e60f988590f7e549c3c9879704f2141c285945506da0a443f7835f06d640aa1b6c7930f7e549c3cb82790a0e142cb6894550206003c0f988590f7a021c3e0870f1ac2098c75e902b168a1b14a8142798f7e549c0f9800f0a5e1ef41ca80868207003c0f988590f7e549c3de87c10f261e5c3ca8c8106da5434636868d1c0a203c3ee866b0a1e51542358e2902061c445ca804104b6611a081c12b0212040c73a846304f2109a335c80f0fba003c0f987bd06da543434687bf2a4e31b470288590f261e54281864d339e194438187110fb20a3c335812f2b9244844a3845c901f003c0f987bd06da543434687bf2a4e31b470288590f261e5c283850b0fde51541af902a86db003c0f987bf2a4e1ef43c98cb130de14bc6b7945523ae21cc094871116c507ce3df95270f7a1f043c987990f2e1e541b68777196261bc29781f328aa5b44087880f1ac209941318259073223046b791d700e251840ce48c192961edca2f8110901f) (ReplayFast.packedGroup 6 0x11ac32986c1031a124463d82890e36057c055817481a303445ab80010dee406c57e46518dee0004a54902717c24d822d5c627285a0002068c0c500a2189c4148001100e522480c85ab0f2e1e9408c81b31f7e56ec06881df033a652c2c8822515a60d1c57483eb07565b1a2d5d489100e0144313854910520004328940729aa46e46a586ef0cf22f843938cf50b560ee460086c9147a01648b94651a91235c4062901901a32aec0628549105238dc6b28d7b015e250c57490e1126a0f8c2a980f7171501463138549105200043ce879f0f261fcc4008b572972352c591901915fa11a433e901b0ca2365c35a81b31c6e027c95b805101a12c8e41485490fe620045ab8d4b15a652e43cf879d000202746a9854b129e24d464a89b120aa20c45748b2329f6145c1e58c349aa715ecb5e8f3e9a97189c42c940729aa1bbc33c87271f824dec3264b2390022b4c3f994b90f261e7c1f183eb07ee2ba455d834716460c526a3c6791f6934e6951850e92430cb43088d571f6517c61fb95a10c2105a681b892102d116365e8858c85a31c0444f8be10cf22f442f882d09a6349ec8744d2993d253d22cdc68d0b35349e1b48fda9a3b2aac52b8af31c4a2b622b8c7930f3e4af40a7814d062908f62e085711e85060e044834d034a226c0c182110479232604487930f3a000429790b9113216a48ed87eb0a0e0d5c35288c90c8a370a68bc6891a59341644d8f5499d3244c3084ce39226346456c4bc18a5e228c62e442388461cfc20c4591858616424ddd9dd11fd235e34988d6930b1ed45478a4f130a26ea239c473150d2dae4458bc116d612f49fc4cdf82060aec11d8d5a99ab040c724429d8f6a160495d829d151d332e29b836517091ba608183651b8e119423f86e89967000429b810319463204806809d01a6032462c8119241918060c2962707d6180256bc10315ad108eb2e842299232bc42e18af292fb34c44be4c8f8112040c00085a90a5e2264070900f26e216b41328e07194642f41ec4c81820641fc299808927521bd47264c398206226c7aa8c3892b311a4892904b0d261224288929112b128a631496690da23fa45148a0a98f3040c2d4852f11323ea4220939926e131ce4448001116b22d461885b31981319e42c8001103e22342d4934a849f1a5c2d98c31049d316604e8dfd10362f12627c1190a1d13f627e81188eeb00fc3ba4c45800e3f62621ca9d0f722cd2446c0011042223440f4c4190d220b261cc18318f2097c6fe4bf58e723c625f5c2bd0c5e1e9a5f3c1ab0ac52f3e15c8ca0978b0d84a204bad88265cd46234ba992ea142a2f9c62d0be52e1604e8b8519652e5604e8d7106962e169e9811896d327e42f6811896c7297452a8881135d2cee5b180b32ab527a63d88ab314be282405989e894131ec452f8a0914f92a3657f87b114be27a455949ef800214dc297853315fe1ec476f8a5f13de2aca46bc8d700012996a4e8b2e826304c459045f38e761b4a092ca9f0f720492159ca7d0f7229b210ec0011f525b2c40787e904a2008c532831d05fa02241b78eed33b62a344118265043a071c2f98c4f12950876159821c951b0bf4000859f1bfa17cc12f8d1c94cb0c7417e8001103e20842d8859f1bfa2f442f9826104ba34741b7480fad960bf4441889b010e21ec3dc880f14bd292644d836e948b2a54520c7b9162d245636a91148387070c9cf80228be724543dc8a950be6293a48aca5f05ee02bc779440f8c220bc452a8a5b149a071c0e49153052e19941d3871b122a103a17bcb1705ee2aca43dc87b151d242e4a6942c8b57000497285ab339e14144854a3d8f2a000432699cf22ae010251cc2e30a1d28d62358bd0946700045e98dfc94630f3c8c545598002066e689819b0ab111c63138d5308e24372516d5db2f8128a600086290dee289c08c860a90f721ec5454a258206178c00294bf0fb5288654f94751cdd28768e985fa943314442868dfd24d20462078c09d06c214d400f97c9265a03c250ac7a5065d284e63888271bfa0aac3bf4a11879e028c63188270f3e16c47e74a0d965a17042e28cbd1a962c7a4f5c80f156527a642c89ef115e00dc76f48798f6227a455994f9020654ec337800114fa27ac1af836514be21e46668f470a662ccc3f38a09006e02cc76f89ee94133d1c3d88b3715c22acca9d94f9167a22bc68c8913125a26cc5f9917d030a170469390ca90f31ec4a9d94f913d627a459980198f620d9452f835f15c22acc00080190b1e2c9443c89ef964a2b84407860f010e00dc58b49eb820619bc00087ed0a662bdc0f78ccc93d353e4a9d87b1000219bc7d1853315e925363e3894c939702741b081b91ea51386cda9847213e13824e3c7971dda04624ddc87923f6284c5528581006e2a522cdc10317ce166c5368a97149e2a2c7848985015e359454d89490c4e38ba4d1c5b512bf299458e895f157126065308b19156a257e2c0860e92b303940104955a47e355c8b4490f84be3782215c101060a161a094d42b09d62c84487871b0f4a1e743138c7716a62fc442c8aa30c6a040c7f187390856337c09a81291e6a2b041cf89b915d6588caac8ad491af14cc46b4947837223441b18d0f0a063d4a49cc7c70cc924c6348891f8692380248bcf972a21242e000846b2766010437a99ca92031cbc73344198832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c840868b1707f61bf484b843e87f704c4059851d16421fc444183fb1772238c58c444b83f20434098817b0a3a2c8452283318fe202cc4638c39066215421cec88f0166040c6108df70dca10c20bdc10d162e02241ce405f83f204343e591ad00be21e4590413182622c740bd84a3162904c60bd8b150206112c00089d10261112e0868a44826304c423c817b162a021c0fc8a79021a2c5c56e844b19f62c6c6c4839c826305ec58a81030ad6139c098856b021a0f3c522456b88f205ec58a808703f229e40868b170f962b74225856b00be33ec58d900d087d165e0818353187a0ff47cc940c8ad72c8428ec10d12c5139e4e8800088f3043458b84790739128e0fc8af10c462c6223cc10d162e017421fc7b9152905ee0868b170f9605ec02f839c82f7043458b817b073b1ec459043198172030a0bdc319113605ec5818af104a22c6218cc08710d204340fc817b16062b741ce8aaf063210fc58c8451858201743fb81030c5a05bc6ad86ff03be08ec931443f8ea607e453c810d162e2c6c21ec0bf076d0c661ce8aaf1632021c2258add10d205ec58185eb03f229e40868b17148a33ec05c8b1b14b61fcc18c906913f10e7656e817b160607e453c810d05de2c64522805d075e06141c5d88f14b50cc63f9808911360d7c1e78333259e04cc2ba431995ba07e453c81850896533c82a4295821a29020e1c6890e5a34b4c2581c283f30434522817b1606040c83f8af082f70c64086c00102f6043456e889b114a223c453832915e1043608187cb06622a545788693318207e4010810d1b9e414a086c10d010e2c0c0bd88831be507e60818331152a2bc4086808702f6220c590907f0715039e08186db03720a540fc802301ce1bd494a433182f60434043888306610e2e3d98b0284ef189c346894d0faa01f40818fc113f6351c402820f00fa3f044fd81bd04c242342088ef483f306e434a8363043e088c13b846d22b6346cc81410d95e2235c54a833102f604341c5869506c606e45788e6d03f104360818b190c4e19ec7238b19105205ec44c8f43152a1f2c02f8103071648ec2148aaf021a0c7c96f89b3122632a4210438b96322bc40008f3914e20082198c7b516410b462098e71098a63e49dd815b02ae378a006c00d07150b3e33d91c70a2a2fc43138103185a30cc5cb8ee503c64a2477e84f729a5003621f800c82f705ec57842bf9e6e0e72158c2bb0c050a8e02d80570bc5086e3f888891042208c5a191c31b360a8c10d8c310e1a16cc0998b0f057e0b3c42582b118c6547a167c7c3006e511c69f9426857f1024652834f0561086e3f8888916860a8c6cd821b1046208425b80371c0e1c4c2ba825f1f921fc444487c32386366c1518def109e1024ae9805509fa509c93387a315de28ca151c7c318d215ac428421b968622243f8838b001a100c2b584c113fd085eaba8217140906b630b989901122d020bac13707ae0b9a068d2cf0b923ee2028c6270fe61bdc02890950b5203448138da718765e42028cf370dee1fcc0288d132f22409c2358be1079e3dcc458405182ea3cdc068889b059e2d645968b1f0b8a01420bac6f72036189c2cf8ea31446305406882252a2a139c235978481a31bdc3f9862702ea0344081867b1ee6022451499ff0e7a45cc776851d0f8201ca0bac6f70fe6189c2d4902702ea00fc130825708f2340a0bac5a9204e1fcc63c8f370dee189c10d867f05463fa432687af035a11ac0ba8119051e1854667421b8fe631e437b901b04360b4423c82be85a31fcc63c8f370c92165c15fca910f5e05d658f817516b1086e37b87f30c4e3fa441789fb09d6385451182bf04350a8e2d490270dee3cdc3f986270cfe3fa432681ad08d604649b0828f121615b48ed85170c0e333c25140d1a9721bdc80d8f370fe6189c458867920821c9c6a386c9031a27ec12a9205023237f415180d114150b3e3d787cb29721bdc80d8a9085131fc463940798f5e3fcc5528a9d0f521f2c234901b1d520a2497e8a950fea01e4ae44289a0361b543578973136a3cd2112c6271e360b42107c6270b7d05d62e58051168503463138001104a4d841e383c908d62f84283864d0ca6143ca54867f037a14c495140518c4e1524414800100a203445338175041e2b4c14486f718ce16ac55d83f71e0226cc4d8890d123624d42a5857b204e0e8c1be82250d961b4426191731e761934329850f154219fc0cf80830eaa0b3a144c20f15a605d40688a6700a21524414800116ae52e46a58b951aa60cc455d420f82ea034453380510c4e152441480012b6a2aec1078b572972354cb0b854b15d246e449a89b1192d083e313882900021bdc633820f0af637f42a591cd126a1c6c7bd420f8002409c32883c7079214c4947417581a2299c02885491052000408c81750476083ca5c8aa10dee13b46338be309f6409c328991508d6067c0d683a3077e14c44d98a85212614444868083059d083e11d8d4716a200045ca809d041e652c55d93d315d2071c18e8cae82eb000408c87a510522b4c0ba8b572972352c5ca809d139606cc55d93d3150a3efc1758f0106ba2d441d189b92cfa2ba20bac0011b4e05d44e3882e82eb000408c84ed204e369c55086f7203620a46338f3715a6189c33c867f16a22a148488ae913ea0f4c5e88453087a1144a8485e10012) (ReplayFast.packedGroup 6 0x3a2c61f846901c617d41948ea9198e2a1c16992e513f60dbc28881290065183e5a286270d260114307835727460d3454380010a663a2c23483291d52331c67092e513f63cf409485108c1f01145a2860f0d26040c61f87e932122c44457807d2a91183e1a989068beb1a4c2fa810318ae2c4a2fac103114e41da28ac53312b1039624b86cc808b2d1457f80451fd6040cc8f8bd901ca000220dc27d1719039657f80452822145444580e52a71011628a888f15d6222c5a985f51fd62bfc0598b2f006e017c0818a690d6e01145fb80010a4241fc2998c3f150e008437a8c7f063a2af451b8fbb10821ff44a484c911d222fc2468d9327023e9c232846901060f8c1d194952251011657f80b3006e011475b8c3f0a661454447841b06de038ca9d441b95fe30fc9d18ac72a71011605980370a2a223c4458b531fd62bfc022841b0002008446f45159fd62bfc059803704a23adc588860f14d2145455e98b12a91183e7e88afe8a2b17d47f580b3165e00dc02f860f0f762bac28a8aa28beb21640818feb0bea2a1c6a18aa315fe584ca6045f5968a3fac42c85f5157a62c457f82512b6517d60f6885915fe2d147e8885915fe02cc01b8bf704a2312c5888eb71fd62cbc02f8a691f761eec64a8aa312ba145459d86b70bea04321efc0370572292c3118d1b05d20f7c09a8413254a23fc0f281531ded188e52587a10ff249fc301926110861b4c36584ab0e31180e0c581e487bf1e8415c87f9006e346c1748135190e60d41ef91f3183d17262098f1c8b7f02cc3978d3d05462daa2c2d0b708b90396081901b08d2280c79c85331d52008407299c10a210a763da8a6d053a2a5a2b5c2a310ae214c08188b28a471ff402b841707d90af615e8cec8797001c3ff8dc881cf00042e480e70b82148c7a1808720d216fc37a83cb06be15ac8fa8c8924fa25d41af838305d200bc325918887970d7c3d18edd070651241e586432db115ae081867b0486200c75e863d2e11148e2e480e7006e37342998c9084df040c137451d81ce040c2e086b91e86021c3ff800109d6147431487a70dea172228ec8291e861ffc08184eb29b218b43d386f5268911b6316860a81cf180c7a180e708da14fc251c7391eed11b630184a2876711fc28840e78a3a180c7a1888b0b0a039c2b5886f076602fc29186d908da3d643118e108b0b2494595446d8c06017c23685850b0217240738ccb0042191c3378ac515e5191e073856b10de180c29186d90a3a3d0c44580bf07663554311d74712fd11b629186d910de14743018f43111602fc1d980010f6a1abc05d897311ae332c4d3880b08da268c57940e781ce14fa23ec12b02a511b61d183ab0fae06142098c4717aa23fa073c51d0c063d0c44585c9094606e43448103181611b4663894708fa039a30ac6890835180e30a86028c2f549c27587ff0206637230ac037010e536401b851d100e22bc76a85c88c0714744038037115e021ca6c85c9003300640f745c98f6a02ea2dfc7b12949006603e80188a3b1474000851f02063d822d5c7fd0e6d15d6403898514c915ae28f8a7a8aa30fac97d4073800e01ca29fc51f164d148e594851f8b8e170c043803700bd147628e851f0b8e021a28fc51d006e170c02f451d964e19ecad444a38f623d621d9c5c10766128c94188072d2e322c7a344a38766128c043885f0a3a040c42c8c232a622c9c28f82510f76639228fc3b309465ba4043451d8766128c043885f100e3fdca8644a3876600dc02f85c315e60ecc01b805f0b8621642e084a30a3a4fdc40382510d0e1bec28a97188a3b0ecc01b805f0b862c9a251c3b3006e017c2e18b2707661704205840d000a00dc02f85c310b21d0c634879b20b22bca1d9c8070b821ef4978916529aa21c41d98bcb0f365eec57943cd8c8e29d213cc35d2285025e4ba8cb480730f3cae18f951ebe4e0c6c582bb04f200e4a548dfd0466397c1e68443012e32d201cc2bb1ebe1bdc5c786fd1e5e027c7e78443007249fc51742798b3e01a40848cab04f10a5604d829488f30f3c051882481bf205440c85a9026a09940208cbf0962186c0a884b50a0e046406f93f324de4a8a06fc1350082037c76d444b8f5603a221fc52314d50fee56c886716010e2e2d88dfd0b3e1fdc9b08fc7199107ae3d081ea846316c46fe859f0fe608c45f1436190b245948238cc284431f2c11087af1d950d563d0850a852b0d9c6ec425b86aa5d7c18b42218f962d7c766809d0a2e2db428f825b0442144212dc7cb1d9a2d7c04e851704b6143427e87a92bc5096e28f87cb16da2d7c110c46903f31eac59241e1803e0d8447b8e7e82f7087c12d8220821b1a0c39781e127f1017e081810d162e07e453c813101662c5402f817b163a147459088830fe2112c56e8881052e0a5458d820d0dae1ee43ad8a9513120bd445f838b15e215d41d189fd14b614fc651438b8a3a2c8414a8b1b02f62c740868b1703f229e42258add026202cc58a8881041a1ee454a805d030a017c36b82970eb6262445f87f111060e2c55783e516324e041d78a5a87173174c588f6b0a662da435242958262147459087f11106043414a89cd14890a560bd8b1d03f229e42258add026202cc58a851d16421fc4441810d07f6208441185750dfe04dc14a8a9500ba1f5c7748185155e0d941c543fb8a3a)) (q (ReplayFast.packedGroup 6 0x1a24081875315560004311853301c618b418380593346082433440e38ce22af455581030002584c4418abf156a190c3308e8d0a66038c559875312da2adc05f87fb138119c647d87b3155a2ad43448627155614cc5c946618c862ad442c8c2f0ce1190e02688fb156a01343d98aad0a5e038c55541eb8c86000429b810303d61fb2321caab0c861f8451d8ab48c87190c5554651955219c402680b310c22afa321cfd1156907ae1b299a503d60d9417e41eb8a6e07ac04d8469155507ae29b8aab000231dc23481ea8c1f0ae403746098f861cbc753943503c60a8c9fb441d88d63cea0d4c7c5035249221b0c2290051043642c91650ac24d2c823800106c2190c3078b431ac6057415185e3083a12f4304810c8c9b38ccb064643a6b64d6220ac417082a001439a84130de219345d884c10c861b32326c6f10f2a1b2c321c3852355183e42c8fc2821b043457e46098e5e3c4a2fac859272e1e7478f90468a4f5df4330404f89ae137445497ab2766305c0a7817d009e374215fc429057e118e0449283168907360e68bfd08c50afe3da804c85432b8c2fa8b090f662d1415f82a114c10afe0598b270a4e05b401b87b3168a220c15f87f1163215f45a081030a7e33542fb87bb07c6259454d88bf0eca4e0453f45f595c6182453085f511062fb457b45f581662c9c01b8b19168a16042fa46098c120a861508af68c132d1466595348beb02cc5938b450a4202cc593816d0bea039c2fb45f596821ecc584895b12de17d459f80bf30a117d631480811c722bda222c5c31fcd0686059840b081a0684002817d088a135c775871118e253e20d0c40b081a001426b8735034222440598b430c42162ca9445ad8c561e8c4fd81bd10aa1dd204dcc31013628621b3c3671d2d165e1a384dd09ae1014730458b92a237ea2aec2ad276114f6704850b0a1a12cc2dd812d175d011601a880309d6040c81c872b1b8a4c04022932e8a73200411d8e2b1d562f8a1b8c1030b2a61bc40184eb06e24abc08844e7934a325475c4441807e40f20f3c1e703d21edc1428f1c87cf2f0c1cf43cb804247ac97a43a9864229ca1c4c88b0c750b4644587fd05a216aa003d5270c4e0e24003436b853617e2105cadf2d2e4152003c007079656b47b941318862223c08183530b56073c61e84c51b65031e3528a5305a90136019808902062264105836b075210a402684e70882031c2d685a90a5e1e74283850b213212b46de40c795222bdc44c80c7001e02cc0988af9010e0dac0818d2314ea0f9c57a867b3162172c49344e7875200cc10584e708520004166836b1132040c63c8fa90a5e19ec464919a89cf082c3dc8af4888300cc105808915f50136019804d0fee20ec64743a98066082c22083a888db1fdc46283bf0b2d110602e8a9100ba20ec08180e10f76266a1d4c0330416061456c846d07522bd405982c50262022484d80bf010e27d43cd84e70b962aac1fb8837136602cc04382c50262172c4fa879d06d63254c5085172ca22c242d48441146a141a273c10313ae19ec5608f04875300cc1058ad908da22645fc8f83075111b608184e70c11110644c84410f3a040c7d485a90a5e209c322850686d70dac44c81031c7635fa1b5c899020614f43f5836b016602248a88a831c76021c757855d17e206140988a9b15c6172c435909114e9082e019889902062b3c29c97670d26082c71d968c841700cc08185392ece1a7c5678a7f00662b3c0448b410b16082c567846d167d162e3f98ad7000111b6081853920de613cbb386930166021c044846d0e3a1dea236c53902065d9c3498acf11e5082e08185392ece1a4c567820b14565a32105c0b3159e226408185390fd65d9c34f820b0262021c044836f00ba031c2aa80bf0b96296441b403380660002165c1030e36327c10641298e420724748403380662d12022cded046604443668c99092a0012019c0330252011476b8abc8537012449b404585de0a6c094858f0c1e01142c5429b8252040c71e8afe8253011409488592a1a2d144e78afe82532d14165812918062bfa094c03308da2d1430781290bea17b415c834d17fd04a62368a8716a62bac14b82cb008a2d140198e69053618b402287710c1e29a45438aeb067e14bc5ad81030fda0dbc32182bb0252200466f90c9050648bc1d189290859190e0228771157a2bac3078a6902060614685891313664cd42758cb10ffe2fac4ba446d859614bc5a28033127d0b2e5a282cb150e1a2423683690c462bfa31ec10305760ee41648c011d7e02fc321446d8c1e011408188af240e162a165c045168a0b2c457825115fd0b2e0f6804529ba2cbc5a2860f14d200cc5ad81030f9611b4181862d059613ac3ff863d157a0cb405786470c162b52323ce951ef918f65b4953a85972d143e5804516b6537423683030e360b2c31e8abc85970114098862d03da183c5348b2f0a4253745ad803305de02bc16590e110020f8c78e8119340a54ea236c60f14d22cbc290804516b6413c55e80af08da190e769813088db183c534904f157a02bc5978521128a13ac8278abd16a62cbc0228b5b168a040c3a48ca7169a11b456a463d86a630fc57f4623820614cc89a4569832e15a40f2460f968a0a6c0818dc706ca17d6019953a825318b408184eb0c1500ce57f80010c1e2d1434980450a66) (q (ReplayFast.packedGroup 6 0xd2e318927886730d2c15c90970abe4fba024c7a11a2611ac19c401b8092230c00d45fd813a557a295c29710fe14ac0b693031f4e0e8c03f87630bfa1b542bd88248ce72ef440b8c83046637f220ac84f17722e6a1e4c729110a1bc46958415109e4d841e4879517723b12338c10124790a363f8888923861f0c634828c83e70efc3fb8889080607cc6fb884f174237ba233c8890fe21bdc5f78bd11772119c46646618fe2222445a46518fe22224a1046438a6a0be230cc2bb1b7d18261dc82bb05d60b9c1ad81be88bf0f3c3f98e9a88ab0d1c15c831280bf017c58f845f08a90e2e2d9838a8a472e3c40c936680231bdc11881b32f2211ac00841579c563bdc0ab812b0229144e39c87f9284d13c60ab852282271fc420488890226056c0d444cba3ee11ac32981b305c6313a243c53106962e1222fc05f163e00043d587af162e369c54a4459858203ac23e83a086e7017c58f8373248111563d48b20889f1da43b588a90e0e31c45e885af02fa117c3108411850e05742628004867b22a4731858c80cb08e41198065000a124419e43ff8f8a1d2a06ac3ff01a90a9645484d709ba00149d9968b08160a94b4f4401855a0d6c22d41e187fa07821cbc7c3112a45d48e2884d0e8600121bbc0411bf6132a0f0cc19185639540a98512829b0d1c15c840508b24ab40a680571cfa0c443e3860282f305e429a81e101e10dce02f8b1f0f5a2c64578809516050c1600981ca85ff1f144ea960d08310b0e5a38037163105c616397ce82670254000412f8f6600ca04ac67d0c4e31dc03c80950dee11a468784f1258e14cca5c40b5872e0e6c3c98132812b19f431384f1258e11a403c8d0f1d5214cc04a80b52971025603c867d0c4e31dc2348ea9012a4bf401882fd25c5025603c84691a1e19f431384f1258e14cc63b8701297101e633e862709e24b1c2998469198e31dc03c8701012a04bc33e862718ee01e437787110e0213c496385350a66145ca2584691f5a1bd404f972b0a1e00bc09682e7063a0dd430494d502e21e4c8798e370f522af453480af157a2cbc5ad864715a905c609780790cfa189c278944b258e14cc29a84691f5a1bd463b8711013e143c01782e706ea1824096972b0dde1c0475481330f4e161c40280c108023342097c67d0c4e01e423487c702e22404097417185720b0c7d6412f8f8e19f43138c7700f21bbc388870109e211a475486430f4e04bc7d6809f2e56143c402812d0266334417f841123ba3a9a099c455047d04be3e3867d0c4e31dc03c871109e24b1c29a853308d2331c0d981df19b20ddc7539337000a10140b887670ed646bc46d845e80f319f431384f108d23aa46638c77026630c46fe850f25c6063cb1a8e030cfa189c27892c70a6631dc0998c3108d23aa46fe850f013e1bdc38585350a2e512c6638217025e22c432a945100f238da097c09f06e64b8c0c789fb025e0a3c8158dfd0eee20341cf844f276a085c24c8f49047a18643d78e36826719f431384f1258e14d40108533289611a47548cc718ee194437a81b30cc22e7c6cb88ab013e143c0178133025a0b9c2c38487060a50d49e1845f06e9198633e8469198e06cc2788ea90c4e31dc97e8d8e8ca319f431384f1258e14d401084691d52331c63b8e4f1f5a121c97e994d1a71121e33e862709e2512c2348c770cce1cecc0a848680f301e43d7828911e113c63cb929108d23aa433e8cc709e2393c5f2460da3ea1832321c67d0c4e4bdc2348ea90cfa331c3138c7703b2077c72781191ae218364ba88db21a1140e18692f689e311a408c81b3198d0dee36886cb2cba130c6a042fd8c561aea17cc1190a0e142c23292e30081092608c8ba88413167c6558d2083d7369c28d85031dba194a006c62d0f861fe400640e3956a040c071804d100e1ecc556852f05f24574cd240e392da082412482fd006e13c45548661157a220c0718e8f1559038e5578ab101c629bc0f58a5122621eec6bc8a8b12b6259402e8935117e2a9c2a6938106f63e9a278c2fd09e22ab43d98abd155624f4c2e44f1911e3a3a17ec0010cc22af455f8249041225b455880e314de07ac52882fd00ba2aac49e8aa90aaa533c78142fd957a038c0f58aab059f30fc524825084932ae40448abd00326692104cab104122ae40448abd10be2afc27888fa8413194442c8ab10412038c3a9860d10d22af455f87f1081a1f6c0a8824906be0cca124cab110d22afc3068abd0fe2194442c8a8b0f722acc16782510c85082607182091572092442c86510c1a2af402682c5156221a455f87f1144a1d0c7bb833105f9183642e8875157e02cc55842498c1a2ab43d9804d157a09240f581030ce22a2c49e8543145519c630686438f762ab2306c249155630fc128835f11366692124c24905f32aac02687b3155a14bc40381eb01c630fc1b782d305f109261048ab901c629bc554829703d629440818ab10cc22af43068aad15561a1c61f853317d20dbc55f805d154e15541248d1e8c1b190c3308abd15522aac10481030d0e19c431689e300b61832338cab901c629bc5598673156207ac528800f017e660c8988d55130e25844b68d788c87000407181eb0042190a330c0e303d600843d98aad11f6190e33d8ac51555082604491dd157a3ddc47d40e3956a038c55c8089236a6692071c643156a) (ReplayFast.packedGroup 6 0x5c0e182770142022c1b9808908a20834043874b08da0ad41338ed301560c2c04186eb1e6a26e445f89b3121a01341d183c71692383c35d8a910e3235cc1dd408b816a00cc05087f70002005c0b7805d038609dc1b9808908a20834043874b08da0ad41338ed301560c2c04181c11e6a26e445f89b3121a0134b658533199a2a441db87e3103e1b540458afa876f017400081c3011211b437584510e961fdc04382c102060c541f187190daa20941d18e0f1f2635cc539430b8fee000408182c11ab604641aa850f0b0e14cc185863f0fc620941c38314856b046429b8d6c838724740e14277816a00cc044805d0e9605bc000801708a2083402696cb0af6021c889837284cf02d4019808900ba11b43a5816f0002005c228820d0386070402685212d95070652a8a4d135e298c1db8a5e802f05bc05080b500661d2c3fb804d06e6021c00082c11e86139c5de80170af6206c6fe82331cbe0e7c1f180f723c652f200bc001016a00cc3fb8103058202840b784e7056a356c08c801700d22094971863f0a1d005e00081c1016a00cc02680a102de0ad408182c109ce2ef43ef87e30a6e008c2f0851702321d2c043936104ce47fc05585ff002e58dc3b48c99000a143c38d84912901099e236805d0112040c73d8762838305bc05a80330fee000408182c10142356c3198001020607041ab87eb016a00cc02680a102de0ad408c874b010e09dc285809104cd09de2d8881708de2672133c00102060b0473d82b5023211b402e850b25c658dc034827707460f8c5798a9115c63e4c53041c1816a00cc02680a102de0ad400081190e9611b402e8089010e0b0408181c10d4a272437584e704ce37f4285808320564b8cb1b8c9900d209dc1d183e3297a26cc4dc890d117e2bcc5488e0f1ae629cc7c98a4c89cf1fdc000810305821bea15ac7f70002040c1608d5b08da0174044939f0a66070435d863304cf0f1c3fb86ff0466099c51682b482df000450d80b500661fdc0008103058202846ad862715ed028605a80330fee0004160838b014218ac0b783b58a2a2bda0b7c67b121502860b78001016a00cc3a5846d0fee0174044804d06e6021c08183b508a218bcb81820d20d21cb4b6584e91216139c5738a83135e20b42c8816d0a4226dc3f08961014217da273c089199a139a274c3b50d0e380a273c0890e9a022a1dac16f00020b0405a8033071602241b98103076a4e7c1ab859115061c840198719214a2cca1dac16f00020b0405a803307161d2c236805d038a2b8c59984e714fd07161da997f038a00ec03444e7806602245a0820d076e2cfa1dac63102e105be05a80330e9611b43fb8089009a0dcc04380010582040c0ef8197032607449c8906902de0784c8a837b1362276c49a92a901ee154a0f0c0330112021c106961b15c66644599416f816a013400082c1020600cc0cb93910bc2064c0c581df07161fdc044865509ce145427d85b910321c2c07584e909e902d60008103016a05bc1a981e1076a4494403948e89cf00041608103100202043148d5b04760dea0b7c16f076b02d4a794329926a400a13bc103322d09d68fb89dc82df02d440380010582040c0b78801010218a42de8d5b076a06cc7c4416f900e05bc05a800104ea0ca457b427582de000413b827515e509de34691250a665f9a13ac0b5000209d4498953484eb021c1b985c50206000434689c9100e05bcaf880b5058209dc1a68fa323ea145c08c91ff015625d42ff82e7078647dc404871108d61e6c28784af09ce20b4418871b07c61e2c4dd827507d9139e4d98c9513a509dea9a80b582de201c1b9808700020b04081870d012a19ec313894d170236fc38f95f10ed619a40ef82770daa1c1438892e301de1dc421585870b02422c05585030a2e02d41d184e710151dc604a8af28ed7201c45798b12da51c7e08182c10002025433d894d1b7e021c1a981f7187a303c94394c30156145c769470d8ed64d12045c08b0e3e1c323b5c001069a30fcb7247699da60dca0b7c807010e0dcc00082c105de040c3e5852f138a1ec43b588cb0b1e2cec3b88ae10ed229f459b9343069a2e8c8338ead0e360c0c400816f19be356cce388f507cd1dc6000852f012a19ec7d196d28ed753cc0008a1b15ed0ed600082c1020620040408cdf1ab60dec1da476980021b540b786de8ecb218479a89b51b5e1ed4c4842d188260e241684317910616aa03dc07b062d1d8e1e3915b24a91d6e4418de700ed11b644d846c8e97201c026885908da31b239ac16507ea10ba1f3c3e7073101de3fb80890206220c03b472195ee114670c84508e3302245db8807009a1c3404480bf2df626c2386c0bf0f961b04a728f3481431f2c3608089100e01342bd8bb729ca01743fb8de7103e0c2c05f86d51c0e028407182c11ed61c6439a872107c62bec386871f1e691c3608181c306ae1c3493a8c4e8e6b14cc128870d0a211c8605f94e50f961b0497d8af88e3f26d46d783cc8e33040c33787e90fce0d5c2998ccc814315243e586c129ca0bbcb468251332e0284758470d82064a8c37dc6331ab51b960c28ad28db73b7432546c1810e2d6235dcdfd05f11ade38f9926849b093434f464b8a1e146c235864b2f211ad678e82bb1c2e1bbc26586c900ca363234fc3951b3d19f637786290d9651743649205289d)))) (q (q (ReplayFast.packedGroup 6 0x4440388d5b01de36fc022808b010201d40988b8f0b62277c07240759002005c1c9802b0232040c1c880711ab636fc0058155008a022c04080ef022201d44ef80b30b76124498a86cc81030d542878533204101d6022800b1002005c1c98103072200ac08c811100e203bc0aa808b1ab636fc1c380750d9a4c54020826305d654ea03ac49722e612a428740458206005c1c8802b023236fc038838727060e0ca9d402b9002040c00b8393207218c42758bc3007a340c022938301aa00ac9b5873b0102671a015c801020640e40058045080613ac9c180870066005c5e1839119120354214812d024e017c318839301ee0f8c0718bcd0b4e12ec05a8f430aa6253c49a89131362645442c885d10be54c47aa802b14ba3e945d34045802e0e4c4008103207213ac3188bc3007a340c0aa800b01164d042d389df193a04c40bd401787c6200400580e30206011403a8017207218c411d92a9014205645f18a270696552c9a984a7094a1c6ca00800501aa53c40a78eab010e02d40448f430e9e20dc7b989b3122626fc0e281c725fe2a4494683a905e1056600b92a904762004081903900ea276c0ac80d5077a304ca9d4159802e4aa44ed8801047618c403a804506e665e40ac816f29e21cfc2d38c9d02f7671c251808082df00cc28e80872d2e64544d8832914c9056600b92a913b601d4cbc81271d560114050823b0c62200400580b313be125c9a08cb701164dac05a965d338e138c4df8078814308ec0178760802f046403a8801020632ac30580a10d8e0e7c00b810302324e9400580e1177a206c15a880e8143028400b813191062ef2050c131020604643058cab0142002c4ef80172f6637f40b7800502b2493c9718b8f00d20e14366416f900209fcbe189db0d99054ea9a80328263040c08c860b0c5a4e9405080750016022c20b8ec92cb902869c18017823201d4081801680ef4d1401940759002040c15d807707720e0c95480750b2501de022837300ba00cc400810307c6002c03b87a10232337c95483a323ee0f0c5cc871b28020a1c0458059029e105c04390c11362268449a80a10ec2289c25384a5016a14742a5858115e614ccae68482816b14bc30e40a180661b546f686f9096e12c459d880b0f623b7c4f7861c80ef200408182bb001640e460086190b26161c0ac8077011602841198385227d0286400936f0d9a4c548fb408b8dba467a03bc8010d8e4dbc8fb84a9094e143a022c8010016040c01b84eb006a40e403b8425008a09fc9b791f709264b8203bc4eb10020354cb584950b3a4cbc2bc9365046610441cf87a32f390116400810309d640e4104801780664e949a2400b82060b04000800b006e200c2758087002e37142b2903b0b3e16542ce932f008a044401997af0466530c4578ae3164e43dc1cf8f6b07c60e8c8fb8a611f262a6a00bc017069a002c0078033268a005c1a6800b001e00cc16088030002040c27587a70c4e54d200bc0170016003c16088030002040c27587a7006e01dc8928533187e1fb44f08699007e1c3c58589bd07fa073c9b2856880ef000400582c11006040c27587a70116005c03b862b0c4e3144521963701421fa405a84ff0f7d02d600582c11006000408184eb0f4e18ac0888017001e00dc287859d0b424cbcba68437115e1c446ed91010b590286313800f0c72523a045c1030a5e61bc89c87ec80ef002c0078033002e200c00084eb15ee27e49a240178016003c01980370002040c9cf8357002e0ff403b89c90fda1fa4011852f115e022c99782a904461ec40db8af48117005c000939f02060d5c00580770582200c01a99d71392008c04584eb0f4e35240cb81112241022e18685ff02f65d0a03bc6950d361a245034017820639ec1ab800b0582200c93a8f788017005c209800b000267f49cf8af68017005c20987fd00020b0404580a1016a220c6b483171bfa2ef426284f1078e35740058076816b000405081190116005c209813101661ff416081030eea02d409c81c124c223fc0a98a9304fa079403783ec816b104c3fe82c1143e311c0968153063609f40f2806f047d028604580170ffa0b44209813101660004160810307161dd40b780a1016a07046238c7d025a04520e0c13907c102d600b84130582498405a88fe82df38ac318823b17ad022e00b841302621ff4160808b02de07042e48e2b1dee08ec36e812b28c623fc106d9790a71070600080170ffa040c160816f0116104c09880b302320ad45cf8dbf2946382429e850f0a66177c23781e51d562eb20b7c01701161ff41688413026202cc160816f03825ac43fe8a9321ee0fb46ff856a8383005c3fe800102060b0408c808b082604c405988ff062a0d6429e87e30e6e213c6778dee82df005c04587fd05a2104c1608103014205bc18d82451c96378c0958c7d022905be00b87fd05a2104c16080b5254a0d6405e984d02b64f2a05ac7fd0326392c23e8a928143005c3fe82d1016600cc09884130582040c4f9862f03be5c0c952926126aa136c1ac84590b562eb40c687e133c6193c9a2408b882602cc3fe8001110635a418b875b177a1d0c6f784db13e6207200bc37300020b0404380b50066022402e87f70e9602840b7801708a2083413b82b504ce3b4c055830b2056022c412839f073609647e6408b82de02d4019805d0002) (ReplayFast.packedGroup 6 0x36bc6bf82cf0d0e3a1c54198910cea0fc497d8c42829700d4a9d4143800221641288131806a35fa060c001009a00d40608127812a5b4a060c03501821a1c6bf40c181820dcc00580b3010e0054000858f017e0134297803500ee040c3f68ac106de2a0c3b28baa8183000400a880309d61654c3797030f7d00d6000801500ba0aec01980350a5e049c0608373109242b2093c6d50dbe189c33d83ee8183002c07180350166021c03b8001075e040c4e8809300ba163c59d8015018227044d989130262189c33d81270cd104c60988001006a163c57d800b01c600d40598087002a01dc02e80330002163c08189d1017e2cec06089c1136a36bc70d83f1026233346aa991d150104c602e8103000200d44e8858f001601dc1d7852f00660b4c6948250818300d405985cb010d00d602e803300020aec00a8035073a0ee41af808703ee0b2405f94c31d7e0dcc0388081987e2bca038c5c506523dea01ac05d0066002c03b8001075e0aec0388019115e0944579808106e6200c27580351d7e5c0c57780c11cf102062a4800100ba01c4019800b2d2e0064457825100ee0ebc0a1407180ee002c00083af00ba00cc01b80711676020409881438016268c56c4131810201740388b3b002a02fc01b83730066002c03b8001075e038c04a86df01ce0ca44a1897f05ee042c0988fbb14a904c6708895e82173eec526408180ba01c459d8015017e00cc03b800116522cac56f8a7b0db22bcc04a8b251776384203bc001002a040c3e5891d0d1201dc02e88d1128e350c83f80330a2e14bc223885901ce0204360839d0ace0dcc070c3290b02256c0454081802a000403b8947088e0dcc02e803311a214bc07391b5017e1a2408189c71a86216428b8363123a002c0718829105a22bc4d8832914ba02bc31e40778002040c03b8c2f06d266fc8e0885922ce021c085862701c2005405f83730a2e002c04080e28217000403b8c2f10b2040c1b4800b2382021c00a99bf017e459c28b80e3088e02041b940b5921e1c52045c1d70bed01de0008689020601dc3f3852f016901de0458001123a002c3588689002a038c42c80b5016614bc2c78087017e042c4c589b3122601dc3138095071e008c4e3994d251e243c093c1c733b101de045807682372e0c08c410b800200541b8844681cb189c070ccab1d7d02d600580e30002247404585750065022e000891d00161ac400a80e30206022400780e1017e022c42c8883010e262c4d9891333b2071c21080a18016203a045c00102061fdc48e800b0d12050c10e407596f20dbc5b040718d021cbc44590f91e524fe48d3878f040a199a02fc0890065005ec8f8ad8802b00040058017002a1c6c03884eb00be046477b80f7011601d45de9383026221640439069206a262a03ac08b002e01c408c8ef709d638ac095811500b203dc050815700be005438d81030066147405a80750d72021c0858a2701ca154c95189351eaa26c4699410b9fc64d12072c0870a3a1c6c8b985530a2224d429989b12dd220b205ac08b0066147403884eb00be005c08c8ef701ee055c11d80150e36200408182b1016a214404390351a9d02d600b8071023238ac8fb823b10020ac404584eb1dee028409587a1002a002c08180b51bda3f8c25a88af0e7263bc288809d05c605c40f38c49151902d600b8071023238ac1e0808b00661474275805f1dee03dc05087a50f42002c08184cb0aa6253c64a80b50a2e14dc27c87e30fbe0324174925f0cd2628205ac01700e2046477b80f709d6017c045851d144e154c4a78c951c5604ac08a805922e61e8405084cb00ae005400581030a220b7c04e82e30fda05c432e81e918922bcc3d882f68117005c03881191dee13ac715812b022a052c0508157020614bc070861d0c3e229c03a91f70962129451340759dee38ac095820c80e3005400b8801020640e403a8cab274a182c07780710222042c31686c30dba1cac1cc808b016a038497291f102a502d605a80e50b6254ea072d3610b7502d6043800b01c6040c02e91f10c12225c45785371945022e4008103207201d4038860b06aa14cc3168af680eb040c00a801700e9020605a8ed280eb20046558d810c1500566558014808b12dc4f3402b8a0e3b6425b84a90d91005608180171e3a00ac0228239046604644008d5b1b7e1b1c03a839b0116039412485070a160be423784ad2c6e046c7558431010200542f088a728b5046e4008103002e3c746ad808b056a00ac11980e505f20464285963725c636fc283846f095a01d43638045047203846b493830bc2062400ac4c702be0052072c0171e3a040c04582b5001604646df852f01ca01744078bbc81cb005c78e88010206356c31681191b7e53d205ac0af200d022e00b880102063c746ad862d023236fc01582331bfa53d2040c103089a114c3f540758056040c00b8f1d023236fc1198071071a44fc03a8dfd2a7501d64008103002e3c746ad811900e200ac1198dbf071a44fc35e88252a75011611c8233006a484c99780050982264a015c0171e3a20040158cab00e20e82015c045005612dc25486cc8057005c4008045023600aa022c0171e3a046440081030a16143c29993a5204100ae00b8f1d0232040c3058017100201048f887a30c5a397c0a940179002002c081801707220e4c0aa802b0232)) (q (ReplayFast.packedGroup 6 0x2244d78103016a038cb65867b17e21cf45f488591eea3e448a940b58a6e0d6494396ca8167005452e80330f662c140598b2714ca504403b80c28167005452e80330f662c1448e8b2680ef040c4e48537002a002c07a809d17b600943eb9307076501c614b800b030a1f2c9c089fd07c60fac1d183ab24c21b0468d80330c060a146b4405d95c22c9453e8a5f1d06558a00ac04d100e1ecc00a807716762b6c2c78ae2802b000400581850166021c081852f002a163c45187e70fd60c7402e8bc106ca15540528913136601c470540a5a20a038a02ec015009a163ca9a40158a5e040c00a805d11a226a202ec0150a5e02cc043804d0016017401a81c322ce24740718555063a029448e852f020613ac8568595129640ac66287ff0bae0c1a02ec0150a5e02cc043804d0016040c7a0941301c61554358805d014b0dcc74f89b312261ed45d38a4e80bb14bc7a080e30206504c34a800b009a201c0598087215a1654c37908f1a2211ac0118c45017e5b44748879b038e02d41c74015809a00543da8a910182017400a8a7515f6332c05980870016061402683ab07d614bc0818297014a31fc6b783731d3e26e445f842d067e295a052cccb0016061402683ab0166021c1f5863501c6024c8a9892d1252244c60291051a163ecc74f867b0c4e04c41b980a507dd030600a8ad880bb005456c800b009a201ca79805d2a760d3415c80b900bf17b45ff405d80be0dcc00581850166013404394f307d6005440380e30f6a3a7c02e89b30632338c16b405f801602cc02694f3002a14bc403810309d642b42ca986f210648dc38787b516163e0402e8c7f0fce0d9450440158a5e0134403800b00be005418e8c3f15c629fc193833f01c6298415c8bdb1942027498382610dd21442038c5c1048611d200ac04d002a01c461f94f280e301c400a95f9009901c6059800b00be0d340718365002a06140268807010e1ec42398ae10f622fcc52f8ce91259017e00a9345009901763d88a98806b54d402640158a5e013416980952a69002e005805d0065002e02f800b00e20054044800f176e0a0440980bf06e615ec0438f4307c600766db88368017002c01a8ae300e2030400e88f9176e04ba060c00b006a2b8c1b4862315ed01c6026805d8f6a017401a805f153601343d9803502062744584405d80ba00d402f8a9b020602240198035253653ca02fc00b006a2b8a02ec00b006a2b8c01a805f00ba2a6a02fc0e500be00540608ebd029606e4038894b06e5052e000835f0206057c3f680350066039c00a80e50cde2d0405f80872c36057c1af89b51b5e585c010814b224a1b7c038870f0eb20dcc1488e2682bf00cc3d980351b75052e01a8af6828706341ee40e5806a00543fe888f0285017e01a801510b2017c072950d0ffa050e2018cd481cb017c02e8281152e405c54f405f80162a3c02e8b3a801710a402f80770016039459d805d312d039602f842900ee00d4231400b80be00d415f805f085201dc63687fd006e216401a8015001633541f18e6f11022c9a03bc0b3009a2184043405f80ee1ecc019805d00be18d401a968c80ef01dc0a140a1865e26aa03bc05f006a005459f80a1017e052c29f8b2702be0b0c072998f0f7225fc54d832900ed039601a8af70f96057c3608037006a052c593800b020614ccb0998a5110603920afc03502962c9c02f8015167e02845a0800b01c6040c1f891fb19f6298453f8159b23e2bda0a5c05f0f620132050c035091e017e214803500161f2c05086c1006e02cc02f8b33164e0a843c280890a6e03964c0803280bf1f2c05086c1085200d45848b330f66017c15040a18002002c07180e50066013401a801507e252f44d88935001e20a47a183730142152a0a1c035161103963d98035161200d459987b5006a039454d852f006a0c22072c4290016038c3da8807105200d40608ccb01ca14240a140e5885200d400580e30576332c07283cb333a179c0a1c865164d04c659a8ccb14c502862bd80a081cb027c76e8808818300d454d40a1806a0ed401a8b3280e3005405f8033006a021c0388b2680ef017401940358016040c03b80c10daa00d433d8627041e023a01ac0a101821b5401a80150dbe00cc0268089001e1fdc4128821017e0dcc2bd885911065b2c88980868143028434380e50261028600a80c101ca1b7c01987f70daa00049b085b1103e216400580e31106021c04480bf001e0dcc0268077006a3964b6585c5105a26e445f98930746040c0508a831b8e19d418e83f1085a43d414b86d71501039606086d5006a01dc08186270cf6193c130820f037903060008143002a05643fe808701821fdc01980e50296530c05f809506e601c45794159828619ec0008627006a01dc005810304de04642c481dd1dfa11ac27b87e70fda05649b28443242d05660a1867b0002040c01a807704de189c2c48efd09ee1f9c235800b0836046410787a501ca052c060801502b2220cca699e307cd05661419361115d052e00081430cf601dc01a800b02b2052c31381030cd23be40f1820f0ece3dda0acc0890066050c000867b018201dc0818e871b96145c3da859a828700d4764814282972e747734143806a00040a5814302af220c1288d7e828700540a5800f028602fc060803500ee000400580e30206021c7a1882d136a) (q (ReplayFast.packedGroup 6 0x108c47f80bd2cba220c1ef4093803202d4003810320fe02cc0038103016a41fc0498019002a002c72988591106021c2aa80a5297902ce04080150066039c059803706e616047a7800b147d02ce00a80e718da02ca05cc0b50172040c83f8019002a0d34a518a4b0fe626f205cc5330d260bea05ac01915ed02ce043800b0aaa024c05940a59aae0292059c0a51aae3c3a003c0150016040c1b28007000203d46e38537013a332c5ba88830132009410980c905da04646438df48133027429b83650206371c00a80f500161bd423f910b05d24c1c288407782d621ca003c0770032332c584800b01020064043801518da040c03b98c11996001c1b985c51eae5ada03bc0190206056403b408b82060274cad80c918b20464b88407786ca006400a800b0206026430b80770fe6030404594a325aa2e3c3d08ee32572610c930407780ee000204cc365020602640598e3501860002059c019002a040c45793a881330064659408b807602645d9407d80fa260c045407d999a1d341e640198032000202ec7f300dd0066072805d003213ac081807d0c5a1ffc7b4407d802a00dc63680870016252c007955d017e22bc6798251136a33346d783cd2c29017600c80370016017c00a8185128e01f4039867b00f2003c01988af3162347200cc00b00be00540c2801900ba039405989470cf601e439e8d1d006502ce00c80150016040c05a80b310b217bc63640b380ba038c00c800b00be02040c280b31ca6220c0438555194e26cc4898cf710ca0dcc02e80e30102002c0c28ca7136632547dd89b9117e244c00c862d00be040c83f8687012646fc20740b3816a017400c800b00be0054081803301664c744f485ee8167005405940b5803200543fc87f3016722bc12896e680bb0064316800b00be00540c28103069a0ae476a85ed1c3204642778b9f0fe6021c01988af16c21ec402e40198016006402fc0b90f9d006604080190a2e14844688a5514c6293452b80e5012a26bc0698a5e803302cc3cf814b0032345c1a6805e8033052c1b980810a3e002c0c280e31a0200648da80b5017e05ba00cc00b0296020428f8d0101c602cc1b98185021630fc00c80bf02de2954531815f135d05be7dd98fb12862b94bef8ae68217002c040851f1a02042c04496e68217038c1b980810a3e02fc0b78d65214e042c52a80d3135d052e05983730102147c4a3807d00f202fc0a580e32cfe05be1b980810a3e002c0c287cb1292325448c895d136633dc62086c10fe200cc59d85810115052e03e80bf0cf6020428f87cb316221640a588ff0156274c76989430d821fc4194803282971e6c00581031072435cd0940b3816602ac0a585ed27e204646b88b68829702cc1b980810a3e0054005818501c602bc52a8a6301ca1c5c5b181310066052c68080b502bf034c526414b8206189c6d38f6882630eac36c8581133e202a072c01903dd034e3a98881087902d6081907f14ad02ce1b9808102061f2c4e98c95136602cc69188d1236a251c42c80bf1e6a1b0430a888313dd02ce08180b305722da42f686271ab502ce1b9808113a6252448c894312de005400581850f96038c0498f7d1a120bcc3608ae507c60e2457380bf24062b8416d80790b6a00ca040c0150016061456f80b3018a034c53d808101ca2cac098834d01c62504489892d17e600cc0a58883016a057c1288af282bf052c00a808102620d3407180e51656002c0c28adf01a629ec05980c51282244c4968bf3006602d43f88037160a3cac292867b22dd052e0408131069a038c00a80e51656002c0c28adf01a629ec05980c51282244c4968bf3006626cc6e9808718da3c045c388ef297a3d0c96887e1059504c600a80d30166031401096cb33423ce45794019811200cc1a6801881cb005404480330f662c1407380e5136604c49ca80d315ee1a0436785be8263005400581850416021a072c0150112002c04080b3018a244c4a0834d14c9020600a80e501022cac0448566810300540728b250102021c005818515be0fac63680b301a629ec062810319f62ca40988cf1106252f438d8f430c5a052c4969057152e2bcc3438c3f0cca1bd44bd824a829700540408c6d010e002c0c28adf07d604c441880e700663d0c3fa80d314f603945928cfb165252f431680b3018a244c3dc894118ca2a5a098c0d301ca00548dd8adf14f6002c0c28081010e0a5c59283eb18da02cc19f80c5020626cc4dc88fd122622fc3dc8941085a2a5c1d187d71a36067c0fa81c717be1644b1b40e5802a2c9c94380150a8a2bca040c0e5002a020405a412f85722ffa072c015016603140818b050f6600cc44187e90fd62e942a140d3802a2c9c00a810301a603944418d23152e1eec582961315e5039600a803301ce034c05980c50016185432f851711a25272069c0150166031400581850206021c069803301ce082c4d989130f6a250454b8ed51fc9034e00a80870016061456f83eb18da1a2405980c501122cac069800f11de0dcc4d9891312820d5c465851721c202ac5c440d38112201c00a80870016061456f8c6d0d1202cc0628e191282244c4d982cb19e102ce00a810314ba02ccc8f8af2816702cc00040b5802a2c9a059c0b3002a297405a80c181a6332ca088c80816b0054593800b030a005456f8a97074a297429b8a7b0166) (ReplayFast.packedGroup 6 0x4c548805f15ed004e00381031a0a686ccb394f4801f038c2f580070016061408187cb002600542998017058a4e0c44d8c0d04a20c7400c83e307ee003a00cc37301c6317c53040178a66040c0038e3d0042038c00b8f3900323734a9d40198bd6002c0c280872a1a298405788330c8d005e00380792dba30fa00ac0e30026002c0c2851f0f9629d40598a57015e0cb400a837313a621dc4a186c1126a005c8018032802f001c0448661066235fa00ac0070016061401b82c5160200cc42f86468027002c0c2851f0bd6001c08199bf06d2188c0598a57015e004c548801506e600dc1628b012a1a0fdcad84015800e040ccdf83690c462bec005818513a632544d98015010e21a46534015800e040ccdf83690c46470469398ab15ea1ec4019938311a5004e057800706d2188c08199bf0bd6002c0c2832300263eec1b98037058a2c04a86864680270c8c003800b030a040c3e589490f6a246401987470c224e0c74683e3001f353436040078016061408187cb002a001c03880e3001e004c547886f002e29540578ad90f762b6cb09885913ca1b0444187b50065005e009800f0206005a009c07101c6009c005818500e6244c1f287470032298401387cb00261b04007810300021ed4cad8883006500660078019123a000200cc7cb00261b04007931d0d12002c0c2807101c60f94013831f00e6244c17881c7006e0dcc3a380810a3e00640038015144222040818a63026200cc3f885cd043901ce0408019000e002c0c28071002a1f2c00986c1006e2884440837301c6009c18f83a507ca24b44a78273090a10b428f854b0afe1fba009c07101c6020400c952b004e0c7c0058185074a003c0f6851f012626bc6ba8ca7137222fc18f83a50026191c05881ca804f003c03880e3000e040c01383012dd5009e003807101c6002c0c283e5001e020408187cb004e1b0401b83011a75009e0388007001e0204081830110f5003e003800b00e2038c00c8081002a061403a808718da1554007807d05662eac541851f194e0c9c0949091136a26e454c8daf117e454c1d38026801f002c0c28075010e01c400a8c6d01c6001c0408103001e2a3c5398ca7064226cc57189130cf642243ab400f80ea021c003807101c6006400a81033316003c54f80bb153635d433d9088801f00040388019000e005400581850f6a00cc007837301422882007c019002a002c039800e8143002c0c283a5000e01c4071998b00ea021c2aa801518da02042e28c1b12aa424448289b901fa22fc1824075800201c400c8007010200540058185006e0dcc51080b50142025403a8859110600cc1d680e7065224ac2ab40a1800e2eac05a8019000e002c0c28071002a00dc51083730102220406080bb153229b43d8803311061fc45bf80bf05aa15ec05040c1816a001c00087b502ae00ca05ac019000e002c0c28071002a00dc510989905425a32050ca8f15322a744be998c81331fe4529407180e20002049c3eb1f2501c6038939f0126008c57b83570032001c081868908e2070a049c91d15ed01c600c807101263dac42c8099110600cc15094f2813301c40498f6b15c6216400c8a83000e00540058185010e0faca5e89b9117e2a6c7c38a7e812700840388af71e72001cb464071820601c404980990cf62724043801518da2b64040851f000e0054005818520aa26e445f8c5a8133024c0038d7e80fb001c03e953a812701c400c80151586094403c88af00fb201c0058185010e00546368019000e020428f82b30c0204945d590911062533c5274071800e01c412880792b7101c6038867b00fa3dac44196e5006501f6038867b0cde006400380150016040c03e87a10f3a1e9408c86590b221f842f78093018e1e046fe819d04ae4dd203ec0710cf600dc00a800b020601f431687f90bbe1ce45cf851314a62fd444187df210600aa03ec081016619bc00c8007002a002c081809311061fc4063857b0a3e01f2049c019017e002c0c2803706e6001c00a8033053a566a038c081020627240498883016601c2049c007020627244a6803706e60064040800b001a1f9c28b80710fe2612c2e1809305aa15ec03ec019017e001c0408a91013201f4a9640998032005437340938c4e34dc7d6408b91023e9a038c019006e0dcc040801500662cec07380e0803300640448033000e54ec0938000803302240a98007820600640388365000e022471a803301165462003c07106ca006408180b520e2001c6408098800f040c0388019016a647c1b290712752216400380812a4e0dcc04987b30066220c04385c503c1022e038801501ea14dc012808b0dea028205cc03706e501c603880b48167148452b407180e202cc05c834d224a000205cc0e300e20064040800b030a2b8c5308a7f0172623c5a040b9811200cc3d985e7161101c600380190102002c0c28ae31666298403895bd016629fc05c808929e902e659f80bf16822204423998c8167040c1c04071803229845718081002a040c038907f307a549c58488590a7e0dcc2be88b91af101c600c8b3329ea006453f8007167e2b8c0408015011206b405f8b41331e26b403840a59eb62b82049c0191611001e00080070032002c08180b520fe14cc0108f3901260d3462e8c7f017204bc34c87a10f3a16440c5819303b6551c68d809f11ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec2e2810d016a0fd43ec836d0b0605ac2a7893512b60daa090c0b100861b0439180190e3618d40ab82170dca02ec2e2810d016a021c37186e10dae03dc09483e307ea27c43ec807d01a624241b6858302d60ec4090854b129e254c48688bf1ae60a62094c7f701761b042e2810d0daa20c44d889b9126a22fc0948f6f124504a605a807d0452034e03e812901a63c4c05f42298b8a12141ca8703048635142a542178176010c36080b5042e26c460d421780861b0405d85c501621b84371802912de24d4359854b0452085a014c9350b8a1c8c01482178b06085a014c7230a9e03f407d8028842f154c1ca80fd0e05010e31a8157010e1b5400c88850fe2358c02182a302ba001410b804c82a7420457d40998f562cd2043c0b101121b5c032407ba71a0672035c69f0bf5010e442863a8077164403d40258c5a1fe439c86cb11c600943e282b90172026404387a70076106403582d10086468201dc62d0ff21ce436588e30f8a13049f0849126ba4b4cbc884ef00760fe2043c08702a609a4637430195362a4417fc001012a070a17dc57f0b061fba17cc7f113ea07cc233428981ca0a240e142f791c2028419380be85e70a4466b40df81be4dda13bc5a904ed09ce3e2827281331f0c04c425180760942176c03f19b508fe6d3823e83e307c40bc42db9b4e146a107c889041d0b5e2a485e885ab15242db40098a92002208ac54902290b4e2a4849a85a3152424b42cf8a92127208bc549022d0b2e2a485e0859315dc1b942c78ade0dca162c57306e5044608883728587107c1b942bf8b4a0dca084c10906e50ad62cf83728567168c1b942b18ba60dca154c59906e50a9624a83728543124c1b9429da43a0dca14ac4eb06e50a463fa837281bf037c9d0428390da3e4a140c86b1d5903a60748d00825f04bc798427f82be383a0d4c409035109de40b8b7a84e70b045d6426f824a3dd2133c03d1791096e01e884484a30994c3f424baee60282122c419263108562968214848721b439a423f9a26192a11dc10104b5018e6b5806282f70f140bd408d8d16023211cc03f086d08ce29a829480a30144000422d8d161f9210ec68b1701086e3cb858881d70b0407542178e621352109c3491ab1083e1e78c60805f00bc65240a9914202a2106c8891821082e3f884d0841314b471642058a5a3b6a0fbc62d2cf5072e65c81ca81d303a403241ef858e0e2a0f4c3fb0099043e087801883cf221c1ff41e589da0462001c8850005078e31385dc83c336b402641ddabae01920edd7550109075e7708064839f22ec05a41cb910a1fc439b82fe800f001c2fa410d800e04320e2c0070ea9070e00395d48383001c75241bd800e1ef20dbc007141906b6003821a8343001c8144197800e4d3a0c2c0071d75060e00393fa82f7001c25f4171800e3d720b7c00724e5057e003856082b3001cb7c4157800e26420a9c0073071052e00391a88273001cb314131800e4d2a097c007296504a60038b66824f001c3024125800e085a085c00729c1040e003956481eb001caf440e7800e4d5a072c0072971038e00394b081c3001ca8440d3800e424a064c0071de1031e0038ecc8187001c65e40c1800e0dd205fc007150902ee0038b2c816b001c57440b3800e22c2058c007169502860038aba8113001c5a84087800e22ca040c0070a8d01f60038aa080f3001c5334075800e1f22039c0070d5101c600386a080cb001c59c405f800e1aaa01bc0070d4500d600386a68067001c5b24025800e009439487f9079222143788da31a5600d41e8803317a100d64428da3006a1bc43fc83c90e5200dc09c83d904ba095c3268cd3266100d637888850ff20f24394945710424b3c84b8033882a12a446e4025804a53e2015c00727362aec1168ae8804b1ca43fc80370c521bbc01986c9004a22440158fc5006a326c72e84c10bb655f48b982a51d6500d63948025005600d40d0402b804a224439486ef0066513c26b87f90c521b2401b84dd092d009602f80710ff200cc11c87290dde0d2c31486c9004a105c00284bb289e20fc305811900010096003805f00e200ac01987290dde1fe41a586290d92019403990490ca61a3c34880250fa6363416e91f707860b8c254914f0d6a1502039c00700be1fe41e480330e521bbc1a586290d92019401b9173094e13049f08fdd297101c601987290dde1fe41a586290d92019401b840311263f146108c9b0fa63b1a015c001000e01c43cc879700661ca437787f900be0d2c31486c900ca0f2401b945d0cfa151c41f802b073614f425391f680e31ca437787f900be0d2c00081192749017e3fc86290e521bbc364803700665abc37786290c9e2f1c824404d800e2bf201ac7c31ccd00ce3778fd4804f001ca7c4019800e2d0a00bc00715d23d3400040158a6a414a009c3cf116d003e2c2846080171dfc41340078002001c081800b001e2bcc02689d12da5003e003800f012a094461f889b2db9003e0038533001e0d7c01a8b26801f001c08187eb114e2c9a005c0070206003c1a9800b0a66280461f906f29e9002e003800f06a617ac081800b1a0a2fec0c18af7000e226c5b08d7e80172bdc0058033001e1ed454896e50bda046400382b906a63cbc33d8627122e35c493e846b0c19002e005805f2919003e003800b0206003c68280330f6a) (ReplayFast.packedGroup 6 0x1c4111821f03aa456a108c147012600f401f831d0056149c0db821514ad057e0a3802b05720c745e782e50a4e06e4b6083430f56297a049c14700560ae418e9097179e0b9c172809f008206d429340038b5200ac15c831d113a000c84b82e7104e00d604f8c70800716a466b879d2d7a1e4c1158da905e6227401582b9063a00f401f84dd0e0e08544138093006a095c1218002806b22744138cd70f2608ac15c8247000600d43a8828522f500d63c3878d042200d2098c15f285e04c2111c02300e2088a0dbc7970561051e05a802b009a051c05f833f00f22f6c04e8bcf0a6a098484b8dfd1c3d051e01581b7028d0afe4118bb9078a049a0a3c31d005601340a38dfd01e20ae415882b303e225d215bc22d00310ace173850f08ca425a158c119142a07c60e88590828f0f54c2a405587aa2f12015c02b00aa07c456c804d06562aaa02ac2f716e602d200ac2ef002a0f3c02a8824828b051c0a2416782ce1fba134c2950a16143c30384a7058d04f6134813d08d637f4a8942af8fe21bca153c65325320baa0a1c1430b6200fc09583cf06ba027477490d108f10a7eabc8c6a85330204285428390b2403c092425d8f4618c44bc41e1a9f61e94b5e41db8f4a4dfc08c405580aa076c05f87a50f320cb45f58079247209e20edc31d00aa442c05f832d00f1071612e8bb482af227c21d91b7084e209c7409404802b070c14181c502ae078400f807d0d2e00543dd81da851f14c4a2d8c3684d3189c46c408d811a018211bc8a10b5214c461b846b0b1907761568c71113e09a20abc1dd056e055c03e41f7800a08dc0fb420782fe1c3c450826b0e2612c4103428383ba0c94180426b854e09949d8426987a60d9a0eec1dd03c109764548bd107a60efc638851909ba46dca029333067908a63f8839683bb2ad409980a10f560772046c3370d3a0ab414284cf0e620232103c8a11bf61892101c1090591078e0928095168e2a6c5a0867703c61f444c68c0529b235420f1c095063a0d1453085351709036e7fc879d13e900c617e80db049e00c40f18fb125c630c20fec7c5282d078e06d879b049e4a4436d80e5812a5a2408840db81ca1a5c9488469119e2ddc3d18edd0a1e2f4cce040299ff20132001c4d700b6227401488270006335c491909707aa435c06d8441055e00d471982290f19036e3c984d700b60d24189831503c61e24719820301b5078e1a484d7040e07f40f180db8ac6188430d80db0ae1095e17485710c42451416b424787aa1f1c16e82470d0a497c2c881be848f34b43b6424380b6135c398878d0f0e097434282ae845358ac26184b8842f27d43cd88a909be1a3c123879104d616320f1c4d7098a1e1a0dbc7c7003105ae158861c82af0c8c03c401d803a000207dc0fd01f60d8200ec01d009904d605a93771d8202dc47586c10f3a0a44372809123b606548208018810f23ac3728ec105221e749bb86c1016e028405a80870123145c298847700f1021e2d4889d0a16070c04e8267212d007600e86d50a5a04440ab8087053e227476085a9016e137c3cd879d0f3e30dc312850b026a11940a882150b1a0a3c0c0825704ba02440ce87910f1a197400c416585ce0bac0dc80c082870bfc026401d803a000209fc62b1bc904f6313867f1ced04ae31389cb013a107479d823f05b60ce43c981b30c92023a086c09503c6043200ec01d00ca04a60268111812a0062086cfc117c219e40864085857e0212086c1bb09c100b601689770dd9040e148812681ff35c400c40d38cf20062049c79d0f3611ac51c8f24810b0acc0204047a6de5f0c0a1401d8c6a040c00e40438522208440f82b317a100a63cf881e803b18d40438047010a055c44f86d50162010c00c8093104e37f4155857b184e1fdc372829101861e4c3cf879b0d821b8c37080bb0f7201f4a7d800b063a0d1c05083f7003a0fdc38d8029122232b2049c635079e070a023c63502ae021402180870daa011c06980190d8202d437283eb05220ad441283a3052a043431a80bb01fe049c04982c501ee044463540938982178c36080b50dca0fac08686350176056c0ae8c6b137222fc049809d0385024e1d180b500f2024c673807d063a00ac16c813e824f0b1cb1982c882433ef46f896cf058903fe36080b505220ad441283a3052a0434287850b01fe0a4415a8295059203dc0db86e507d620c4088c9b11236049a07fc2911f7a129c841933d058a5e44799812b1bad034e14882b5104a0e8c14a892326c2034c03c804d0a6a314a069c0b501a60f8c0a582c1056a0a5414880192b6a18bc08883ed05460b12069c07d01760a0c3604047821a02c402186e30dc202ec10b812101a61b042e280b507e620d44d88935008e152a07cc2c1078a3282023c6c10b8a0fcc41a89b1126a160c33588ed0b06011c07f855281a7048400c863502ae085c37280bb00861b042e2810d016a02c404386e30dc21b5c36a80d3025205ac07c83f50d8a24ec05d86c1099a4f2207cc0b5017605ac36085c5021a20d44d889b7126a25842fc829b01761b042e280f90a9904a636a80d30b8a02d41ca870307ea20d44db89610fb9034e3fb85c5016a15ec2c1882512460e541d18703027a0fd40b291dd106a034c49941218176010c36085c501621b8c37086d7024204a42a9810d126a447a094c6c10e46)) (q (ReplayFast.packedGroup 6 0x2ec0b6882500d21b5437f809f05d60b9c0cf834921ca06f405f81c124be06fc14b82731df61b9409a9381217e24b2061c01100521fcc72980b30de220940f2860f003101ae3f9882500d23edc04f81a08053004405a80290af616a415a8dfd01760f545e7807902da06f40638da0805301ac00e8011016a030c0448029212e0f541eb8049009a14b423282150a220a5416f80df036e1b0405f81c106060a02024d097078a369c385846b0092230428740298052032a069c1ab2d1d032e9d086c10606007405880cb00ca4e8436083030162022406780bf331a33ec4bf83e312de5fb451740cf85720d2491340299b4e00a2061c06b19ae02b41ea875d009902b666b879d113a02dc45b808b8e1201fe383875e80d70044035809d01a62f3a035c0bb003a02c405a800300f205b40358089019e0e8c1e286e501861b040de80c7017203640328169021a02fc0e0855b0116051c497892900fe068c83280fd015a0522086c003016a02ec03c806b019e0f1406186c100220adc02640cf809a01ac04480bb016a01e40b6801d01620044001810d01721fc406c882500ca06f406381170dca05a408e80bf0382156c0a08083028e01fc9c0892d125e23940d180cf015a419203fc3e900fe419404581a3125d051e2fd898316f905062ad829703821fc4412816d05720bbc17682eb0e26067c92f849f08ca143c09a9381125a24bc47e81a3039a30a209ac7c507c6468442b871b326201fc50e411d802201ac02682b70219045e1398a1f0826392c13e8956821b007405880b50d8202cc18188230fee032e2a886e481871b941d180890606339c4948c050b8e3392035c079017602d4001942f0d8201ac1d183c50dca02461f598c319cd01ae026808700ca50bc3608753017602d403c816d0162004415c809118e21c1c08e809f05d60b9c1a480bf24fe06f4063806b0dca1fdc8ea88d50efa030a035d055136a26dc0d18961094201aa061c0eb26de042416982cb098d0246a1786c10ea602ec05a807902da000c49188250dca0a4406183eb018e31ac4db89b902d2258445f84a10bf6339c1268432810f1c04049879b28b9006e7db81a0802302d4001801100ca006c72987f3010e022406585a9110e1b040a5810d1e3e02443d28295017e070474f8297136626e44b488bf085a0e8c412891524ed043600d8e530196221c0a586c10b52028405a8079009a14b412480f907aa0f5c10a8295218a346207cc6f500d2027c078c2eb01db0b9c0d580c08197021c00d8e53002202d400180b3019603b40f286f501df2e7c00c40ed813a03b4069c0d3212d03b641480bb01121fcc35680650142209436a804d0dea03c493b80bf0382067c14b863712d6259c48188bf12fe4c6c67c8e1103921c92065c0870036394c05980b90176022405080b500f2032c2bd814081cf164c17540cb810e006c72980b3014202d406586e500f2031c0de98fa81970f1415d8923019601a437e8275030e027c060813b225206ac077408780361fcc72986f1010e03b46fe85b31036316400c862d0e4e468c12a86f501cd021ea1786c1003636a405d80a1016a47ec03c401b8022021c36087f1285e006c2d493772742221c11a9097096a12c4062809d18490316874852d0099006e04386c1285e022400e80b10022019405080b5000602ec07c8dfd07aa0434062809d00aa02fc0e082970dea49dc0cf863712d6259c48188bf12fe07ec67c86b70035043607c857b0176021c360942f011202e405080b5028201e207cc0870d8250bc3f88011046a03e404e804d0dea057c176804081f3004404386c10fe250bc11a80bb0172028405a8079037a031c7dd894931f623a4372804d0cae0f1415d808305da0b9c1758041018206ac2328c4e810f02c40088065014202d41f8808734320222048ca151e3d021e00880a1016a03e447582f319ae1b943ce809124f631c404340f9814202d405d80f90af6115c15a40f98176028405a91fb00f203e43ce97c9009903e605a80a1017647ec03c937d01f21c243bc88190ece013437a97c90c8649dc3d087970316199400c40f9816a028405d91fb00f203b604e979101a7057c02640119a26036436080d30fe6409c37b823f00220f140ca81eb049103666898da70fe21dcc11f86db02f6027c6189791104a11ac46040d38162034c0448da7014202d41f89191137222fc0148829016a000c05d817b01661b9445b83a3212e339c20e807881a70284380813501261e6c646801901a604ac086927d0182204406c40938e02344c6d39791047e1b6c412803d007e0b8c7924071904600ae63880b280070c74015814701da149c15c8003012616c40db80f9008a045c01e8189059a13cc03841178572384c9db8aef0d16140a038c52703da4d1c1a18ae2808b06dc2d88023010204e4124804508d607440d581f1042608643c987c700e21e0c9c940f985660a62076c0930b62000c01e802b05720c745ed809d01f22f3c0dc81b70356143c253975f0b0e408c076820104760c443c987c52bd6435c08b85e3058d06e604985b1013a057c0a3841d15b20d043d58a7c82bf119442d4003828e00ac00184871e3e1eac3a08ae08007051c2938003037208441a196c08007024c01e803f063a00ac0a38527036e0854011815f00060ae44e181d50e1607ac94741d58046) (q (ReplayFast.packedGroup 6 0xb9c1a4923924be064449c94e2815b029c37a82eb05ce03040d581ff0cce01d469240a78f4a04640769366811f00fc03880b31046209c3ce879f1c0e143c175846513b1022e004801b007e01c40088291052a208c41280250a1e02cc3bc87670dea0bac04582c30316199ca71408b85923ef4162403f8b5214b404582490a1614443ce937308ca335c6974035806e1222016c7ab0a961714592402ba6761f443d581d6804b208c0158824803700240088003007e031c0128071005a15ec15a8dfd09fa14142809855004200d4043801b011e1f4433787ab002e123459294a515961324053408f931a301404986830911006e01f800900e2006c016408796622bb459e8a6b1512170c68a4035857200440018185038212243e88037131a1f1c5778c050f4e1fdc01a4071916e021c059402d813e00fc0388025018e00440018807011e1d4c638882505221eac00b810b14be2c9459a94a51596589c2e8809102da05a463583a71b4226c42bf896f06da00b43ec86ae81275adc74f969510dd023e059818510460a4401a89b3189a1f4433781c1019a00ca012c03f018e027c0088003004a1f44337808118623b7493e4025807e031c4c68997180a2e444b0808f0af60ad404989410aaa170c74f8024812700fc00d808f932e239c4c68b91180a027c041801100e225042aa808f18e2209414881cf1d3e29ac32b8abe811f0a7c0c240818f56042c4f58a5e80e31fdc0388922807f002400880030b5214b4124803f00aa022c2258081015a034c0e087d1131a301401a810a8117369c7fc4081801216a42968011007e0154031d4df0b961eac074405b8dea2bbc6be405585220a5409381210a0d00fe00485a90a5a092437a809f0fee248c4758093007e033c0108055040a1c4a02ac22f1992018c0759781022a134c0b5403f800600443fb85a91246024c22588eb001214b4124809f007e1c4c10a84b509620a5402a87d10cde120a02ac98d180a02d4085403f8dea00fc0d7822f1992018c72b811500b60a5424c9707058e00cc2e0844b29be1f44603916a805337f437f823112e90096ca985f6801300246898029285e009404e8dfd00aa017c5e785b10b5205c43f884fd056a15ec008800301c21f444c7893503f22bdc3e18beb01021e8c04740818fe21f0c5f5809d221611bc06b806b8b0e03dc642403d8dea00f2014c0091a2637f415a85a90af600440018025013a2f3c02a876f01c21f444c7898d126a30140358555005101ae3fb823923e203dc1f18e9f190a2cc2012c0090b52344c6fe802530aa0ad42bd8003019200443b787d1131e24d453b8af2807b0bac0d7803c804b002468985b108de009201ec2eb036a065a012c011001216a4689808109fa1434041801b0f5604ba00dc1ef12e90026004902700364e84035801b2742002481387f3104a1bc47298025027204642918a150316017c10d8af6804b002481387f31f6e209200dc009204e1fcc41286f100d2027c00d82b905d60b9c1a4805f247218c44858af68037002481387f3104a394c37880b301ba01a404f803d01f204649734009801203640d880108013006c14887f70f3a00945e78011000605bc07e80810a16027c0458c7116022f3c0b7808b0f3a0204285809f027204342358d9512ea0b4c337867900121f4411e898d180a5ada086c16f021a26cc62687d129c619bc066876e821b416c74f408b830a022cb5a803481fb00945e7816f00360a443fb8011000602b404580ef8fa2263460280351601022e3378171123e054a01ac10d01dd006e4128093104600945e7808b003600d4059408b81162c02077cae520122b9a045c025011600440018bcf02de209404980ad02e21f444c68c05019e03f402f894d01dd04362e58e9f20aa58848048ad081fb209404980ad1f6e143c4ba80c301df10e479a40c38f8e2faa045c01100062f3c0b78825012602b40b887d1131a301411a8823052a022c7db850f2836049c4ba82c509562dbc928408b852a209404980ad046a208c067805f1f6e143ca0d8975058e2efc5178e0307c65d2a012cb01004a030c3ce96bd02de0a443cf879b0022000c04588b702ca2274406809f24fa19bc077408b804a030c3ce96bd02de0a44008800301fa022c05b40fd82e203be3e8898d180a02d2061c0250022000c4128cd7012608d406e80c31601037604e85311c45030e0b8816f0fa2263460280b5052a27042e080b5058e0b148418bbf0956143c0618b6f2a65030e15d99d11cad02d62e589c081273bbc11f4025802200940d840299d3e537a012cda7116e009490680b3013a04ac0498f67057a1bd414880dd0b0e03dc58085cb206a4a2a012c0c90022000c0bd88b70aaa02cc04987010f361e7c1488165013e49f433786790fa22c044c68c05183a2c9a008c003016a00440148e5301860f1440c804d01de0a4c012801881df425c729881b01be01e423283c50dca20641eb83d507461fcc15c86c1012202ec6d4852d042a315412485110f420b7c01d8a1703be0dea06fc09d02bd030e01487f31ca6004405a804d018616a46d482930a5a2094034902701121b04124927b0daa1bf404f863117ce0a5429180bf038249fc140871b0032032e369935d05a1030e0088029057202d400180c301b2032c0f280ee819701943f982b90f8a50bc0448bcf00f2) (ReplayFast.packedGroup 6 0x31ca1790970b6201241d18011000605c43e88999117e00d43d5827e806b0d2402240298f8a1fc415c90970b620f5c44382af03ce12d425890e9223618842ec85db083209146a091a1017a58dc2874021802e008400490970b6201241e283a30022000c3d5810b14be2c940488aca8043006c15c8009212e16c41eb83d500421194296821518aa1d7401582490a221e8466b86fd05be00ec0ef819306f5008600d82b90012425c2d8804907aa0f141d18011000600846d4889d19ae0bcc38384dd04ce1e4c28b8035131a266460288bf0052324c6028b0107c63ae42e58f3501565adc38d93f11e225bda014c029213900d666b8793212e137438382f3113a0ae4a7187d1048e090c3b7834904ad00a6216842f051605843c8878d0c42131416b83db02ba056c68340218036002484b85b100920044001802100522b640b781710fa2263c49a8b0107e60fac09140298012425c1e28291052a00a44ba80c32d99008600490970b6201240b8801b093e0e8c008800302de1f444c68999180a22fc0108035007e42742168037085d00fe74f8a6a806f058c0b340359d3e2d52010d09705220a54014803512ea030c010401b8012425c2d88049078a004400d80b9006e00fc0fc40558f56029201fc7ab0b8603a201ec999117e10b403b842e806f006ca1780b90012425c2d88049093e0f5c1e283a30022000c44382af1ca612c40158db921d22aac0b885170fa2263c4c6891b172259bc1be837f30b2089c07d401b8012425c2d880490022020400d8009078a425c2d880490022018c01ac7f3212e16c41e282950542049c014401b8012425c2d880490022020400483c5212e16c402480110056006c03182f28057425c2d883d707aa1194296821509b20a54874881909720b3c26080590302082200dc009078a155484b85b100920044001801b02e205bc3e8898d180a0086ba58b008037002484b85b1009205c41e2855507460044001816f0fa226344cc8b91117e006c14882950052015415f819505b22bbc010860704960b144ba82f12a66071c02b807a80530a5414885b10a1e09a425a939280430a5414890970b620f140ca8055057e181c16289752a66016c02b938c803705bc0b880ee80130044001801b0fe6008404e86f5047e0bac2fe8009285e4e84014857b1bfa13f40d78b9f038202e411087d1131e263449a8c93164e4a04055806a8053006c3f98021013a08fc37a85fd001250bc0e093a110520bac0cf8bcf0d5a0044001882504421b543e887ab132a26345708b2515662cdc53e90f51b5e22f46498b711aaa07d413887248013008400486f50bfa006c3f9809d047e0bac93f8bcf1ca60044001808b005216a415a8817016600ac99d82210fa226346028e9f168d00ae34183788053002401086f5013a0bac2fe801b0fe608fc29a80112f9220941aa82490f2e0a5436a86f1031607043d58ae1167a2cdc53e828123262cca010c01b0fe6394c00480350b5237f42d884fd1a26205c01482b930aa01bc010802b285e1f1401b80e704aa00f40ac84ff091500f62728f150e7e1b32015c003002200d42d48d1300361fcc01482b909fa01bc6fe98550056263c49a82b50af634d40434029806a344c6fe803d003600a401ac01b0fe60044001882500d2409c37e86f1013e00d49d0803f05720bac1738349038249fc91c80c70fa2287c4ca8997133236bc4b088bf00e22b8c5a08b27159a29fc2958a6080e318c405c8739019500fe01a801b00d2027c8138011007e1bd45cf94e2806b006c034809f0fe6209437886fd204e394c0048011016614b48ed8249052a148c053818d29c6009416881f702e604ec2ff815513e500969ae85f2803700240088003003602e43f8942f01b24e840128179006a15ec0fc81c104421f444f6898e806b1bd404e80df104a0bb4389402580364e8406c942f01720044012803505720b9c1a481c100e215ec3d58a5f15c24b74592407180360364a178035004a0ae4173834905d64e843f880110006208c41282ed2472031c92f819129c607043e8898d19261f1405c866d108627cc055928103f100d6012801b01b250bc3f88009006a00f46fe4035807e209401a850e807f1e940788118806b119401e8712804b006c06c8009007e37f427e85050a020094a1782b930aa07f40108aef006900fe00d87f1104a4e8406c8011004a045ca7187c505722bbcab3811903be00ec170819d04b2090415187452c09009600d93a1018e020c06c942f0022000c01281c12e35009600d93a10012004406c942f000600fc37a8024807f020c06380332e3500963e18aef0d16046cb1a401b8012004400d809d179e1bd401f85fd24ee01c493f80250af60ad404594df005a3a7a045c3e3145e1552016c9b1126a00b2012c01b00121bd493b809d007e01c42fe927f0a6a2f3c0088003011e5f241aa824904421e5c3ce82950316537c7f088d52f8e3a7c33289b32676370200dc0251bfa0ad42bd8009003600fc03880110116615404380c70f562c94a5280a51b41022e0408010804b002400d808f007e01c40088003011600943cd879d0f261fdc868850b0a1e11ec040953f29be02b40498c07005502b67018f170cd21c6c21580f71e6a26c449a87ab294a154a012c009003600fc04780710022209401288d52f8e1c2405682b905d6)))) (q (q (ReplayFast.packedGroup 6 0x49bc6fe826304be13f41e788890fe2470c14687c317d63f2493387a315de0baa002c003000e00441078bdd24de222405c835b008e001416a804104d60942002c003000e0044937888917ba0d6c017840b081a001420183cf0fe25d6c0ba81370f4642acc188e07148e1b746d8404780062f74937820d04ed00fe001912b11121fc420487c50352213cc268ed105f201ca008c0070512000a006c00319721fc43e288890812213c0068e3f000622241a7840919721fc43e2884f098a36ac36e8f5109b605440178315244a117450786d109522f42006c003069e32e40ec811280131f0c001828d238608a444487f10e72003431681f304161a2c0028011148d001e0008053000600fc1e780070012344c0cd90270f3e2d3c0238a8901c60b340f18b00804b0d1c15c802500b100c613c94fb031e48e2016c02d0061016e001803700ba101c604883c80a70024a6f403fa1620026004803f00a60004001835d079e0274868819a80af1fcc2ac405380a6000201fc001007e002400180532a36360c0d2403f800200fc7968009000e04940018053079e004c68980c7204e066c3cd87f70522203402b89b3189a1f443378c7702a5015e092805680a700240729686807f002401f86f5008d00fe000803f001200c4b43403f80120004016c6290dee1fcc0018fb1027a2bda004c1a70012000c0e183cf005a2f3c5ae402d80a6001c092803f03821eac0eb8a5f166a29f41a2802c80a7002400181c3034a0f3c00387f300a61eac01f8059166500fe0e187ab0012000c0d2951b035600fc59940538fe6002400181a52a360ae41e7855f171e01a4029927f161a06bc32d84a92899009601284051acd014e0018009034a014ca8d4059868e0ae40128405029a5b8c9eb40258c5a49fc9a48025247100feb1b93f0806f19c4001401b80060f3c19d4009800600243d581c3066a2bd2004c01b00123cb40e08007024a1eac55981d715961f444c68c05294a3c0200dc1a70036002479681c1000e04943d58b3503ae00b63e8898d180a52946a8401b80360002007c2b5001d006e0018039038500260048000801f000c1df800f00d2006c14e400f80060efc3f9882500d2080c15286bf1956035467e4009800600fc0048291056a00b400789b112de070c1e78479104a10e436a87ab0d5e2cd2007c007024a3c1c007896d006e5a4a016c009056a016c0e14009807e001c0e1802d034e00243d589b3294a2acc52f8c951d6900b6003805900b615ec016405b80060f3c1ad825d0fe6076c23c80751c19016600187f3000e049479a8e9f10563c3423c85b11a19015e78385c5001d00fe00181c306b6066415d80968077000c1df8f1d0ce601a43fb8cab12e100de1fb829e801f09bc5644007800e145c007803b006e551201dc00f000e5514007803f0006228459e805702fe00eca644057801e10fc003403f8006003c7ca80070a2e017c21f400f800e145c0078037000100ee02c8002806f000c4fa879d114216a406d850704b611ac01d400f8006426c000805b000e145c00188a10b5200dc01f844b02fe0d4485a8625097a101416b8057001d00fe003805b0a2e017c08785a90a2e000c01f816e80bf16a400188a102fe081c147858c80b7001c00188a100021eac0e187cd213616a49608b351566019c2e78acb0daa047a02cc35d0665015600188a101ea01261ae817f0665011600189f50f3e0114023c003079e4a4a022c00311420f3c0d283470376041c0be83768013218c004403d80060a441548a30806735448c885c107c60b1cba49520800f001c00040098b963c1a003c003007a036c019800724762bda003c003007a0024450801301b600dc7ca815315f62c0443187af14da001cba896b4807b00f40e1403f82020874a078d9906a900f601980030b5228c42e781a504c61d740d8403b98621632019c003114200fc0e180031f2a00f401988a10b52019c51883cf0f3e53ec01d831d244e3cb201ec003114200f401fc0db00265a1a004c00313ea1e7411b8531001215b2009c013000500f60e180031f2a22842d4806714620f3c508879f29f60704796803b834e026401d87d129be1eac4c6871d2cc900ee43194de806f000c45085a900ce3e541488295008627d480782652a422f44081921a80574df41e282bb005631c4187812d008d00d606885af259d00ae3fb83c5104100a617281b51bf50086316821c8037042495440038006000200bc7b900c90046036873903a6017c33140098c8a026a003caa5153a402454f40038012000c08880068007002400181c300060254b444009809a000cb4340078386000e0048003026216a442c8e53000e060c3f893a12f42037c0154007800604c429685a910b2001c66b84df0f3a34c2004c011000604c42d488591ca6005c3f8942f00120abcbd082f50962031456c887d034d005e0f480028023000c09885a910b2012445b400981ba0aba001c009212e16c4008800301be01240d84003802e0044004801b004200a484b85b1009207e402a80030022002484b85b10092008405c942f003600a401a803b018e1f4401b81f9132e266445f8961131a324c24f83a3086a09b40a285c3088a17ec17d829a807707041168032806f004400483a3212e16c40248021285e006c01481a7093e000c01e81f8806b002400d80210052) (q (ReplayFast.packedGroup 5 0xaac92f401780060f3c44f94fb1e5e284a00ac00b0006070c00a8001044a006200ac00b0386000c006c89f0e021ebc000888d0f363c6c548400b800a02ec00680090d8200540588089003a049400585c51aa20c0cbb4400b800a00340058003034a06cc148829d01fd0056006805700150036005800d0006194400281ad17a212cc65c87f10f8a2224204884f098a001c01f84db0c4e27cc025400d800a1b0400680b1003a0c0c05d80892ed21d22006c0050016014400c400b801600240e1400b800a019405d80890d820054002800b000e000c0d283cf0fe6009400c400b800a005c03e40078006001c006800b22560102005c01f0006001c00687010d2246f409f889f1da20ab47e2804300a6002c63a802317a233ac4108827008e1e743cf824f05aa66548ee812d1976161a00fc003000e00343808691237a227c1568e93069e1014014845b0f3633745e8400d800e000c00f80a9001a2c041148af6803f001c00f81c30017000c29d800a8047000c44f81dd0119007e006800700060ab41a7801f005a2d1a00fc003113e1fc40e584091c6206a2006c00d000e00bc00180a91052007c01181c30006227c1e78cd7182e1004224804f02ee31c4a029186803f000c44f801e805f003441480070386002e00182ad113e0f3c1ad8c17080211244fb814f18e2055c00182ad113e1a7463a808d17a2002a016c003069e0ab43428d2d0053000c44f802917a21c1cc51881e8053000c44f848080430a44001889f005d00360008003000e309c3cd940b001a02a457b400d8006001c1a7800d0385007e0bf81c50ab900360018c270f3e0ab444f83cf29f63f3c383800a800f00040038005005a0132003c005000e0062004c00500060f3c0d64007800a019404480070176002400686c1003e005600a80b0803f001c004800d024a0014360800300420384000805b006e1e9414a83e3281e02ac8704009800a000c00486c104a6070a004c00500ca001c00480b10176022400ac749001f26c44b78d76801300a434580050142001c00187f30c5a002436081250002003c00f81430a6a08cc5c797f10915003e3f980bb0006031c03c80af00760ad400780150c8e1b9201dced321c21c6c1f183f700761b92003c0070385014e001889f0e023a4cc238fab095e1e6c45640418006227c3488ed10e023f1413d8040808f000c156869d113e31d45e880610f12209c1ed82870bc9010600182ad113e113c3c491bd050e13745e886130b1900be021870918e202146604029800a0132003c00311420d6c1e780a318c6173c3cf8028800b00040028003000e0044444801329c6000c023834717ba) (ReplayFast.packedGroup 4 0x2c0e1803d0006006c00380bf002208ac08280150dca1b0403c800f014203d4399401b8016070c01e8003000e0014008822b020a00543d58b07167a2b2c52f801d1566003e007801a803b14a43998a7c8037000c2e7969d19ae1e4c0828007034a0d1c00bd23924be164200accd70f3a000c1e785a9016e5a7403f400f8b5e335c3c9879f00060414003801f2a360d1c2cb84052f6e33fc2c5873123fd002e001800d0002003c6c58005003601e40de800d00020054001800f1b160014360812500721b9400580a11e0226cc489800707ee02fc1968ba6801f00340008003001e004c44f80050251003e0068001002a000c1e7800b000e003c1488021056a0a54141800501122094050801d01621b0438e803100f2005c15d97690065005e0588007017e24843724015800603cc004400f802a02c403280bb0d82171400b8089024a003c6a840178002000c00683cf184e1e7ca7d80c7000600341e7800100160284613879f00221b94a7d8017063a01e41fb80bb0b8a448a00ac001000600341e7800b000e001461380f300221e7ca7d94df03f217142ea87ab14fa2b2c0eb86408023000c22f889f0fee00aa006c1c3001a04a4000400d8006004400681c28017002c001801505720d1c00b8000803f000c1a381a5079e227c003845508b6))) (q (ReplayFast.packedGroup 2 0xa4405080550dca44ac360873300f1003e001800d079e002c00489f50f3e1e6c38082170b9e37ec0dd82a68013000c00588a1000e070c1e78035007a006c05f800f00121b0418180010b52078403380790dca0044050832d0b9617c2008c003079e228480787930b52173c0f08007034a0d1c1318016801f) (q (ReplayFast.packedGroup 1 0x4cc3d480068007000c013400780062d12002caff0007001c001800b1142003400780490012000c00588a1001a004c003800f000a02fc4fa8eaf008a) (ReplayFast.packedGroup 0 0x50002001c04a8002800b00140264007803200163d480050006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479013 : (runProg 6 (evenMask 217) (s2479013,get4 s2479013 0) p2479013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479013 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3149 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z3972,Z980,Z980⟩,Z1563,Z2464⟩,⟨⟨Z417,Z3284,Z417,Z417⟩,⟨(R u71 Z1152 71),Z4043,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1842,Z2678⟩,⟨⟨Z607,Z3514,Z607,Z607⟩,⟨Z1354,(R Z4112 u36 36),Z1354,Z1354⟩,Z2156,Z2790⟩,⟨⟨Z786,Z3828,Z786,Z786⟩,(R (R Z1454 u25 25) u61 61),Z2332,Z2902⟩⟩,⟨⟨⟨Z188,(R Z3206 u122 122),Z188,Z188⟩,⟨Z1002,(R Z3991 u36 36),Z1002,Z1002⟩,Z1583,Z2485⟩,⟨⟨Z468,Z3306,Z468,Z468⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,(R u6 Z1920 6),Z2694⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1377,Z4138,Z1377,Z1377⟩,(R u43 Z2230 43),Z2815⟩,⟨⟨Z856,Z3874,Z856,Z856⟩,Z1480,Z2362,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3245,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z4009,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1619,Z2574⟩,⟨⟨(R Z525 u107 107),Z3341,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u121 Z1255 121),Z4077,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1999 71),Z2738⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1393,(R Z4154 u51 51),Z1393,Z1393⟩,(R Z2270 u107 107),Z2847⟩,⟨⟨Z895,Z3904,Z895,Z895⟩,Z1512,Z2382,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3268,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4026 u51 51),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1638,Z2633⟩,⟨⟨Z565,Z3424,Z565,Z565⟩,⟨Z1309,Z4095,Z1309,Z1309⟩,Z2059,Z2759⟩,⟨⟨Z739,Z3762,Z739,Z739⟩,Z1415,Z2311,Z2884⟩,⟨⟨Z942,Z3938,Z942,Z942⟩,Z1533,(R Z2429 u107 107),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u58 Z3176 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z3979,Z985,Z985⟩,Z1567,Z2468⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3294,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,⟨Z1158,Z4047,Z1158,Z1158⟩,(R Z1849 u99 99),Z2682⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,⟨Z1358,(R Z4117 u51 51),Z1358,Z1358⟩,Z2165,Z2794⟩,⟨⟨Z791,Z3832,Z791,Z791⟩,Z1459,Z2340,Z2907⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3997,Z1019,Z1019⟩,Z1587,(R u121 Z2519 121)⟩,⟨⟨Z473,Z3310,Z473,Z473⟩,⟨Z1202,Z4064,Z1202,Z1202⟩,(R u70 Z1940 70),Z2698⟩,⟨⟨(R u70 Z664 70),Z3614,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1381,Z4142,Z1381,Z1381⟩,Z2239,Z2834⟩,⟨⟨Z872,Z3878,Z872,Z872⟩,Z1484,Z2367,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3256,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,⟨(R u6 Z1065 6),Z4013,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1623,Z2583⟩,⟨⟨Z545,Z3372,Z545,Z545⟩,⟨(R u121 Z1261 121),Z4082,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2011,Z2747⟩,⟨⟨Z709,Z3724,Z709,Z709⟩,⟨Z1403,Z4158,Z1403,Z1403⟩,Z2276,Z2854⟩,⟨⟨Z903,Z3912,Z903,Z903⟩,Z1517,(R u43 Z2389 43),(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3272,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,Z1733,(R Z2644 u99 99)⟩,⟨⟨Z569,Z3439,Z569,Z569⟩,⟨(R Z1319 u122 122),Z4099,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2063,Z2766⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,Z1419,Z2317,Z2888⟩,⟨⟨Z949,Z3946,Z949,Z949⟩,Z1537,(R Z2434 u107 107),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3188,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z3983,Z990,Z990⟩,Z1572,Z2475⟩,⟨⟨Z451,Z3298,Z451,Z451⟩,⟨Z1174,(R Z4051 u36 36),Z1174,Z1174⟩,Z1881,Z2686⟩,⟨⟨Z625,Z3574,Z625,Z625⟩,⟨Z1369,Z4121,Z1369,Z1369⟩,(R Z2169 u122 122),Z2801⟩,⟨⟨(R u65 Z828 65),Z3860,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,Z2345,Z2911⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3234 u59 59) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,Z1611,(R u121 Z2532 121)⟩,⟨⟨(R u43 Z493 43),Z3315,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨Z1212,Z4069,Z1212,Z1212⟩,(R u70 Z1947 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u70 Z673 70),Z3618,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1385,Z4146,Z1385,Z1385⟩,Z2262,Z2838⟩,⟨⟨Z878,Z3882,Z878,Z878⟩,Z1493,Z2372,(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3260,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1079,Z4017,Z1079,Z1079⟩,Z1628,(R Z2591 u122 122)⟩,⟨⟨Z552,Z3378,Z552,Z552⟩,⟨Z1296,Z4086,Z1296,Z1296⟩,Z2039,Z2751⟩,⟨⟨(R u71 Z721 71),Z3739,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1407,Z4162,Z1407,Z1407⟩,(R (R (R Z2301 u37 37) u41 41) u61 61),Z2858⟩,⟨⟨Z926,Z3922,Z926,Z926⟩,Z1522,(R u43 Z2401 43),(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3276,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4034,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1743 u97 97),Z2658⟩,⟨⟨Z577,Z3462,Z577,Z577⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4104 u36 36),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R (R Z2112 u97 97) u107 107),Z2781⟩,⟨⟨Z768,Z3805,Z768,Z768⟩,Z1423,Z2324,Z2892⟩,⟨⟨Z960,Z3954,Z960,Z960⟩,Z1541,Z2453,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z3987,Z998,Z998⟩,Z1578,Z2480⟩,⟨⟨Z459,Z3302,Z459,Z459⟩,⟨Z1186,Z4056,Z1186,Z1186⟩,(R (R Z1901 u69 69) u97 97),Z2690⟩,⟨⟨(R Z631 u69 69),Z3579,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1373,(R Z4134 u51 51),Z1373,Z1373⟩,(R u43 Z2224 43),Z2805⟩,⟨⟨(R u65 Z835 65),Z3864,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1476,Z2358,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3241,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4005,Z1045,Z1045⟩,Z1615,Z2568⟩,⟨⟨Z506,Z3331,Z506,Z506⟩,⟨(R u121 Z1246 121),Z4073,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1952,Z2730⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,Z4150,Z1389,Z1389⟩,Z2266,Z2843⟩,⟨⟨Z886,Z3886,Z886,Z886⟩,Z1508,Z2378,(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3264,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z4021,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1634,Z2624⟩,⟨⟨Z557,Z3385,Z557,Z557⟩,⟨Z1301,(R Z4090 u36 36),Z1301,Z1301⟩,Z2048,Z2755⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4166,Z1411,Z1411⟩,Z2305,Z2880⟩,⟨⟨Z933,Z3930,Z933,Z933⟩,Z1528,Z2416,Z3086⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3280,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z4039,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,Z2674⟩,⟨⟨Z584,Z3501,Z584,Z584⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4108 u36 36),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2147,Z2785⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,Z1428,Z2328,Z2896⟩,⟨⟨Z976,Z3964,Z976,Z976⟩,Z1549,Z2459,(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3150 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z3974,Z981,Z981⟩,Z1564,Z2465⟩,⟨⟨Z421,Z3291,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4044,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1846 u99 99),Z2679⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,⟨Z1355,Z4114,Z1355,Z1355⟩,Z2158,Z2791⟩,⟨⟨Z787,Z3829,Z787,Z787⟩,Z1455,Z2333,Z2903⟩⟩,⟨⟨⟨Z189,(R Z3207 u122 122),Z189,Z189⟩,⟨Z1003,(R Z3992 u36 36),Z1003,Z1003⟩,Z1584,Z2486⟩,⟨⟨Z469,Z3307,Z469,Z469⟩,⟨Z1196,Z4061,Z1196,Z1196⟩,(R u6 Z1921 6),Z2695⟩,⟨⟨(R u6 Z642 6),Z3602,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1378,Z4139,Z1378,Z1378⟩,(R u43 Z2233 43),Z2821⟩,⟨⟨Z858,Z3875,Z858,Z858⟩,Z1481,Z2363,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3246,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z4010,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1620,Z2577⟩,⟨⟨(R Z526 u107 107),Z3351,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u121 Z1257 121),(R Z4078 u36 36),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z2000 71),Z2739⟩,⟨⟨(R u7 Z700 7),Z3718,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1394,(R Z4155 u51 51),Z1394,Z1394⟩,(R Z2271 u107 107),Z2849⟩,⟨⟨Z896,Z3906,Z896,Z896⟩,Z1513,(R u43 Z2383 43),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3269,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1639,(R Z2641 u99 99)⟩,⟨⟨Z566,Z3432,Z566,Z566⟩,⟨Z1312,(R Z4096 u51 51),Z1312,Z1312⟩,Z2060,Z2760⟩,⟨⟨Z745,Z3763,Z745,Z745⟩,Z1416,Z2312,Z2885⟩,⟨⟨Z945,Z3941,Z945,Z945⟩,Z1534,(R Z2430 u107 107),Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z3182 u61 61),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z986,Z3980,Z986,Z986⟩,Z1569,Z2470⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3295,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,⟨Z1163,Z4048,Z1163,Z1163⟩,(R Z1850 u99 99),Z2683⟩,⟨⟨Z618,Z3564,Z618,Z618⟩,⟨Z1359,Z4118,Z1359,Z1359⟩,(R Z2166 u122 122),Z2796⟩,⟨⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,Z2341,Z2908⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1608,(R u121 Z2523 121)⟩,⟨⟨Z474,Z3311,Z474,Z474⟩,⟨Z1204,(R Z4065 u36 36),Z1204,Z1204⟩,(R u70 Z1941 70),Z2699⟩,⟨⟨(R u70 Z667 70),Z3615,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1382,Z4143,Z1382,Z1382⟩,Z2242,Z2835⟩,⟨⟨Z873,Z3879,Z873,Z873⟩,Z1485,Z2368,(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3257,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4014,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1624,Z2586⟩,⟨⟨Z548,Z3373,Z548,Z548⟩,⟨Z1263,Z4083,Z1263,Z1263⟩,Z2025,Z2748⟩,⟨⟨(R u71 Z714 71),Z3733,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4159,Z1404,Z1404⟩,(R (R (R Z2297 u37 37) u41 41) u61 61),Z2855⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z3914,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,Z1518,(R u43 Z2394 43),Z3052⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3273,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,(R Z2645 u99 99)⟩,⟨⟨Z570,Z3443,Z570,Z570⟩,⟨(R Z1320 u122 122),Z4100,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u121 Z2096 121),Z2778⟩,⟨⟨Z755,Z3783,Z755,Z755⟩,Z1420,Z2318,Z2889⟩,⟨⟨Z950,Z3948,Z950,Z950⟩,Z1538,Z2435,(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3192,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z993,Z3984,Z993,Z993⟩,Z1573,Z2476⟩,⟨⟨Z453,Z3299,Z453,Z453⟩,⟨Z1176,Z4052,Z1176,Z1176⟩,Z1886,Z2687⟩,⟨⟨(R Z627 u69 69),Z3575,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1370,Z4122,Z1370,Z1370⟩,(R u43 Z2177 43),Z2802⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,Z2354,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3235 u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,Z1612,(R Z2537 u97 97)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3316,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,⟨Z1213,Z4070,Z1213,Z1213⟩,(R u70 Z1949 70),(R (R (R Z2726 u37 37) u49 49) u61 61)⟩,⟨⟨(R u70 Z674 70),Z3619,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1386,(R Z4147 u51 51),Z1386,Z1386⟩,Z2263,Z2839⟩,⟨⟨Z880,Z3883,Z880,Z880⟩,Z1494,Z2374,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3261,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4018,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1629,(R Z2592 u122 122)⟩,⟨⟨Z553,Z3380,Z553,Z553⟩,⟨Z1297,Z4087,Z1297,Z1297⟩,Z2042,Z2752⟩,⟨⟨(R u71 Z723 71),Z3741,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,Z4163,Z1408,Z1408⟩,(R (R (R Z2302 u37 37) u41 41) u61 61),Z2859⟩,⟨⟨Z928,Z3924,Z928,Z928⟩,Z1523,Z2410,Z3083⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3277,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),Z4035,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1744 u97 97),Z2660⟩,⟨⟨Z578,Z3469,Z578,Z578⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4105 u36 36),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2117,Z2782⟩,⟨⟨Z769,Z3806,Z769,Z769⟩,Z1425,Z2325,Z2893⟩,⟨⟨Z972,(R Z3956 u36 36),Z972,Z972⟩,Z1543,Z2456,(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3200,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z999,Z3988,Z999,Z999⟩,Z1579,Z2482⟩,⟨⟨Z460,Z3303,Z460,Z460⟩,⟨Z1190,(R Z4057 u51 51),Z1190,Z1190⟩,(R (R Z1903 u69 69) u97 97),Z2691⟩,⟨⟨(R Z632 u69 69),Z3591,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1374,Z4135,Z1374,Z1374⟩,(R u43 Z2226 43),Z2806⟩,⟨⟨(R u65 Z837 65),Z3866,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1477,Z2359,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3242,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4006,Z1048,Z1048⟩,Z1616,Z2570⟩,⟨⟨Z512,Z3333,Z512,Z512⟩,⟨(R u121 Z1249 121),Z4074,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1988 71),Z2732⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,⟨Z1390,Z4151,Z1390,Z1390⟩,Z2267,Z2844⟩,⟨⟨Z889,Z3898,Z889,Z889⟩,Z1509,Z2379,(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3265,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4023,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1635,Z2625⟩,⟨⟨Z560,Z3390,Z560,Z560⟩,⟨Z1303,Z4091,Z1303,Z1303⟩,Z2049,Z2756⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,Z4167,Z1412,Z1412⟩,Z2306,Z2881⟩,⟨⟨Z935,Z3932,Z935,Z935⟩,Z1529,Z2418,Z3087⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3281,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1146 71),Z4040,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2675⟩,⟨⟨Z590,Z3508,Z590,Z590⟩,⟨Z1349,(R Z4109 u36 36),Z1349,Z1349⟩,Z2148,Z2786⟩,⟨⟨Z778,Z3825,Z778,Z778⟩,Z1431,Z2329,Z2898⟩,⟨⟨Z977,Z3966,Z977,Z977⟩,Z1550,Z2460,(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3155,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z3976,Z982,Z982⟩,Z1565,Z2466⟩,⟨⟨Z433,Z3292,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4045,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1847 u99 99),Z2680⟩,⟨⟨Z612,Z3528,Z612,Z612⟩,⟨Z1356,Z4115,Z1356,Z1356⟩,Z2161,Z2792⟩,⟨⟨Z789,Z3830,Z789,Z789⟩,Z1456,Z2335,Z2904⟩⟩,⟨⟨⟨Z190,(R Z3209 u122 122),Z190,Z190⟩,⟨Z1004,Z3993,Z1004,Z1004⟩,Z1585,Z2487⟩,⟨⟨Z471,Z3308,Z471,Z471⟩,⟨Z1198,Z4062,Z1198,Z1198⟩,(R u70 Z1935 70),Z2696⟩,⟨⟨(R u6 Z647 6),Z3603,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1379,Z4140,Z1379,Z1379⟩,Z2235,(R (R Z2832 u39 39) u51 51)⟩,⟨⟨Z860,Z3876,Z860,Z860⟩,Z1482,Z2365,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3247,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z4011,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1621,Z2579⟩,⟨⟨Z527,Z3352,Z527,Z527⟩,⟨(R u121 Z1258 121),Z4079,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z2004 71),Z2742⟩,⟨⟨(R u7 Z703 7),Z3719,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,(R Z4156 u51 51),Z1395,Z1395⟩,(R Z2272 u107 107),Z2850⟩,⟨⟨Z897,Z3908,Z897,Z897⟩,Z1514,Z2385,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3270,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1730,Z2642⟩,⟨⟨Z567,Z3434,Z567,Z567⟩,⟨(R Z1317 u122 122),Z4097,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2061,Z2764⟩,⟨⟨Z749,Z3764,Z749,Z749⟩,Z1417,Z2313,Z2886⟩,⟨⟨Z947,Z3942,Z947,Z947⟩,Z1535,(R Z2431 u107 107),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3186,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,Z3981,Z988,Z988⟩,Z1570,Z2471⟩,⟨⟨Z448,Z3296,Z448,Z448⟩,⟨Z1168,Z4049,Z1168,Z1168⟩,Z1851,Z2684⟩,⟨⟨Z619,Z3566,Z619,Z619⟩,⟨Z1365,Z4119,Z1365,Z1365⟩,(R Z2167 u122 122),Z2797⟩,⟨⟨(R u65 Z824 65),Z3858,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,Z2342,Z2909⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R (R Z3232 u59 59) u61 61),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z1034,Z3999,Z1034,Z1034⟩,Z1609,(R u121 Z2525 121)⟩,⟨⟨(R u43 Z481 43),Z3312,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1207,Z4066,Z1207,Z1207⟩,(R u70 Z1944 70),Z2700⟩,⟨⟨(R u70 Z668 70),Z3616,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1383,Z4144,Z1383,Z1383⟩,Z2260,Z2836⟩,⟨⟨Z875,Z3880,Z875,Z875⟩,Z1488,Z2369,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3258,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1625,(R Z2588 u122 122)⟩,⟨⟨Z549,Z3375,Z549,Z549⟩,⟨Z1269,(R Z4084 u51 51),Z1269,Z1269⟩,(R (R Z2034 u36 36) u39 39),Z2749⟩,⟨⟨(R u71 Z717 71),Z3735,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1405,Z4160,Z1405,Z1405⟩,(R (R Z2299 u41 41) u61 61),Z2856⟩,⟨⟨(R (R (R Z924 u3 3) u17 17) u51 51),(R Z3916 u36 36),(R (R (R Z924 u3 3) u17 17) u51 51),(R (R (R Z924 u3 3) u17 17) u51 51)⟩,Z1519,(R u43 Z2395 43),(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3274,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1741 u97 97),(R Z2646 u99 99)⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨(R Z1321 u122 122),Z4101,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u121 Z2100 121),Z2779⟩,⟨⟨Z758,Z3801,Z758,Z758⟩,Z1421,Z2320,Z2890⟩,⟨⟨Z951,Z3950,Z951,Z951⟩,Z1539,Z2439,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3193,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z994,Z3985,Z994,Z994⟩,Z1575,Z2478⟩,⟨⟨Z454,Z3300,Z454,Z454⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,Z1892,Z2688⟩,⟨⟨(R Z628 u69 69),Z3577,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1371,Z4132,Z1371,Z1371⟩,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z2803⟩,⟨⟨(R u65 Z832 65),Z3862,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,Z2356,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3236 u59 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,(R Z4003 u51 51),Z1041,Z1041⟩,Z1613,Z2541⟩,⟨⟨Z501,Z3320,Z501,Z501⟩,⟨Z1214,(R Z4071 u51 51),Z1214,Z1214⟩,(R u70 Z1950 70),Z2728⟩,⟨⟨(R u70 Z676 70),Z3620,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1387,Z4148,Z1387,Z1387⟩,Z2264,Z2840⟩,⟨⟨Z882,Z3884,Z882,Z882⟩,Z1506,Z2376,(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3262,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4019,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1630,(R Z2593 u122 122)⟩,⟨⟨Z554,Z3382,Z554,Z554⟩,⟨Z1298,Z4088,Z1298,Z1298⟩,Z2043,Z2753⟩,⟨⟨(R u71 Z726 71),Z3742,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4164,Z1409,Z1409⟩,Z2303,Z2865⟩,⟨⟨Z929,Z3926,Z929,Z929⟩,Z1525,Z2411,Z3084⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3278,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),(R Z4036 u36 36),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1745,Z2662⟩,⟨⟨Z579,Z3470,Z579,Z579⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4106 u36 36),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R (R Z2139 u34 34) u41 41),Z2783⟩,⟨⟨Z771,Z3816,Z771,Z771⟩,Z1426,Z2326,Z2894⟩,⟨⟨Z973,Z3958,Z973,Z973⟩,Z1544,Z2457,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3204,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1000,Z3989,Z1000,Z1000⟩,Z1581,Z2483⟩,⟨⟨Z463,Z3304,Z463,Z463⟩,⟨Z1191,Z4058,Z1191,Z1191⟩,(R (R Z1904 u69 69) u97 97),Z2692⟩,⟨⟨Z633,Z3593,Z633,Z633⟩,⟨Z1375,Z4136,Z1375,Z1375⟩,(R u43 Z2227 43),Z2808⟩,⟨⟨Z840,Z3868,Z840,Z840⟩,Z1478,Z2360,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3243,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4007,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,Z2571⟩,⟨⟨(R Z522 u107 107),Z3335,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 Z1251 121),Z4075,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1993 71),Z2733⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨Z1391,Z4152,Z1391,Z1391⟩,Z2268,Z2845⟩,⟨⟨Z892,Z3901,Z892,Z892⟩,Z1510,Z2380,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3266,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4024,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1636,Z2627⟩,⟨⟨Z563,Z3413,Z563,Z563⟩,⟨Z1306,Z4093,Z1306,Z1306⟩,Z2051,Z2757⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,Z2307,Z2882⟩,⟨⟨Z937,Z3934,Z937,Z937⟩,Z1530,Z2422,Z3088⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3282,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),Z4041,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1840,Z2676⟩,⟨⟨Z596,Z3510,Z596,Z596⟩,⟨Z1350,(R Z4110 u36 36),Z1350,Z1350⟩,Z2150,Z2787⟩,⟨⟨Z781,Z3826,Z781,Z781⟩,(R (R Z1450 u25 25) u61 61),Z2330,Z2899⟩,⟨⟨Z978,(R Z3968 u51 51),Z978,Z978⟩,Z1561,Z2461,(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z3978,Z984,Z984⟩,Z1566,Z2467⟩,⟨⟨Z437,Z3293,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4046,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1848 u99 99),Z2681⟩,⟨⟨Z613,Z3531,Z613,Z613⟩,⟨Z1357,Z4116,Z1357,Z1357⟩,(R Z2164 u122 122),Z2793⟩,⟨⟨Z790,Z3831,Z790,Z790⟩,Z1457,Z2336,Z2906⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3210 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3994,Z1013,Z1013⟩,Z1586,(R u121 Z2516 121)⟩,⟨⟨Z472,Z3309,Z472,Z472⟩,⟨Z1200,Z4063,Z1200,Z1200⟩,(R u70 Z1938 70),Z2697⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1380,(R Z4141 u51 51),Z1380,Z1380⟩,Z2236,Z2833⟩,⟨⟨(R (R Z870 u2 2) u17 17),Z3877,(R (R Z870 u2 2) u17 17),(R (R Z870 u2 2) u17 17)⟩,Z1483,Z2366,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3255,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,Z1622,Z2580⟩,⟨⟨Z528,Z3353,Z528,Z528⟩,⟨(R u121 Z1260 121),Z4081,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z2005 u99 99),Z2745⟩,⟨⟨(R u7 Z706 7),Z3722,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1402,(R Z4157 u51 51),Z1402,Z1402⟩,(R Z2274 u107 107),Z2853⟩,⟨⟨Z898,Z3910,Z898,Z898⟩,Z1516,(R u43 Z2388 43),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3271,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1731,(R Z2643 u99 99)⟩,⟨⟨Z568,Z3437,Z568,Z568⟩,⟨(R Z1318 u122 122),Z4098,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2062,Z2765⟩,⟨⟨Z751,Z3776,Z751,Z751⟩,Z1418,Z2315,Z2887⟩,⟨⟨Z948,Z3944,Z948,Z948⟩,Z1536,(R Z2433 u107 107),(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3187,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z989,Z3982,Z989,Z989⟩,Z1571,Z2472⟩,⟨⟨Z450,Z3297,Z450,Z450⟩,⟨Z1172,Z4050,Z1172,Z1172⟩,Z1880,Z2685⟩,⟨⟨Z622,Z3572,Z622,Z622⟩,⟨Z1366,Z4120,Z1366,Z1366⟩,(R Z2168 u122 122),Z2800⟩,⟨⟨(R u65 Z826 65),Z3859,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,Z2343,Z2910⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3233 u59 59) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,Z1610,(R u121 Z2529 121)⟩,⟨⟨(R u43 Z484 43),Z3314,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1210,Z4068,Z1210,Z1210⟩,(R u70 Z1946 70),(R (R (R Z2721 u37 37) u49 49) u61 61)⟩,⟨⟨(R u70 Z670 70),Z3617,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1384,Z4145,Z1384,Z1384⟩,Z2261,Z2837⟩,⟨⟨Z876,Z3881,Z876,Z876⟩,Z1492,Z2371,(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3259,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4016,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1626,(R Z2589 u122 122)⟩,⟨⟨Z550,Z3376,Z550,Z550⟩,⟨(R Z1290 u25 25),Z4085,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2038,Z2750⟩,⟨⟨(R u71 Z720 71),Z3737,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,Z4161,Z1406,Z1406⟩,(R (R Z2300 u37 37) u61 61),Z2857⟩,⟨⟨Z925,Z3918,Z925,Z925⟩,Z1520,Z2398,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3275,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4033,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1742 u97 97),Z2647⟩,⟨⟨Z575,Z3460,Z575,Z575⟩,⟨Z1322,(R Z4102 u36 36),Z1322,Z1322⟩,(R u121 Z2109 121),Z2780⟩,⟨⟨Z761,Z3803,Z761,Z761⟩,Z1422,Z2323,Z2891⟩,⟨⟨Z957,Z3952,Z957,Z957⟩,Z1540,Z2450,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3198,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z995,Z3986,Z995,Z995⟩,Z1576,Z2479⟩,⟨⟨Z457,Z3301,Z457,Z457⟩,⟨Z1181,Z4055,Z1181,Z1181⟩,(R (R Z1900 u69 69) u97 97),Z2689⟩,⟨⟨(R Z630 u69 69),Z3578,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1372,Z4133,Z1372,Z1372⟩,Z2223,Z2804⟩,⟨⟨(R u65 Z834 65),Z3863,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1475,Z2357,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3237 u59 59) u61 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,(R Z4004 u51 51),Z1043,Z1043⟩,Z1614,(R (R Z2564 u34 34) u49 49)⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨Z1215,Z4072,Z1215,Z1215⟩,(R u70 Z1951 70),Z2729⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1388,Z4149,Z1388,Z1388⟩,Z2265,Z2841⟩,⟨⟨Z884,Z3885,Z884,Z884⟩,Z1507,Z2377,(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3263,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),(R Z4020 u36 36),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1633,Z2621⟩,⟨⟨Z556,Z3384,Z556,Z556⟩,⟨Z1300,Z4089,Z1300,Z1300⟩,Z2045,Z2754⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4165,Z1410,Z1410⟩,Z2304,Z2869⟩,⟨⟨Z931,(R Z3928 u51 51),Z931,Z931⟩,Z1526,Z2412,Z3085⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3279,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4037,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,Z2665⟩,⟨⟨Z580,Z3491,Z580,Z580⟩,⟨(R Z1347 u59 59),(R (R Z4107 u36 36) u51 51),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2145,Z2784⟩,⟨⟨Z775,Z3817,Z775,Z775⟩,Z1427,Z2327,Z2895⟩,⟨⟨Z974,Z3962,Z974,Z974⟩,Z1547,Z2458,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3205 u122 122),Z187,Z187⟩,⟨Z1001,Z3990,Z1001,Z1001⟩,Z1582,Z2484⟩,⟨⟨Z466,Z3305,Z466,Z466⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,Z1905,Z2693⟩,⟨⟨(R u6 Z635 6),Z3595,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1376,Z4137,Z1376,Z1376⟩,(R u43 Z2229 43),Z2810⟩,⟨⟨Z845,Z3873,Z845,Z845⟩,Z1479,Z2361,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3244,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4008,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1618,Z2573⟩,⟨⟨(R Z524 u107 107),Z3339,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u121 Z1252 121),Z4076,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1994 71),Z2736⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1392,(R Z4153 u51 51),Z1392,Z1392⟩,Z2269,Z2846⟩,⟨⟨Z894,Z3902,Z894,Z894⟩,Z1511,Z2381,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3267,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1637,Z2629⟩,⟨⟨Z564,Z3415,Z564,Z564⟩,⟨Z1307,Z4094,Z1307,Z1307⟩,Z2054,Z2758⟩,⟨⟨Z735,Z3761,Z735,Z735⟩,Z1414,Z2309,Z2883⟩,⟨⟨Z939,Z3936,Z939,Z939⟩,Z1531,Z2424,Z3095⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3283,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),(R Z4042 u51 51),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1841,Z2677⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3512,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,⟨Z1353,(R Z4111 u36 36),Z1353,Z1353⟩,Z2154,Z2788⟩,⟨⟨Z784,Z3827,Z784,Z784⟩,(R (R Z1451 u25 25) u61 61),Z2331,Z2901⟩,⟨⟨Z979,Z3970,Z979,Z979⟩,Z1562,Z2462,(R u121 Z3148 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479013 ok2479013)
