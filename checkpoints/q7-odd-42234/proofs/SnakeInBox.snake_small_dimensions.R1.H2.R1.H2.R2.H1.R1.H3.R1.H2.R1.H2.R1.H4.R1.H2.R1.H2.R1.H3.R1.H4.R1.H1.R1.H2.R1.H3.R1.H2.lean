import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s1456598 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224686305) (lf 286739) (lf 286739)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 123710025179345)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 15906611405) (lf 15638241481)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 55528894275619) (lf 3473791) (lf 55528894275619) (lf 55528894275619)) (lf 106115691389105) (lf 53332555767837) (lf 7852564565))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (lf 119311039013001) (lf 827491)) (node (node (lf 84628054252200188107194376) (lf 3391797) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959840787) (lf 13893198023) (lf 109412288176132714901618730)) (node (node (lf 4228112407) (lf 3514795) (lf 4228112407) (lf 4228112407)) (lf 95507501207548606221221916) (lf 5973385289) (lf 131957436268750)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 123709890928845) (lf 8389615707))) (node (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 50031738740763) (lf 3408193) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 12396716473473078771788) (lf 59930565189677)) (node (node (lf 53330676293661) (lf 3457387) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971885) (lf 123709622395033) (lf 141303419363561)) (node (node (lf 31338833174565) (lf 116560312827956) (lf 31338833174565) (lf 31338833174565)) (lf 46734412161093) (lf 6510338127) (lf 114852675792886373586534460))) (node (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 7315497035) (lf 1612349146315407398)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 745555) (lf 139104127639781)) (node (node (lf 1008911880453062808) (lf 3539315) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11732417495893935505438) (lf 122060556427418) (lf 9445818464106941382832)) (node (node (lf 8560118009301034123400) (lf 2064508) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026932878649893058) (lf 122610177917086) (lf 1720445433782452286)))) (node (node (node (node (lf 1597587) (lf 17248952513) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 123158724870216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 57729796874309) (lf 141302345490593)) (node (node (lf 1252017190694215698) (lf 3457321) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 132503030833321) (lf 5436465223) (lf 16175145129)) (node (node (lf 12684861589) (lf 3359067) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 118761551593620) (lf 7584211051)) (node (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744817) (lf 68725718556701) (lf 2105561))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 125359358771296) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 876643)) (node (node (lf 119307817394325) (lf 3522869) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 16040714439) (lf 131407411765419)) (node (node (lf 12819112095) (lf 3457381) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 5973286937) (lf 1974385)) (node (node (lf 1026919682631049378) (lf 109962437656616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644392003) (lf 139103322218653) (lf 1007675))) (node (node (node (lf 5570224147) (lf 3293455) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 129206375243971) (lf 129757943210148)) (node (node (lf 87421711769747) (lf 3391811) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 123709085556937) (lf 62129722662989)) (node (node (lf 106113677910173) (lf 3375473) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697948) (lf 1794139) (lf 132507057856721)) (node (node (lf 57728185999397) (lf 128654940913716) (lf 57728185999397) (lf 57728185999397)) (lf 11953940561512800755778) (lf 6510338079) (lf 139104127525053))) (node (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 6241755205) (lf 7047258153)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 6107586579) (lf 139104127639725)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 105565935583390) (lf 1810525) (lf 958547)) (node (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 53332690018385) (lf 8658067553)))) (node (node (node (node (lf 145140366901257) (lf 3162371) (lf 145140366901257) (lf 145140366901257)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 99135754527527676485861384) (lf 123709622460577)) (node (node (lf 10604445847) (lf 3244331) (lf 10604445847) (lf 10604445847)) (lf 1080961229026328744) (lf 6375989323) (lf 1925227)) (node (node (lf 1302559) (lf 3195229) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 6375923735) (lf 7584210991)) (node (node (lf 99517145063587) (lf 109961363914776) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728433) (lf 123709890977997) (lf 1777849))) (node (node (node (lf 647215) (lf 3293449) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 128658162139236) (lf 15906218149) (lf 15906218149)) (lf 50032947060803) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3506491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93091568007182266614972436) (lf 53331750412361) (lf 129758144315562)) (node (node (lf 14966579355) (lf 3424615) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 53332287234073) (lf 111225898279995991999184976)) (node (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (lf 13624729795) (lf 8265136760400524181660) (lf 2072701))) (node (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 129207314800843) (lf 7449944163)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 1008921229322191048) (lf 68726792429645)) (node (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 104576584825608357357961290) (lf 141303419314385)) (node (node (lf 89464347826477860678565896) (lf 1572928) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 6376087583) (lf 139104060407996))) (node (node (node (lf 117108525703317) (lf 3211553) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 13758980293) (lf 62129454227529)) (node (node (lf 6241394717) (lf 3375445) (lf 6241394717) (lf 6241394717)) (lf 94905178115550791936065562) (lf 51133264076821) (lf 139104396091597)) (node (node (lf 6644129827) (lf 3441021) (lf 6644129827) (lf 6644129827)) (lf 96718788228421268288241712) (lf 53332555816989) (lf 1007667)) (node (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5302198343) (lf 106390194929471084095537232) (lf 8657838145)))) (node (node (node (node (lf 13423018121) (lf 3227907) (lf 13423018121) (lf 13423018121)) (node (lf 7315267629) (lf 128657088397396) (lf 7315267629) (lf 7315267629)) (lf 114912455598217) (lf 9445746397716005191840)) (node (node (lf 48930482233365) (lf 3178801) (lf 48930482233365) (lf 48930482233365)) (lf 3959857203) (lf 7449862223) (lf 61030076801067)) (node (node (lf 6375612447) (lf 3375457) (lf 6375612447) (lf 6375612447)) (lf 68723839311917) (lf 1540282755513368598) (lf 909391)) (node (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595480224) (lf 139103053766869) (lf 15638143161))) (node (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 138554169589866) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 107598382910851810972958756)) (node (node (lf 7969822190145161576584) (lf 3162431) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 8191210140627843104918) (lf 3309929) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 14564368585) (lf 132507192107241)) (node (node (lf 11678318759) (lf 1474612) (lf 11678318759) (lf 11678318759)) (lf 55530236715075) (lf 9298167940976408625308) (lf 114852675792889672658419772))) (node (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 1053962173263995074) (lf 1612349146718289990)) (node (node (lf 120409073901723) (lf 3457353) (lf 120409073901723) (lf 120409073901723)) (lf 12953526441) (lf 696403) (lf 132507057873125)) (node (node (lf 864779649745649816) (lf 3391859) (lf 864779649745649816) (lf 864779649745649816)) (lf 4362592303) (lf 121510733373595) (lf 9445818464107210014928)) (node (node (lf 6789194545579406164104) (lf 1835104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 123710025195679) (lf 1720445434587889758))) (node (node (node (lf 954848893111279762) (lf 3309861) (lf 954848893111279762) (lf 954848893111279762)) (lf 11216124835161333678124) (lf 14832771277) (lf 13282160193960214593576)) (node (node (lf 85837127663781805736280084) (lf 3490133) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 102762974726248130400632852) (lf 9298240007368016167116)) (node (node (lf 93469629776035) (lf 3359103) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228420168508112928) (lf 68725718605901) (lf 13651140117477859147826)) (node (node (lf 129204227498147) (lf 119859653066816) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 106390194929469984315408416) (lf 70926084087873))))) (node (node (node (node (node (lf 548899) (lf 141304224686273) (lf 548899) (lf 548899)) (node (lf 129205167022243) (lf 138551351017536) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453701) (lf 123710025179297)) (node (node (lf 1677910035) (lf 3375401) (lf 1677910035) (lf 1677910035)) (lf 132503030849705) (lf 8707854109071898132676) (lf 15638241449)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 121510330671253) (lf 9298240007367613317292)) (node (node (lf 29140078370853) (lf 3506559) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389089) (lf 68725987057741) (lf 7852564533))) (node (node (node (lf 147339658756124) (lf 3482023) (lf 147339658756124) (lf 147339658756124)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 84122774184073) (lf 3424565) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 14966972619) (lf 131407546245323)) (node (node (lf 6375858207) (lf 3375461) (lf 6375858207) (lf 6375858207)) (lf 95509714830349899516968988) (lf 5973385241) (lf 131957436268718)) (node (node (lf 810742502202319010) (lf 1376296) (lf 810742502202319010) (lf 810742502202319010)) (lf 6644342851) (lf 139103322218709) (lf 8389615675))) (node (node (node (lf 5570207763) (lf 3211535) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 3440961) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 53330676293657) (lf 3309933) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971869) (lf 15101272217) (lf 132507192074449)) (node (node (lf 31339370061861) (lf 119858847760436) (lf 31339370061861) (lf 31339370061861)) (lf 55530505183301) (lf 794719) (lf 141304224653533))) (node (node (node (lf 10182981046451145187346) (lf 3522841) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1450033) (lf 5436448837) (lf 1908841)) (node (node (lf 1286173) (lf 3244363) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 680003) (lf 130307900350669)) (node (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 999920078253801626) (lf 9445818463007429755056)) (node (node (lf 8560118009301034107016) (lf 105565599039546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276696404162) (lf 1843297) (lf 1720442135247568958)))) (node (node (node (node (lf 1597603) (lf 17248821441) (lf 1597603) (lf 1597603)) (node (lf 1053944579064422562) (lf 125357748158536) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 99135754527527676485877828) (lf 123709890961617)) (node (node (lf 87421443301523) (lf 3522857) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 6376005711) (lf 132506789159081)) (node (node (lf 14832345237) (lf 3391835) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 120960574849172) (lf 925807)) (node (node (lf 10773132750418941878306) (lf 1245208) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557171377) (lf 105180088500219139439820828) (lf 2105529))) (node (node (node (lf 13691617436) (lf 3178761) (lf 13691617436) (lf 13691617436)) (node (lf 12685025453) (lf 128657893703776) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 811075)) (node (node (lf 101715094446217) (lf 3359035) (lf 101715094446217) (lf 101715094446217)) (lf 93089501971846011145191444) (lf 16040845519) (lf 130857723322570)) (node (node (lf 14966595743) (lf 3506533) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 53332287332425) (lf 62129856946281)) (node (node (lf 1026919682631073957) (lf 116559507521576) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 97322144410151951708749891) (lf 139103053717709) (lf 8255266907))) (node (node (node (lf 3422773267) (lf 3326223) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 132505178579145) (lf 62129722662957)) (node (node (lf 123705863954589) (lf 3408241) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401632412) (lf 52233044189211) (lf 132507057856689)) (node (node (lf 57728186064937) (lf 131953475846196) (lf 57728186064937) (lf 57728186064937)) (lf 112713432342723) (lf 6376087631) (lf 140754468831452))) (node (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 7315497029) (lf 7584161865)) (node (node (lf 6241361947) (lf 3178833) (lf 6241361947) (lf 6241361947)) (lf 94905178124558541550665770) (lf 1744981) (lf 139104396091621)) (node (node (lf 2886000675) (lf 3375485) (lf 2886000675) (lf 2886000675)) (lf 105565935485086) (lf 53332555817045) (lf 958515)) (node (node (lf 58827831894059) (lf 123157785346106) (lf 58827831894059) (lf 58827831894059)) (lf 4899528771) (lf 53332689952801) (lf 8658067521)))) (node (node (node (node (lf 145140367032329) (lf 3187075) (lf 145140367032329) (lf 145140367032329)) (node (lf 7315234859) (lf 119860995244116) (lf 7315234859) (lf 7315234859)) (lf 128106595147973) (lf 141302345375905)) (node (node (lf 10604437650) (lf 3260715) (lf 10604437650) (lf 10604437650)) (lf 1080969475564880044) (lf 7449731147) (lf 59930565173323)) (node (node (lf 2214846491) (lf 3277149) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 1540282755513466950) (lf 909419)) (node (node (lf 125905424130211) (lf 116558433779736) (lf 125905424130211) (lf 125905424130211)) (lf 7121298999747529801888) (lf 139103322218715) (lf 17248887001))) (node (node (node (lf 148439304618014) (lf 3326217) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906349229) (lf 131956697071716) (lf 15906349229) (lf 15906349229)) (lf 58829040083011) (lf 1876069)) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93091568025196665124454420) (lf 62128917192783) (lf 130857655943338)) (node (node (lf 12819095703) (lf 3457383) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 123709622493385) (lf 111225898279995991999184944)) (node (node (lf 1324083581899038754) (lf 128654135607336) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 111063963566275) (lf 9298167940976811344028) (lf 70926889492573))) (node (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 129207314768067) (lf 7449944135)) (node (node (lf 120409073885339) (lf 3375433) (lf 120409073885339) (lf 120409073885339)) (lf 12953526453) (lf 1080978823360118984) (lf 68726792429613)) (node (node (lf 123705863938201) (lf 3506545) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244527) (lf 104576584825608357357961242) (lf 141303419314353)) (node (node (lf 128104447402149) (lf 1638472) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 778319) (lf 1153060608667254972))) (node (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 14832738507) (lf 62129454227497)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 48933972254741) (lf 139104396091565)) (node (node (lf 11208532131) (lf 3473789) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268288241696) (lf 51133398294605) (lf 811091)) (node (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 598087) (lf 106390194929471084095537184) (lf 70926889525345)))) (node (node (node (node (lf 13423149193) (lf 3260675) (lf 13423149193) (lf 13423149193)) (node (lf 4094009381) (lf 131955623329876) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 9445746397716005126304)) (node (node (lf 84628054252200188107210772) (lf 3211569) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3557187619) (lf 14027448523) (lf 109412288176133265261609034)) (node (node (lf 2080595991) (lf 3408225) (lf 2080595991) (lf 2080595991)) (lf 68723839311901) (lf 1540282755110715414) (lf 909359)) (node (node (lf 99517413531813) (lf 128653061865496) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933327044768) (lf 121510733455517) (lf 140753059381432))) (node (node (node (lf 13825851550) (lf 3260685) (lf 13825851550) (lf 13825851550)) (node (lf 3288719399) (lf 138554572243056) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 107598678058756990325784612)) (node (node (lf 7969822190145161560200) (lf 3277119) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524836) (lf 62128917192777) (lf 62129722712141)) (node (node (lf 1318945) (lf 3359083) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 119311307448473) (lf 141303419363565)) (node (node (lf 11678310562) (lf 102266661453876) (lf 11678310562) (lf 11678310562)) (lf 46734412128323) (lf 1826911) (lf 114852675792889672658288700))) (node (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 1679437) (lf 1612349146718289958)) (node (node (lf 120409073868947) (lf 3490121) (lf 120409073868947) (lf 120409073868947)) (lf 12953526425) (lf 6107603027) (lf 139104396091627)) (node (node (lf 1008894837821505688) (lf 3424627) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4362592287) (lf 122610245001371) (lf 9445818464107210014896)) (node (node (lf 8560118009301034123428) (lf 1867876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377215173) (lf 123160269373646) (lf 1720445434587889726))) (node (node (node (lf 954862087250813074) (lf 3162407) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524526761) (lf 15906513101) (lf 16175145189)) (node (node (lf 10805813403) (lf 3539285) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 102762974708232082422267924) (lf 9298240007368016167084)) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 68725718605853) (lf 8389566565)) (node (node (lf 129205167038635) (lf 123158187999296) (lf 129205167038635) (lf 129205167038635)) (lf 13423403202) (lf 123710025212113) (lf 17249050865))))) (node (node (node (node (node (lf 141841429446674) (lf 141304224555201) (lf 141841429446674) (lf 141841429446674)) (node (lf 837765199746654370) (lf 116561655005256) (lf 837765199746654370) (lf 837765199746654370)) (lf 48933166964805) (lf 141302345490641)) (node (node (lf 2080579607) (lf 3408169) (lf 2080579607) (lf 2080579607)) (lf 132504104607919) (lf 1695823) (lf 128108474212521)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 120960776315076) (lf 1957999)) (node (node (lf 55528357437477) (lf 3539327) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744825) (lf 68725987057693) (lf 7852433461))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 131956025983066) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (lf 31339638579237) (lf 16040714443) (lf 131407546245291)) (node (node (lf 10805829787) (lf 3391845) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 6510288969) (lf 131957436039342)) (node (node (lf 1026915284316102818) (lf 102265856147496) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5570617411) (lf 123709890928797) (lf 1007723))) (node (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 3522881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 10625612834976808796184) (lf 3342701) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 7084401006900703232156) (lf 14564270233) (lf 132507192074417)) (node (node (lf 57727649128485) (lf 123157382692916) (lf 57727649128485) (lf 57727649128485)) (lf 55531042054213) (lf 6510338079) (lf 141304224653501))) (node (node (node (lf 99516071190675) (lf 3162395) (lf 99516071190675) (lf 99516071190675)) (lf 26941189365801) (lf 6241787981) (lf 7584161893)) (node (node (lf 2214830107) (lf 3260747) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 679955) (lf 130307900350637)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 120960977551514) (lf 1007733)) (node (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (lf 1026937276964839618) (lf 53332690051161) (lf 2105473)))) (node (node (node (node (lf 13020446866) (lf 141303419248833) (lf 13020446866) (lf 13020446866)) (node (lf 1417261) (lf 128656283091016) (lf 1417261) (lf 1417261)) (lf 99135754527523827993837576) (lf 141302345474257)) (node (node (lf 86871620378770) (lf 3162411) (lf 86871620378770) (lf 86871620378770)) (lf 132504104607913) (lf 7449747535) (lf 15638012073)) (node (node (lf 14832607389) (lf 3440987) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 990910679573102740) (lf 7584210991)) (node (node (lf 10773348923201055662114) (lf 102264782405656) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557171361) (lf 105181121531399715726917660) (lf 1908953))) (node (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 131956428636256) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 811043)) (node (node (lf 119309428007061) (lf 3391803) (lf 119309428007061) (lf 119309428007061)) (lf 93091568025198314593337380) (lf 8781650092566125297862) (lf 130857723322538)) (node (node (lf 10671579287) (lf 3359079) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 53332287332377) (lf 70926084202605)) (node (node (lf 1368103) (lf 119858042454056) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 139103053717661) (lf 8255266875))) (node (node (node (lf 5570256915) (lf 3178773) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 123705863954585) (lf 3441009) (lf 123705863954585) (lf 123705863954585)) (lf 9298010295745849426076) (lf 51133398278171) (lf 141303419347153)) (node (node (lf 89464347826477860678582308) (lf 138550545711156) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111478853827) (lf 778331) (lf 140754468831420))) (node (node (node (lf 117110136283283) (lf 3490077) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 7315628109) (lf 7584161833)) (node (node (lf 2214830101) (lf 3211601) (lf 2214830101) (lf 2214830101)) (lf 94905178124558541550665754) (lf 48933972369429) (lf 132507057823949)) (node (node (lf 3422871587) (lf 3391869) (lf 3422871587) (lf 3422871587)) (lf 105015844126878) (lf 53332555817037) (lf 1007715)) (node (node (lf 58827831861283) (lf 125356808634426) (lf 58827831861283) (lf 58827831861283)) (lf 4899528771) (lf 53332555800657) (lf 8657969249)))) (node (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 9445746397716005191888)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (lf 1080969475564880040) (lf 6375989319) (lf 59930565173291)) (node (node (lf 2214846487) (lf 3342685) (lf 2214846487) (lf 2214846487)) (lf 35738221977645) (lf 1540282755513466902) (lf 7449960527)) (node (node (lf 99517413499043) (lf 119856968712216) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933595545776) (lf 123709890977949) (lf 17248886969))) (node (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 107598678076773038304280644)) (node (node (lf 7969822190145161576596) (lf 3277117) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93091568025198314593222676) (lf 53331750395977) (lf 1941613)) (node (node (lf 14966579351) (lf 3506535) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 15101272277) (lf 111225898279995991998988336)) (node (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 9298167940976811278492) (lf 68726792364093))) (node (node (node (lf 84672462880915) (lf 3211543) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 981897982156300482) (lf 7449894983)) (node (node (lf 102815008776339) (lf 3408201) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 1080987069898670284) (lf 110016382146554406048989228)) (node (node (lf 123708011454621) (lf 3539313) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 122610379350219) (lf 132506789224625)) (node (node (lf 97318121808009) (lf 1736788) (lf 97318121808009) (lf 97318121808009)) (lf 125908377182403) (lf 778271) (lf 8657952863))) (node (node (node (lf 117110136348821) (lf 3326241) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 15906480331) (lf 57731139051561)) (node (node (lf 6241361941) (lf 3424597) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 51132995510293) (lf 139104127590605)) (node (node (lf 11476967587) (lf 3506557) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288176160) (lf 68725718605909) (lf 811059)) (node (node (lf 129204361732267) (lf 109964048269376) (lf 129204361732267) (lf 129204361732267)) (lf 581699) (lf 106390194929471084095471648) (lf 70926889525313)))) (node (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 84628054252196339615170568) (lf 3309873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3557187603) (lf 14966989007) (lf 109412288176133265261609002)) (node (node (lf 4228112411) (lf 3440993) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 1777753) (lf 132507192090831)) (node (node (lf 125905692598437) (lf 131951596797976) (lf 125905692598437) (lf 125905692598437)) (lf 9445602263833815416992) (lf 139103053766861) (lf 1024123))) (node (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 12175328513094859710530) (lf 107598678076773038304034852)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 103366442524820) (lf 12396644407632502292552) (lf 62129722712109)) (node (node (lf 53330676293663) (lf 3391851) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472877) (lf 14564368537) (lf 132507192107217)) (node (node (lf 1384489) (lf 105565196386356) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 6510338139) (lf 114852675792889672121417788))) (node (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 5436448843) (lf 1612345847780524070)) (node (node (lf 837756402579759250) (lf 3539273) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416524441) (lf 5704933443) (lf 132507057873101)) (node (node (lf 1008911880453079196) (lf 3473779) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4228341807) (lf 122060556427466) (lf 8892402629997261095088)) (node (node (lf 8560081976655523119240) (lf 1917034) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 123160269373598) (lf 1720445434587758654))) (node (node (node (lf 954862087519248530) (lf 3211559) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783085) (lf 14832738501) (lf 132506789388489)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 102762974726246480931749908) (lf 8855504637150434525356)) (node (node (lf 29139809902627) (lf 3408255) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421857) (lf 53332555767885) (lf 8389566549)) (node (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (lf 13826064583) (lf 141302345490653) (lf 17249050849))))) (node (node (node (node (node (lf 1335443) (lf 17248952545) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 119860189937736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 48933703852103) (lf 123710025113761)) (node (node (lf 2080563219) (lf 3424553) (lf 2080563219) (lf 2080563219)) (lf 106114751766697) (lf 5436465227) (lf 16175145161)) (node (node (lf 14832378013) (lf 3539287) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 120960776315028) (lf 7584211051)) (node (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (lf 106115691323553) (lf 68725718556749) (lf 2105577))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 101715094462601) (lf 3506485) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834789) (lf 14966972615) (lf 130307900137643)) (node (node (lf 10805829783) (lf 3424613) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 6510288921) (lf 131407344681134)) (node (node (lf 1026919682362613922) (lf 105564391079976) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6644359235) (lf 139103322218701) (lf 1007707))) (node (node (node (lf 3422740499) (lf 3260687) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542185) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 10625756967207516225564) (lf 3285391) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9298023808194401697964) (lf 1008925627771322520) (lf 141303419347177)) (node (node (lf 31338833158153) (lf 125356405981236) (lf 31338833158153) (lf 31338833158153)) (lf 55531042086981) (lf 6510338127) (lf 141304224522429))) (node (node (node (lf 117108257235091) (lf 3195163) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 7315529805) (lf 7047258185)) (node (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 6107586627) (lf 139104127639757)) (node (node (lf 2885984291) (lf 3187075) (lf 2885984291) (lf 2885984291)) (lf 105565935583406) (lf 122060489179290) (lf 958563)) (node (node (lf 32438613270563) (lf 116560715481146) (lf 32438613270563) (lf 32438613270563)) (lf 1026937276964864197) (lf 53332690051153) (lf 8658067569)))) (node (node (node (node (lf 40134926082057) (lf 1157563658807279808) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703019) (lf 131954818023496) (lf 3288703019) (lf 3288703019)) (lf 99135754527527676485877768) (lf 123709890896033)) (node (node (lf 10201784466) (lf 3195179) (lf 10201784466) (lf 10201784466)) (lf 864788446912544936) (lf 5302214727) (lf 1080992018976014504)) (node (node (lf 8117414157133615939732) (lf 3490139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 6376022087) (lf 7584211023)) (node (node (lf 95119098552483) (lf 105563317338136) (lf 95119098552483) (lf 95119098552483)) (lf 106115557105825) (lf 123709890978005) (lf 1908921))) (node (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 7181459523)) (node (node (lf 101715631349897) (lf 3440955) (lf 101715631349897) (lf 101715631349897)) (lf 93091568025198314593337364) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 12819095707) (lf 3408231) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 48933972287513) (lf 62129856946225)) (node (node (lf 2751782947) (lf 123156577386536) (lf 2751782947) (lf 2751782947)) (lf 13624713411) (lf 9298167940976811344076) (lf 8255135803))) (node (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 129206509461699) (lf 129757741613220)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 123708011454623) (lf 3457393) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 52232909905995) (lf 132507057660081)) (node (node (lf 89464347826477860678582280) (lf 1523770) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907571876035) (lf 6376087631) (lf 140754468700348))) (node (node (node (lf 99516339658901) (lf 3178785) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 14027432139) (lf 7047028777)) (node (node (lf 4093911069) (lf 3342673) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550600218) (lf 51132995624981) (lf 132507057823917)) (node (node (lf 3422904355) (lf 3416479) (lf 3422904355) (lf 3422904355)) (lf 1581121) (lf 68725987057755) (lf 1007699)) (node (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5302198343) (lf 53332555735073) (lf 8657969217)))) (node (node (node (node (lf 11275534473) (lf 3219847) (lf 11275534473) (lf 11275534473)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 18143619768341) (lf 3522861) (lf 18143619768341) (lf 18143619768341)) (lf 1080969475564863656) (lf 7449731143) (lf 61030076801099)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (lf 68723839311925) (lf 1540279456575832086) (lf 7449960495)) (node (node (lf 125905692565667) (lf 123155503644696) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545760) (lf 121510733455565) (lf 17248755897))) (node (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 107598678076773038304280612)) (node (node (lf 7969822186296669536392) (lf 3309885) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 62127843418185) (lf 62129722712165)) (node (node (lf 14966841503) (lf 3539303) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 123709622493337) (lf 111225898279995991730552880)) (node (node (lf 11275657378) (lf 138549740404776) (lf 11275657378) (lf 11275657378)) (lf 46734143692867) (lf 9298154428528259072156) (lf 114852675792889672658419804))) (node (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 1053955576194228418) (lf 7449894951)) (node (node (lf 120407194820755) (lf 3424585) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 1080987069898653896) (lf 110016824868412175078228012)) (node (node (lf 123708011454617) (lf 3359091) (lf 123708011454617) (lf 123708011454617)) (lf 4362592315) (lf 122610379350171) (lf 141303419117745)) (node (node (lf 101716705222793) (lf 1785946) (lf 101716705222793) (lf 101716705222793)) (lf 117111747322053) (lf 123710025195727) (lf 7449862207))) (node (node (node (lf 810733705035423890) (lf 3227941) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124826914795126824) (lf 14027432133) (lf 62129453998121)) (node (node (lf 6241624093) (lf 3473749) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 102762974726248130400632900) (lf 139104127590573)) (node (node (lf 11476983971) (lf 3539325) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268019740704) (lf 51133398294557) (lf 679987)) (node (node (lf 102815948431523) (lf 116561118134336) (lf 102815948431523) (lf 102815948431523)) (lf 647239) (lf 106390194929471083827036192) (lf 70926889394241)))) (node (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 90673421238059478307651620) (lf 123159932829786) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107668971721) (lf 9445746396616225063072)) (node (node (lf 84628054252200188107210760) (lf 3375413) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3959840803) (lf 16040730831) (lf 109412288167125515646877738)) (node (node (lf 6375596059) (lf 3490145) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 6510288981) (lf 132507192090799)) (node (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 139103053766813) (lf 8389615723))) (node (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 12175328519692063703115) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 3375425) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 12396716465226540220488) (lf 68726792478821)) (node (node (lf 53328528777241) (lf 3441003) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 15101272265) (lf 132507192107185)) (node (node (lf 26940786663461) (lf 109963242962996) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 6510338139) (lf 114852565098911132447113276))) (node (node (node (lf 46732801155093) (lf 3424537) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 5167996997) (lf 1612349146718060582)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845361676440) (lf 5704933395) (lf 132507057873069)) (node (node (lf 1008911880453079192) (lf 3506547) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4228341791) (lf 999920078253801626) (lf 9445818464107209818288)) (node (node (lf 8560118005452542083208) (lf 1966192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 954875284611965122) (lf 123160269275294) (lf 14093889000143992897598))) (node (node (node (lf 954862087519273109) (lf 3227943) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849709) (lf 15906480325) (lf 132506789388457)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 55528088969251) (lf 3441023) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744829) (lf 68725987057749) (lf 8389566517)) (node (node (lf 129204361715875) (lf 128655746220096) (lf 129204361715875) (lf 129204361715875)) (lf 13826056386) (lf 123710025212065) (lf 17249050817))))))
set_option maxRecDepth 524288 in
private def p1456598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f9e16389d097c7061c5f18b8a97cb03fc2b2484192ce21025f1cab105592f861d7845697bf1964586863497bb04245794b7b8ef22dec2894bdb8f06276a5ecc0330112211c4a3885897af0a64156492989ee24a431d4bd58f3e1afc3db4bd38f3a2d925e8c79d0f6d2f3e3328634949f25ec5274bcd95de13da47ac96511e91446288840e924f2594493485f92ca217a5e4cbc913012f2e3ce86c715da2e843db48d792ca235a5e4c9330cb12f1e3d287da978b144c32c8bc39266240a5e0c66515da2df43ee4b7f8a4a2dfa5dfcb7d0fb12ef618b877f0f752eee4c08737129f25444a74bb98976102a55ac4550d6123e647c8ab5055d2ede1ab87da976b1adc5d74bb38e160fcc5d8cb130fb12ebe3118636908b21140194ae795ce17ca5d6c5f9123f248448f4bab8f3e1ae43db4ac18012036c5604ba9860a1eea5d3c7a3061e1eea444c7a311112e9647e891897471c2c3ec4ba1954225aa5cfc73112f325e45cec97b12912e6e39286aa973301cc05d4b9796361eea5cacb1b0fb12e4e4b6891a97231c1c5c7c6290cb12e3603682c097171e0c0c38a9a96df1e945b74b89837e1cca5c3caa111e12e1629681430be52e0e02f82b0970314ac5bfc4bb0be12df64bf893192ca24c25bdc8ff12de25625bcc4d907e60f142898a6f09ed2c465888b6a96ef1e145aa4b7584e61cca5b9c3c509ed2dc626c84f696df1c243ec4b6d860a1f425b5c4d909f12da62c987ce9583115c2b348c586ae2b02413c82711892d9e389865896cb170c3ec48219042249a5b1c4bb0e612d86389865a96bf0f0c31a4b5d89c620425adc6bf0f712d66002887d102b25a440a4a5b94b600ca230c6a10d3a118421d4b5780ba0aba565c05f159520d641a802296ab13645a9c05f09f12d461e2863490270d4417d4811902620425a7c3f30a252d364ba882509f12d2e02f82ae96930f1431a892909ed07b60f481ed0aa6154405f80c3087210d452947df8fde0d5c3ef48df92ce237a1a4c3af08e20f921a3c349004a0d1a562c803168e2af43788ac4968f1f3c3e685ad15e52bd62668af4957b0cfc55e4b4588f611dc3234b439686169c37a87ca96872b1c3e587cd0b522af25a0ca8108a92cfe240802b0b521c0259ec47d07bd2cee337866d0cd228cc2678a0a967311f41f24b2d965a2ce44d4867314152ce633b867113612cb65968a32966b2cc437a86f716692cde59886f30de22cd649d802b16670cfc3e74b318f961f3419e893a965f0b2c00780a0965b283c33a89b494cf199c33489a89277167c5334829894a126c3b0454f905224ec4ab869b0a9e1de258bc5410c39228658b88a095ab041c2408ad496571d8c594c2530eb12c9e118802a91b3254446c4b258d6a191a591c22f00552c86491870b163f20a44bc87e2963b1edc58dcaaf12d52c6635a8734962f25bc4424b158b862bac589caa90a2524064b28900962329bc28948fd92f623f2587c22f057d2c365508922917700cc1b08847128e22ea583c34306822c1a585c3f30cb1214e429896710dd2b762458adc9613140c1604b078de200aa425c3250575207e019881f10952c1618782ec960724b44bd88d291e723cc4b7891a96031c643ec4aff81b60c0a57ec6ed00552bee19d87ce9117209c445488792ca221a57ccaaf12452bde55d8a9c95eb1bb43b14af38de22b52578c82111452bbe41088f495db1c2c31ec6210cb118e631c87670c792bae2e187dc95d31f64573caaf12312b9656d885c95c7096c01d4a6b94d625e2570cadb11812b7e2fb8add891a1f6256dc96f11412b6655787da95af2354492c96f12492b56379802a90c324844304ad387ae1412432c96710c912663ee84990fb52b4601980c71086219e4b48866959f0cc417e4acd87ba00aa565c4d909f5222618487ba9047208c4444ac98ef2227c4bd8956958f1bdc0154ac58b561f2a4b6c96f12d92b0e557889e958316fc3ee4abf8b1e1582454c82711512af619e802a904b209447c4abb89f624a6494895111ed2ae61588ab791f22ad649088a6956725bc4794ab194e22292557c97b12f121fe2b787ba856b258c43f42ab85561dac15a4aad85d622ae41488aa91b7209446d4aab8dc21f32554c90112ca25fa2e5c4e10b960fdc2894aa78ad21542552c86b1127251c4494aa385320c3c1564aa192f624b254fc47d00552a763c083c50c752a6e310863695330cdc0154a8188e62a0254bc23903dd2a56326864908fe1bbc0154a938c9a192423f83de9523080c3594a8f8c461adc34e4a8d8c461afc34d4a8b92f624ea544c25f00752a1e3bf83170fd61ee2542c475044e00aa541c4750ac92a0623a87ca94ff036401d4a7d932e017c4e2493392a224ca521ca43000929ee02b84f894f30bf453bc1370ac129d606d856094e7128c01d4a71904624a2537ca6b11f929b61f98a0894d720a44784a698c9e191c34181a294a300140c48a5094cf16740154a65866a2932531c335066600aa530c6ad0d6608cc52fc47500552976225802a94b7210c40bc023102e20da52cc7070cb5295e409805b102320440024a5588a61ac2529c00514a3008c40889671069293e4968658949b1ba4373802a94970c9417e4a498d8e291e18b87b8948b0fe422683b2948700cc40a8969108529064218032904320844b84a3f875e1aaa51ec0fd0055) (ReplayFast.packedGroup 6 0x207c41d88ef10d6336c2a9890d11ea2fc427b8401078e337638584be99b7045402280e50189214e3d489b910a6275266cc7cb0f9e0cfc526485390a6276a66bc3c9119618b44084cd586ba2f62429c9d71346214c669c51f13b1333e484897c90a732cc42989d8998b2a041d9847f08fa1f2a429c4db053215ac66288ff123614542f885f3022a333c16382cb10a6154c4868cd18c422122429c115017e030c0a288530111333e310818709b60a64424886d0ef2243441288a90aa615445b5896f17ae02fc22e805f061633360a28ccb903a21ca662c4db05323312664c29915662b6c48482b117ae1894313806100b60c2c4088835198f15f41e384f6998b18844844cc390de0512660c4db0ad617c42f98add107621cc0a280e501da154c27c8cbf91ea243265ec35712de2b0c3ee4cbb90ce290265cccb7192925be183896e996f1ea43d389e8996b1ea464a4cb38b86173450f4cb1893a129c2154caf84062bf2656c4b90966296a655c07506720af2654c503075e1592653c9dd0d7e276a652c12b02b5328e12c825d02f1328663186aa993f00e425186b312ce081264ec7a30f3e27ba64dc4a709460eca64cc1350121325e25383fe96c318a45b04c95939e324e60a87dc9923277c5b789dc991f1c1c34d4c8d82620372645c6210d7e18d2644c6230c6931fe63f8a370d7e28ca643c4ab0e4a177601a85de8bb7177401b85da8e831d043a386aa990b0f342124c83826a024a640c9a3059a262a63fc6b90d8e28c25efc9db166e26e24afcbd312be2f7c3db4c7b8a12042c2824bdf8f720c3c4e2856f13852f4e3d087a313d12f2e148822d16b708843564aed800e2bb25a4c7a3174e1edc36389c69687009c06e496382ea258a59bc18715452bb60368a49857e0af411781a492f7114c225855507c214124afc95f13d21e843db496f85320b1c0c382ac92d3114c1d949678d56089c359496582860b341bc49638446068a4b0ca3f07ba1154355495f93d615bc4f44185830a2a6a4aec7e71795256e3348bde92b31e045a44957900a2d0a4a3c521166d24863fa8a48922f1fa45e949118cca2bb2487c79f16b522f61268c7a804722f40114005917a001243ac8bd10e920ce45e88328067245c01948e7922e239a418c917106120ee4a3883a903b251c40e481b928e206a472c94711c920664b1881890ef258c43b485792c6215a427c963109d20be4b1882e921725a448848e192d22382447c969111d22e64b388b8911b259c446487b92ce21ea424c965109124264b78958875725bc1d5490592de242a456c96f1159211e4bd8846918f25ec484421f918e087a459c8c71165218e463886281f3248407c48c99242243a44bc92112091de64b0877890db257c3bc484992b61de2423c9570ef120fe4ae8778875723241d5421f912e087a07cc86d01f100ce42480329077211c0194023907e008a41cc8390045207641d8022800b2074002481b9036001240cc81900092f8e240802a83db1eb40f64bcb8cca2f2a5efc78317c524a63c0892896f318845ef4b498cce2d2259bc78116f1200e4018b3694931dec5244c578efe315a62ec77f18b930063f98c008fbf1ea43ef4b5b8ef62d6a61ec2dd1879306e3328c1a98630b746184ba78efe2e9a5c5c66917152a8e3bf8aa2950f1e745434a8d8f3e2a3261bc223186d30fe3ff8c3e90970b4c4254a97841e2a5a5f0c47117c131f60c8819b040d31ee110829298f31b8c3244c7782860b241b94c7580320784639c1e302e606ea56acad5073931c61958b6898df25e43ed4c6d895612743b04c6b8eb6127c3b1495188061cc24a0c9511281316e353856491472594451493d92de24f2421c0fb072d20de3ce8c5d0e2a00cc4218969106e316c36286c3004531a60f9826098cf0f643254c6582620bf256ac7cd15aa1f3a631c6dd0dbe00aa630c1fb05f52106420803298bf089c1034b8f87e62e3a62ec585063e1eea62dc7b90f6e0c7c18e8583004531662e487dc98af017418f82ae98ab03d4157483d8046245c41e4c538f3e314635c87b8989f15bc5094c4d8c221d8a625c75b08f61d82624c12b0735311e4b688fe988b041c0154c4382aa0e62620c79d0f71205640a8004919f258c46748cd92d2233261fc32b0f9930f63468c3b8a8a1e6a61cc05101fa01f261bc175035130d625783e9085505de0bb82fa986725e43994c31802a151405c4c2f8f4215bc3db4c2d84460bea615c7130fb130a610182fa984f0f3c3234c25864a0e5a5cec3e91739308e09280fb02b5053e0a780d902712e762578424925b2e744964c218e661ee460fc96d129530761ec864695fb0c0c17d80ff14c11bee3778afc8df31be401486fa98371884385865a983319cc5ba4c178fb630561ab89d09827009c01286fc982316643e783698ac2157411980ff150200aa1b3c369006a0d9a607c971123a16143dd80ef0be530362ea87dc98171dc43ba8c0997921f6a603c5ad0b5600aa602c5a70b5200aa2e0c5c10bee12242894c03804e00a41a24c0189761c1c33586b90e612ffe28f8b7097fb0afc15d810900f12fee4f7830913fd2fe623d84d097ef1fdc5de4b498c422d224acc9590ef12fd633d89da97e7064c3244ad795ae10325f8c9e713ca27ac4f48bef8a56136c5b94bed81fe00aa5f5c299139d2fa63c28783142d)) (q (ReplayFast.packedGroup 6 0x249c4518bd7060a0c1c69787ce9a770b843e6830517ae227c5578c9484db061c69d826d0b86324a552c0c7154a07c269ec9fd0cf634de3858a0084db061c69d826d06be34da69dcb311a73332459a8803149a28cc3848a3084db15244c2882712fa22b44bf826d13a130ee2e18c3a9993167c5994c3b93460a643ec897f12fa249c4518d31187634e45eb82b1060a1f3c3e685690d6a3394279c6690c6e18e43b984f3199134e61af87d9030e34cc69bc985104e34944e84d318616060c5eb4c3b8a92268c3ec897f12fa22b44c2882704da228c69082991a62305469a8bd705620c1402f87cf0f9a15a42cf8c3a838b1cc40e287349a6315244d187d912fe25f445688a31a420a64698830517ae0abc176818700b6031c4358299103a15f46724d318a92268c3ec897f12fa22b44c2882704da228c6908299124e1f3c3e685690b3e34bc69a82b100be30ee69886690cc62bcc59a8b2d13320b6c61d4d3180be1ad44c1891f12fe249c698863909e60f1c66685f29a6b061c699cb3513b534c64c0894f0d6a2bcc59a8a330e661cc41348cac9a5f1ad42cf893b149a2bcc37b89ff140227f431181870ce618da136c8a31a420a641ab830706e22f5c15782ed05d6099c136817d00b6031c449c86910d6224c0f888191a5b137431788489a57017c63b8ae1055d34a60fc86ac9a4f136428a4d25860e04f41b94d2389b22122690c299061a01841574d1f855e039c1764d1d90ce223c0f882f10082031a68dc00f0821346636484b90e61345e0a285f49a2b061c31c4c11841e30444f04cf3930a209c4be88ad12fe228c14c8357060e33ca608cc1113a92b461228ad086d31f3c1b487ca99df01046774d13949a1f32608c2e117cb16643e787cb046630445f286e10dea00ac07f81090aca142c688c4a317c12ae65758ab905d92f962cc87cf0f9608cc6088be5021200ac540856500a232325f2c2330b32141c285853908fe0f8401583af17c92ae645989848d2716042be8816886f0e8c1e4426580be2ae45a9421f875225f4482898503da18c421a84370d262054408883514820c2c0c18265043d00161d48cbd0c46189c40a800510e223a40a285f508ba121c21e4d0f89ba137c4084d0d85b6262a5a9c52d16a513a627488189a171f343e785ad1499101620284030be1342631784e7121117e60a285f89a0f06c40d78a42896b12d42f84d058c9a191c11881a2968b2d142684d0384e60dc2680c27312c92d063708b41180e1f2a67fc4e909ce03045214cfd946e12ec5064b418dee1f3411782250c9e1ab435883d5094a2d0267dc8490aa2154c676862b08ba121c05f8853887a0b9e46f8834841f214c10782e713c1339628f84d912fe260c47a890119ca2122574c91f0be124663858ae917010b9e65987a905ce26e44eb8299123232cc3d484e119da277248cc6e10f961f34323847d021a16c2173c67b0d0233e448c89c1138a270c17389cb137e13642b58513174a2dfa67cccf9142a14845044cf98a3e149450249198d0219ec48c8a13140e289467bc4d91765338e55487d892331a0433d84e1123233065168bb31411246627082990d0219ec31989191982144a48cc8ff112e2acc4c187dd0fb20d5c38589191436017c2b584f8998313841f98a05141e15ac38587d912fe260c47a8849123e338a48cc89711fa260c48c87dd0fb20d7c1ae870b1982286a107c853041e27822b6c8271309083e10789b885cf1a041f989be84730fcc5e2420f93b232cc173851d0a4a149c1078a0707b61a04326864718f61bd4593420f853213ac3d484e10ada27441ab830715d625fc4be898511462124456882705d60bb40b880bf018633dc3cd82c506e20abc11c820f00c62144449862903e133de33d8681141e26a4674c273058e0dc22b6cced19d215b43408cf585b61e6a173ccb30f520b9c4eb4cf3855e0bb463b837301ca01040898cef818e018c427886885cf0b9c4d14ced8c5233b2675c97d0fb10b9e270829909d60b9c1ab82c7060e2bac4bf897d130a228c4808849115a209c5eb82af0a2614541768c7702fa00fc1d380bf19dd0b9e173862909c233ac4bf89010a260fa41f98cf313ea27fc1ed86810dc2191a679cce90a720f6c340879b08520b6c00b4ce999d22832675cceb0fb90b9e270829909d62dec484884710da23fc48d897d113e232428a87dd0fb20b9c0bd871319e61c2c51b8ce9140133ce3758bf18cf61922429c9db05c22fc44294cf186be0d7452d4bf199662fc44eb4cef80c6206c4284bf193c226e427082990f522fc43d487dd0fb21c4c6754ced921225f4615456d99d2266a173c12106ba1f6424b883b10822144439856d0aa617cc05f82e68adb0a642b8856d106a0c2c1598bd7007e0b2c0314ceb99d63052173c2e7028a0b2c5eb4ceb93ba33a666c85ad0b56293455e87cc99cf16f44eb4ce5923e144c671ccd70be133861e48cdf800a234266bc3a709f213dc02d840308c6335a66dc29912112fc6668897e90a732cc42989eb13ce27b44dd89e90ad632dc26d851f17e22acc48284f716d6154c2a883bf00c2016c66d889711fa260c48c87dd0fb217cc08b8493049632ee65d80c499b71454310811b1212031414d881910d12fc64f389eb0a3e27a426d8cb70ad623fc48d897d0a2614542f885f30fba1f6424481150496) (q (ReplayFast.packedGroup 6 0x10c17889090486195a026c04d13b1046e14c830f174e1ee4236811b04da03c407a8c5715ca0282136c58b103a244a08dc1831a62086445081d0809b09b4107804d13460a64187879d13aa046c16585c30fba25fc4be88a3120222b417682eb12da079405e854905320c3c3ce8ba718ba1ee42b4858304260e9428385051952262c02b80670ac21594159800d094605ec2ef8179006a06e21d2c51d10722074427886b0749046e4ea854905320c3c438811312e225ac45188ab155e0abc17687dd008217240638869109e2144031411390e20a641878ba70f7215a42c186c30e2e1f744bf897d1306217c45188ad123e2f5c15782ed05d605f402b80410a0e147440b8839107a356c476884f112a00b4017811b0226018c0f886b915591c5e38b887185320c3c4384aad8bee027c00784be874b357c03180c70566046c0be85190a2a0e9440c487198ba25c44b588a31156347a42acc5d15e2315a428c5c70b920a64187871712e225ac45188ab155e0abc17682eb0fb6016456847178b8e172414c830f174e1ee42c186c3102e20f452089430e2e1f6c4bf897d114622b46ad82ec8e2f0a641878717048a1c4417586d5115e228c59b46c385322ab2026c04d13451a664ba891f0be512d62c184b48ca321544388a41028a1942024c5190a260124044404d84da083c3ce804d058a2754361851d0f361a642e1852512d6274c5578687106f1f6438ac70b13bd1b0e1ab82cb058a0d741af835105320c3c3d882e1182a262c29e879b0b861a644b8896b12ea228c557891f1602123452085690b06161440b85070306015c15946998cc6170c165898b0a7a0d741af8299061e2e9c62e87b90ad2160c35a85050a0e015c34c87d912fe228c49882b30306070440b865f07ee290234cc705106e1c2c4ee89df0d5628fc33d868708960f82328c5f70b82122427280890a3118be41d869910a2000403145e583060aca026c62f009a0c3c14c88a3055e015c28e89d50a122f7c1ed852513a501362a488af12e225fc6b38ba7114a227c2f28823009918be2a4865115be0c3c14c88a3055e016462b8bd702fa34c41ae835f199a25cc4b58975128222ac557891f08661f643178d5b106a0bc44468715108118be3ec835d06be0a641878583187629043898d1c88670d741af8299061e171c3eb88451482206440b8d1d08661b0c317869a999b0c3c14c88a3055e016462b8b371a622f5c1ae835f174e1ee42c18d5b106a20f46b188411286171c66682f1116626143ec88370e1e1b52666c8a318ae160c41a888d02fa195c271884895bf228c1878299055e152456f8975123e33342c280ed0b8617ca666cadf12ea247c4b58aaf1156228c698835706ba0d7c6b485c718762b742c18ccd0bed35a618788a317ae05f414c82af1a6220ec52088511a3a018c021862910912b7e18788a317ae05f414c82af1a620d5c1ae835f174e31743dc85831ab620d440b881d111a21c4428814500c6010c42088490b8e195c17888b11166247c4c28ade8caf1a540f846518a9222bc4b8897f1ace229444f88230b8601363ec854916020d741af883b148221ac5d38583061e1ee462e835f0532205c0c1821304320bc4063804d108e194432b81cc9acf25c46b347158e2a07c234cc83b1482214468e806300860104424869905e1359e4bf88af174e160c62e835d06be0a641878bd71a62356c0be8817107a0bc452088950b8e07c441b87d89acb0f6c2824d6397ae34c46b0c17d14a5357e27280450a2935761ea85049ab70a6469882af103a010443580c69aab045c2f9426d841e1e741368d5513b1356614c897112d6228c42488ab05da0bac0b8869903e200740c180c700b60aca6abc299061e20ec420886b1aae2e9c3dc85870b1220d4556cd3104262ab444f4d57853225c44b588a3115635441764d558afe2e9c4b58aaf15d5354e03082b29aa30a6469082af00b6031a6a7c2b309f205f426e4d4d89be016c27c426d841e1e7413689d89a9724cc41f4b138ba62c4c580426d9346147c6a582cb0afe2e9c187896b155e25d448f8c3b12e2240445188f5053235340c382b300b6170c26c826d0a2935362e184d90be2144c66b88469a9715fc5d38975123e25ac5578971114623d41ae835f05320c3c5eb8d211a620abc0be805b0a3e352a246c5f30fb217c409d848d072e0e6c420822b10de0d3407181449a970eec61dc5c718750eee42083bb1481083e10789b89a930f1c52d4d4795e61f326a2c70b1395350e3e787cd0dee24ea1ddc83507762052312c6270c4a2052697c5c31a4d083e10789d899ab1c4c515420f841e278246cc69316a6137626e84df102910464538861104a229446c8a7100be14b400783c51a5e2cbc2f7841098230ed4326426d86be3352107cc11041e1ea41364d41999229345984d2b860e34aa69fc8f916d534ee1e284fa9a730bb469ac0bd0ac134be1e2867509ee1dcc54e43bb89ba0eec27b4c3b95ba17c2136c9a304da0b1c4e885c30532268c61d8d35166234e4279892311fa147c26c85130caa211a61dc5c316621f644bf89271a6a34cc279c6b5199219a431b8623149a2772136c9a3187609b469785c3166234e44d18b3109e6200c6648a4d192113ce35a829912fe25f449388a309e60ac2697cc3b0b86268c1368d3b134634bc4bf8c929a5f) (ReplayFast.packedGroup 6 0x30544288be710e2044c4b8896b114622ac1578cef05d921463d48299059621542df88508bcb13ac3d48c15122617943ee4bc98e320fc45e48b0099f7138c28943a58b860e92470c00100820c2c0f848b183861cda2dac26f0d9e1cca1d4c69719e232e413786cf114a253c39a43a780b205f421943a5800a0e941d3897d12da16d21d3c8b10f521f6438787dd06ba0d7c5b78005074a01341d3836f061e0a6467d897112d625d445188ab118e247c22e89d70d2e223c47083a901ca21ba1d4c5f5097213844248551075210f267dc7a905c22e9c62e895f0b062cde3678cf09163013440489de874f202418787a905320b2c42a89df116225fc4be88a3120225b41578ba700b2160c6b1852709c60e9c42448b18f522e8a328cba7172617c22f6c56f174d0e96026880906de00144588b3712fe25f44c0898311462404498896d115a253c48f89df0f520c3c3dc86cf174e160c2b48c5d0a9213ac14c865102260bb41d2850700ae0acc0e481c1038605f4385865b0e6e18ac2f688391abe2062328c7a9061e1ee43678ba70ad2160c62e835d06be0c3c14c86510a0e015c15782b3038632b40e4870b0e6d194628e88170ca133ce47e88d2966f1ea43ec88090e29039600e829901da03941598aa585e205f40f848b18a9213ac002830f0f520a641658855116225fc4be88a312da22b455182af1a622e9c08987b902fa01642c1835f06ba356c41a82f1111a195c48484e31ac522c6002804d101215243d487d90fba149c4ef8b6f0e1e22c44518aa491630b2c551817d1a620c3c14c82af06ba0d7c3d488550d2e32b465c8d1d0b062ba44584aa586ba0d7c3d48299059621541878971174e1ee442085830d9e20d2426c2c9166d00164d1804d109a00144f048c589b2144a133c4bb0e161cc2002c7a905321ffc3fd8267118a00141ab8307058e09cc1b888c3118222fc45188ad155e0abc5eb8d3105da1f743ed849901ce05f408f85bf0e22087e3848d1d148100163d4829913ee27e42df84db0ad62a944bf897d130623d44248905123e2d4c69585510aa62e0421780c3018227d410f800513fe27f437086811ace1ac2552c5bf192523163d482991436289450088c50b7e136c2b58357060e25f465e88ad120a28cc17581ed0aa2079451b842f0dc21ac2133c549154a25fc4be8985115a209c1338d7513a1224e520883b0d2621cc67d426791461ea414c8a1b14020d5c18382c71a4a0dc41578bd705da0bac6988267008205f44498d50954b15243d4829913be324c2e489d106ae0c1c16382730fb60dc438887091186230445188ad1a620abc5eb82ed05d60104073817d1549324e3d48c92909b33cc42689e099730b2c5ab8d31102d2136275804d0ffe1fec65c8d7312fe25f44c288a3104e21346848d7586ae33a61838ce89a131ffc4e8484d915a1ea414c8a2514020d5c18382c706e60dc41578bd705da0bac698814104ce01040be8063109a22344088d0903e135ce3d48d7306ae339c3ee4d73809a1ffc3d482e113f216fc64a48c58f5228944628a009ae30d5c3ee4cb9809a1ffc65c8985104e355c4e84cb985961fec3ff8c150f520a643ee87db093216fc2e489f9144a0c1c6ab8cb90e22230c41d88a310d62d5c1578059018d33ce4f08d71009a1ffc2a484eb0f522bac2f2ccf313a10c2e14c830b0bc935c602689e10ffe30526b7c5391ac9305e3d48c169a2f345c2ae4d6d8db2191a6b5c64f1ad3258c3584d6792c61922695c5711a55332e2f985f1022a051425c8cca9aaf0d5c1838c7699e71ea41638cf28d7712dc35d87309a5702fc2a94d1f801e103268bc1310ac933ee6568d16999b17dc23285f2874f0e9c2894cc381fa014403b4cb985320c1c63b82ed115a230262ac29918a932a637087d098ab0c3462a4c5788da205a627ca411877223c0f84b5785320c345ab4b37853234aa572c1e50d5917e665685f895bf0c443dc821305d51a5e1af835d1481013602689b8892f2b7424b840e891b1b4c0c2443186ae10c2233c7dd06ba0d7c3dd87b70be230ec188846714b510c6184814306e5083e04b85f2813310c42a8404d93460134107809913b21e7434b409993b2026416582c7058a013414c820f0f3a170c4eb856f174e25c4246851d0f361384292884913a61a04568c62113b512365d38975123e25ac557835d06be0d443d882e1091a3052434c57f189d026604c89a282d3136c02d88490aa205a4434409981322762021c8ad00850266026820f0f3a026434bc91313ad026604c88a912ee16d65d3845d8ade275a04cc69706ae0d741af8299061e2f5c69882af02fa275c2b785bf174e25c44b58975118e2abc48f85b510aa016422e80990bea2b74520881509ce33ea2dacba712ea247c4b58aaf00ae1ec41708aad0a3a262c65c8bdf1a1a16d2556cc3b0be621040768cc288bb16fc61d85f11482205c40a845d09ce15422dac5070a1211f41ed85b50036041c05d469785320c3c34b8913142615fc5d3896b11562abc17587db0fba126412285c91aad244e2b785bf174e214e58d87dc8d2f27541ab835d06be0a64187857f174e25c44b589751146231c557891f1a4234c4157805f13ae16fc26d87d90aa2212424986970752214c22e85f510df0514420886e90d3124c1d48a428e2f1884334863a8d8704746ad40438082)))) (q (q (ReplayFast.packedGroup 6 0x22ac55782f10fb21c3c397872b189e05f40b581cc9163018467848678ba2173c18787a905322e9c34c854b0af215ec1768817116629044c28af0861b33c418681c911611cd61ae835f108223ac34b829919e212f403085211a9d007e4338299003e118c27e805b1a3a031c0b882f083971cc40e58734954b1ea45d38699151716242c38cf0921715e42bd8cf0919b25ac4638550803b00744d145e9904a21b210fc1570c31051e1648b4a813b13644d5401d8f520a642fa8147013a087c51d8a0306ae0c1c163801c843f16ec17087fd13be17a429f821f0b261f2c3e78c0304660d1407f81050ac6186c35dc49b09a517a64ef87fd0b760b842f4821f8f520a642ea85d30b9a27e41ab8307058e233446188c1117e228c4568aaf17ae0abc69882ed15e21f6c0be80e7043d17a62c986190f961f3c08282330689027604e89e08a9f104c1d683e089e71ea452086970bd10b962c78506813b277c2a7853f16662cb4599854f0a7e14d42a1851d10161ea414c85d50ba6173404e82cb1332264c4ca8187154a1364598899b09e6188c59b409d8bc633bc384809d114a227c4538a71129e2abc4128861176a2bc44cc8a171416290402f8b550d76242c59780f10b1902763d482e512fe249c5da8999142e027450542e58e121ea457887db1972061c5da8bd712460b945458a8e9973266450b8a0b148232e404e894d0d7533be6778cf3114e20946818aa51335340e5528a19141a136402f8d3a8a9f202c3d482991666153a66ec6731769153e2dd89db19ba2a9433989dd0e12188c35b8bb50a9e248a679ccef19e6061c1828bd699e72a945b48a2299df2a945184cdd93ae164c59887cf0c2a11ec55e4b33901617343198d3313ad051e5998146813b003c26c805f05960a6447a885f1146212427d809d05622d5c69883c10746020c6b04147828e277a66cc6190c3e1274269414793a20b1c0a3486f92622404294886e966717d44ef8b3313c12ed60c38bb49877202c5524bbb956e13ea599c80b0f52255c4ed81870ce62a945d1862112fe249c31b86b713b9255e40589570b522cca552ccd90b522a9200ec01d11992e2617287da966f29c441f4af18f520d7438887da958f1bd45634aad8782102a552ccd91a260cf460249138c522422439c02311dd0c3614c830d1aa514461e386c91a2911ae35b8634828f1ea41ab88cd0ada1f7204fcb57001e34c43d485d50ba611ac3ed8711107629044398cb9028e12dc288809e88d71f5c67884b70e6211ac68d401d9186230445f88a3115a2abc6988bd705da007417548cd860e340a449c05f09f521c6292886f87e6215632c87730a2510c616684308bd31c4413485e890a3161418987ba8d330c4432bc6cf0f71025e48088f51a4e025c5b5462f98361b1c5c48a9a841f23d4480891f16d6083c69345f987b6191a2fac005137117a65dd87da8bcb0b340a183768b071b2c39944ed8c5a06bc32d44df875e137623883e0892f1a645d3443787e6102a219ccf308150fae25c846b0e610ea61f58cfa874f08f40e743a58b32141a185c1710cad09be45182ae800b00144ec424586be0d7442088eb0b0e162467885b50d9e09bc33b84bd0e69044e41e8895061e0a641d2404d861e1ea444f88a9155e25dc3ec8ba70f721c3c2c38589166d007624c87db02fa047c1228a410e1230ea002c9a3000a0c3c3d48299009a044c00e891313aa15fc5d3896b11562abc17687dd09321f6c08f829912d622ac175824505da25c445180331076290444a886b1ab2137c26e80c702fa354a0f3c6490c9e1a041ef401d803a30520b4c2cb16950076404801d02d21b0c4ea85bf13be0a641878ba712e2228c4b588ab12e625044a788f50fae171c1ae835f0f521a5c422886706160e9c02d8061018e0bc41d486cf04de079c39a84dd103217a442483a309ed0ea614c8ba712d622ac3d4830f06be01842e3869710ce16fc02d80c705e20d7441d887312e225d448f897312820d5c21985f902e213b442443a7856607240e1817d09ba13e42f4873713bd0c2e14c830f0b7e1ea455182af1a6234840be805b0865071e57882ae82d31ea414c82cb10aa16fc1878169174e25c44b9896b114625044558aa3055e34c41d341698f520a6416588550fae171c2c1857f0bce0ea450d401d8bca05a44288975123e1ea44b58aaf0fb225c4451835706ba0d7c0e3801d00420c2c3618aad13aa14ac21b881f10de23bc66e85f4886f1c3c4ef41c790a225d448f87a912d62abc3ec8299061e25c445188d711ea18bc4ea8871003e018415981c9038e05f40c38497086e1c6434b443791ea233426e8849086e13f224bc7a90a56125c27c84dd0d2d21c63d487d906ae0d741af87191126277a317c58510e105a642887a912d62abc3ec8299061e25c445188c711560d741af8aa3055e34c40be862f0ade05a44ea462f861e0a6445182af154a1ea43ec8299061e0d741af862f00b61c6434b8d1d1a5a2052317c35d06be1ea43174aa580c22752317ca1b0e1e18ba438c5830afe33c43878a1a90a32e9c361c57f13a917961878299059617944b888a3055e017c4ea45e58f520a64165885506ba0c3c5d387b90b0615fc2b78a1b0d721b3c678883d0e1e22543ec897f12fa228c45683a595461b0c5524113800a0c3c3d4829909d60e942f285bf0b92) (ReplayFast.packedGroup 6 0x1cae3bf8a468e1f2f0c32e46859606103a33bc6870859197e1fa83f7148518c61a08343005518be3e687cb06820d0c54f45cf8f9a1f2c324810d164516d65f285990f9e1f2c199833508fe00aa2bdc4d90a46224a2bcc4cf0855143e1d683fe89fb133c30f44f38e0a1d6a25ec2fd060608941a7424185fa0894181416b848205ac0f7448985fa0c0412b8c5e880f1dec18b82c7030e0c32201c6730c461c2431a83ef98320eee492894a86bb1e0c3118b3717690c3649388a30c6e0bc63ba82ac84eb0b942c78cc30ac225ec2b242698fde1f7c4bc8c18848b04ac0ac421f966e18d210bc6e50dc60aec15f8211821200aa0e6c4730055072e313829b109107260c08a5083871dec18e86d30f71048e3f3879d0d8e1dec31086650e1607343ed87d9024607240e1865916f22574497893108d224944b6894d15361ee439880f7043620d456e884083871f9c385879d039a1f6c0e487d90cca1884363877b039625344a5892712da2a6c31a87b70f7211a407b821b0385072e3ce87e70e1607343ec849503961f6c0e481230cca1884363877b0e62210447582110c6a29c44b987b708ca179c25e4211892a118c2e184bc839b1c2c33286210fce1e74363877b12fe25f44c08927126225b44a78a9b0c6a306c31787b70f721ccc10d816508d208ec07b8817107a226c43c8275150e062a0e5c70b0cca18843f3879d0d8e1dec0e587d912fe2604493894f12a218d20e5c1cb0e16199431087e70f3a1b1c3bd894d12962524493896d155e2a6c31a87b70f721f6c10d83c301ee07240e1c8170385072e38586650c421f9c3ce86c70ef61cc439984b7080618d44918a71155e25cc3ed87b70f7207240e180f7042e205a0e4c70b0cca1f9c3638247047a306c4968732838b1e141878575055e2adc27c41c3892a048c52041c180b20a74157417d8a0e14240868acc82e332ac54c411b8d0a005421441138c52296207cc6410c86120a072c1570175030e26d8552817f0a2c3af4043803a268a017c167042207c200fc70f07de2ec200ec01d0bea00bc4ef801f0085027e56c896a80871ea4021896b155e027a021c043061e1ea414c85e3174e1a642c385890046205c47785d50ba62904388826915e225fc4be8981126222b44a782eb048219b439b865f07e612f2021c7a90bc6010c4be809f8e161f6a021c30f0f520a644b688ad174e1ee434c886705da1b34010c0eb04d9007e4ef802f061e0a642f187d7003e14742a185350a7e010c16589931322174c55286970cee25c44b9896b11ea228c4a788ab155e09142da80211a9e1b3445840438a3a0d5c02185d3013e22a44bb8aa4813f0d741af830f0532348455182af1a6205f402d8a8b154a2bbc1dd40438f52264c50285cd0cee003c08d897112e625ac42f88a311ae253c557809e803f00bc4ef8043061e05c44b888a312d62abc4558973129e25d408982cb06ba1ea42f1898b00421b3436786b90186007c2e7869719e2223c03080e5017e03e200fc5e3022605c44b88973129e25ac4558aaf00421b3c36688a30fae174c00f830c818716ec06140218fae1ea40e58add0b9a007e1af835d108a0a6418788a30fae091434b88f50f521364424802108c6007c27e8d2d0c62016c40c402186ba0d7c42088eb061e091425e86770b6a1cd200fc021003d044e3eb835d061e1ea414c817112e225cc4b588a3129e22ac5578d2115460abc698817d00b607040e286cd0d7233c42e7811283830d741af87a915ba1a5c40a8d2d0b9a34720b8c5d31549010e4ef802f00860b2c3eb85bb061e0a644c589d50cda05c44b889731146253c2e689d705ca163c02b82b303861cdc2578c15101618520b8c5bb174e030e2b48c151016087a021c02f13be0c3c14c89d5008625c445182af00ae0b94026c5cd13ad010e3eb835d061e1ea414c85e3174e1ee434c86cd0d72010c62a80eb114a227c49988ab05e2174c34b888f03e205c40b588470a1e1982021c26d0b9e33c2018c863120d00be18787a90532178c4ef80430fba25fc4be88f5114624c44b688ad174e1ee434c82eb05da1b3435c80eb103a20f440b883510d62254476804d0aea00bc01881f11a1e00b43888241018e016c336865f09e612f4201840709f500c6451817d02e20acc2778848805f00bc01888e1018d0136075883512621ea414c85e304da19b438584ed0099010e4ef80430f5225ac04ccaaf1745010e1ae830f0f520a645d387b90d321b3435c80430af6242c41e88350e1e22543ec866d12fe25f449888ad09da07c4178804d81861534395881080871ea418787b90d721b3434c8ba700860d741af81c90b122a2c026881d107a21ac44a87a90e1e1f644c0894f12fa22b44bf8931053219b427681f105e2031c02d82b30382070c04c41c98f520a642f1826d01ea03ac336870b0fb225fc4be88a3126222b415984ed05e2313c0e181c103921ea438787d912fe2604498894f01331cdc244865e80870d741af830f0f520a64021897112d6228c45588c7155e2a8c1578d310fb22dbc0be870f1482223c0f882f101ce010440b8d1d102a15e467f809880871ea418787b90d721b345d3869906ba0a640e68cf1107220f438788950fb225fc4be88a3115a2a8c157811302fa010c40c84e70e5718ac42441cd86ba0d7c3d4829918aa03ac452889f1046)) (q (ReplayFast.packedGroup 6 0x322e3bd8c8a97071e145c14d718f5235c2699c2c71a65195e3bf8656989f1dec6b94851858e313a0e5c783039519ce3d188508a2319cc28846998f461a62447c783111d355e3f88d5696a71e145a94d2b8f5e34aa0b4c78502d1327e2558c9e96cf18a45b34e058f4638121b0c66906c12f563bd8bd494a319ac528486b8c4621aa6a6c713178d31563be8c54954b1fac552496f8f0a3532185c78312dd084e109830a9acf05d46b34e1786561f3a70ac76d0fb1384e003819917f938462bf84d91ba9383e2e183f3081621544694e0d92c60bea705c5c316dd38263f48bd09c0f1e8c1878b329c0b1dfc18787b89c07202467a4e0182ea06926ffc3310fa109de1b98379047a09da6fec9050aa1189e31381650c6d37ee5cb87da9bf315fc5e84b9397262f426fbc6770a1e10aa6fac82d002137ce310865a9be306ac0bc4d2f8a3e34ba6f7c77b0d7e188c4878637060a05ec15d4ded8f0617d2637c70918de30626f5c6db0f9537a60dd81d89bcf13842e68b4e9bcb001c06e4de38fba048428a431b8efa0c6c6f0c5890f75377e3be8587078213da67dc26b19f537761f984e311a5376e04285d50a2937661da86469bab1df46ea4dd792fe1f626eac97f12fa23d44b684f7164b1edc1da8b249ba71e8c18487b89ba305ec54d4dcf88a615726e6c66b0c522d426e5c0db0601372635f863690e702b403f44bf90e612fa476c8ed097d36de3638db70c69371e4998981122d371626c82389b870c14155486b8f0219c44354dc18cd62d8a6dfc0db0ac936f63be8c010afe36ee4a5896d175536e65be87da8edf0f143bd89590c6a1dbc6dbca7112e61eda6dac76f0fb136ce05d80b9009e024a6d8c0730a0d36be215850f085936b637183d30d5612a41d94dab8612273a6d4c33105f5137651f84dc9b4f261441383709b4b002403c4da384061ac26cdc2bf057604246cd4da18576367e196832f0055367615f82bb0c921934084847f1b3708cc0154d979b2e15742b0845101b200ec6ccc20105f6097c3564d979b2e08046cc855b08a20bf409b803a9b331aac2b284ab14fd365e180855b0d61254617e8303021a089401544e3954223f442a85130a321c643b984e309ca254242acaa111fa21526cac2d505ae005a6c9c29d14a536462a38d8f802e109a6c6c2d31a1a26e45bbc52316ed362e464898296a314a411c486b8d6e2d42274c481021a00aa273c4e709d1124e48287810f4e154406187dd0926047402080e7049620ec4228a4110d6206431280c5053e24226c4cb5f0b52301457983330f992d7e3e787cb066a2bca45cca4d06861f3a299c50b0c8a0b02178c92711460bc431d44b1899e14cc30a448d8ef61b445af43618ef612320a4c80906c20e5c0a4802a86c320241458394847f0c3c18e8361117220d2077c4b50be217cc25880ef14b5045e3ed8499022e08fc5204d87899e203430f49458046251436a4d8580da01d406f48e191c21582479c51f0f0a01840a088f316d5239621e88e510d5354e25c857d1aa905060a085810be5353e084807685e31d9c1784cfb84e2296a1cfc39f19f5236602f81431aa6353c05088d9105a004a6c1c30505653606086810105fd35fe23f83e09afb1e9c2e687d89af711c422a4d7984560a4a6bbc0ff01b935d61a08c069ae71b1c54d4d67844608126b1c2d30739358608183989abf040406f4d5b857a0b0416a81a49ab317541ad87e09aab170c2f841c9878e0efc0e4449582b2186a0c2c517092a145208cca9b030a355204dc0850a2a046404d4d5582fe294a578c4d909f6061c6a983bf05620aac3ba829d15e218dc40c821d1071354e0c0829b05612a7e02f8a9e9aa31a243cd4abb8e7a186a54fc7830cea0f1455d8a9e9a9f0c540c482aa9a7719a41f983c51a3d34ce183829912b5017618f805d0555174e2e98b009a6313846984a9f830e2a7c3ba8a9c9a63173428a4d2d8286026a692c7050d5934861ac8d1d86b6296a68dc7a70b9a1f72684c57f16e1340e2ae8cff89561aaa08bc11702321f72679c77f04e60c5c6104cb98f461ee2123c247197133be0b68165055932e611d8370996b0cc41604c598ad21852489c79f12251e863be85750f421eea62ac4db0aea13e2627c31503060ab25f1c7f70afe2e9a5ddc315055d2ede12f836a976b0c5c3f583709763060c6b04baf8e122f1a5b6c12701252d561df881891f3017c29188f916a9104602f878508212d2e4048b378d0e1e6a54fc1870cea2a7a599c77f038e1ee232bc31d0cad2cbe2df87a70fba154c1a880bd05f903962a180e4916b0afc1bd82c088770e8421d41c589b6071240ec5c51aa90c8640e88b506410d76339835c965b0b6c05841c580be0712581c25305210d7e3d4835f18b11196231846516e103b6578837301e203b45b54af181ee03cc5b54add8d6a2db200fc5d3003d1aee14082608a83055c30c861b0a821aea55bc7a9176d2a963ce8bbc8823061c20882b0953f0f143c28a9d05621dcc5dd4a8b8f3a1c2c6104a598c361e4c30b4a5187e62e42523c4d9169e2e945c04a438a3e050c5aa895d91e617ca4a8c65d010a341a496c3c7077e294a485c84712d523ae3148bc491c3128c2b248b382560572455c7f10b8632d2449c23117c5223e0c48bae90cf1b94371802a90470b5c39ac07305791cbe01380250e01) (q (ReplayFast.packedGroup 6 0x37fc4f08c7f1dce1e743ee8eeb92fe249c31c89da9dd300e47714ee78fce1fa45164ee5924e18d44ed4ee3837205e2770c7eb14013b7e6d185b309593b7657c86349db7170c5144ed98afe28a276bc7f50fe627ea76ac77b0efa285a769ced11326149c50a4ed18a3e148c4cb4c0193a6277c4ee8c0113b13b3e069810906013b3624086aa9d9700ac2258ca09d931ab436e8c631caf367c72b412d84b60daa029c12d00a6024a763c3f309b2102c46d886c9d8b009c014834c9d8711dc23e861e9d830d0437987cc9d7f23845f085649d7b16646a187cb0dc22b1c07f81091d7723842b28be10a153ae63af8759049a088433f828e89bb328463184dc9d6f00ac1b98a5c962f133c58b4eb58e421adc1f74eb3906a21940624eb189a6187a757c2510ebd2a26255813715113ab63b08759045a0a3a755c87710713aa62298e6c9a6b222417685691a693a9e00b842a852707840ef822905253a9601583dd0a093a8e11482909d4314dc73b850681f30afc15e8a4901f20dca72ec01b017135d60d08d9b0c9d315e2ec8e5c988b13645bd4bb589021ffc5da8399020e00ac5dec22705f52ed6240822d0056040417e4aad85b20e541cb828718892a662328aac94bb01bc15e47538ea61d1c11a437386722a6208bc5610aba034c52e40f1862e1fac3ce88c312e225fc5da8373150e2ef410c811701e2315a570c37115c20ab2630c33318c1091630f82450c291eae3d687ab13d12c1e5a38b071ae917b63fb85ec9aeb1f346ba87ca9d3f0cec15d87cd15f608c424086fc8bcb1fe42f24bbf8e262efc5b045e584e6179274ec19105753a6e3e78b070f952b2618587830c422b22212c017084907fe0ff803a8ea31d4430c4e99860204bc06f432986520c9c0154e978666301a6c4c8011b113a560fb82fa9d271dec3bf89c69d2312ac01d4e8f8e3a1c7c01d487f8a922f4c43f4321843a0c826afc30105f604bc6af4e8d85f60bf40fd8e8b81a600aa744c59b0b2e00aa2dec4e10b7a2d3a743c1050e6937263118dc89d0b08bc0d441c185920702741c6310f9a3a0611882c080b31dfc02c82ae9cff301c37f4c098ece1d94385866b181139f63bf80429cf7186430e847909a539e652686ac95771cec55d4df98efa1fa46fc4c1f983e1cc2046c1011771013e027808c98cb04dc6324e778b4216940154e758a4a2d3a739c7e116fa37ca738c5970ac939be3ce87a7144d39ae3ce8a3a9ccf22e473586e10f92293437481010216399c18082031ab5399e73389ce9cdb1ac43558259040939ae73387cd0662273a2c1c2710b0539a612b82049ccf1ebc45c89d71cc716742cf86311a2522e645c87ca9cc31ffc6a04e1185b235444e5870b1cc226fc346879b0fca202c3ff8e63138a27343ce8123138e224c4e0851f1c21224e1ed8d650c8e193463d88929cc335444e583f30e1619ac730865905b235444e5870b125e24cc49289811cc61e6c34189c7024627346da89c51876272443589c10b46399628287cb0f9e11fc55e4db59266260449a88970e1614943f685c31b6a2d3a731c80b0ffe271448b89cc9cc30b646a889cb0eda1dcc31089c70d061e6c3f2880b138a149472fc5c31765354616c88091aa13976225802b0b2a03342b04bb9825a2ee23a6c6190e9a185a72cc1371cb1396e2ba8bd09cb304bc2b04e5781a60c0266ec71313911a2e3458cdc9cab00546d94e53826e38fa728c0150849393e145839c9c9b04cc02a4d558d6a12bc3ac40f38afe170c4a3851f09b21e744bf897d130623d4480896d123e2dc45b5851317a21eec6aa83c701e60fdc36984be97271d843ad84af0d6a2e4c2f84df79bee392e0eb80169c93134c30a4e478eb608841474e45812e17ca721c5451b2138c655b8b1b1ba5146e1e28e3083e31e7c5ca8bd482df05bc0f841218baa1f74090851a9c830fcc3898b789c7f175c01d4e3d9ba638ee58d8d708f670f1429084d90c422d3c3d988fe9c730f1429084d90c420fcc33387b311fe24bc5a787d50cb11ece4928ab30c6a1ecc27b4e378d0e133c29f8b4b0c2a0b6c16c80170cee10ac1d68b389c6b0f14719c3f31c63199c5bc4e2f89b214844ac4e2d8d0e14fc2114e2b8a3e16f42f84e2992161eda713c9ed030e26925efcbdf1345389616389a29c4700942dc4bb980a60372338c671078a14ac5dc4e218cce19945074e1f93ce017c4c64e1b8c42386a70ec621179d386e32c86690cca26d2434c869142a15d450f4e1991ae102a705c49b08de13526e6c3490ace1574080847d0b712576296814312ba2d4a696c05f059234b20afc15d02be040c00a80b69b6f080457e4dad82120d3a219c51f09b219941f983c5097610cc5a74cdd802a078266bc25d007532f63b98cd6847f0c5c11f476f8cce1dba00ec1bd0039313e3c18cbc88230b2c20844038d6e100a455c36f115500161518004911f1fb470547238cca313a360c6c1111d1c863c18cdc8b671c8401c87228b5f16bc01385b299af1d9c66b423f863e08fa3b7c6210edd32f63d48cbc8ceb1dec6db44118cea1042679c7f519e5290e3c28a4295171f9c54544038fde100a04bc523012d010e151804295bf1e8c56f42658f0a0992676c7a519d935ce3838dcc888311046d64d3b8a4634ea0e2c299038923e63c288f8861b1e0c18644318fe210c2426c7851099) (ReplayFast.packedGroup 6 0x36c7bc855d0b760bd43e880d305f239641a883b506d6094400683cd07a200ac11a817b1dda198c7bd89e11e321fac4bf8f6c9ef71f744bf8f1913c13de61d7800c9eef100c72c8f6986da3da47bb85350a0e3cb475f4f779cb23dd61b680390bbd3dce2fa8bdb9d262f6a713ce271375390635f8e409ee30fcc5bc4f6f80da00327b6c7e31ed71c4c4ff4f359e6a35c27b4c03917c215727abc713147131fe63f8eef1eae276c3bd86351ed2248c4fa8f6b13fd3da663f8eef0ef618d44918a71154225cc7ac8dd317f629444f24f5798fe28dc4f88a33140237243bd8f568fa7105c23b84d088070d2479984030fa61f2c3ff836a9eb713645e247d388060d2479983510fa63d6c2dd8f39076a198c7a18e3f1dcd3d6e1a4855c8fa701dc3e984031dda3ce41a48f331ea20d441da86630d0e1a241f3803b005215742eb84ab034a16ec3c3875f051e212c4f08f1512fe1f743f48f5b1429100e3e9834906a2097c1b182510aca157417a87d11ea20ed43318f690d0e1a342014f699e7216ec7b48ee10cc61a3c7778eed1ea61f7431c897f02f6249c78c846a9ed72a845284f698f0e1d7a3e9c7d306923ccc1b64f6787e631127adc7e914121ecc51447d39ea20d2401c80350aca15745a1841b1eb60d9c2ef88050fa60df61be861e9ecb1ea43d289ee9eb70d242b2855d0b760d441da86631e723d6c7a18f639ebe27827b0c4d906b93d7e3f389de9e5b01447964f5d9476280c3fc8a2e993b32744f987ad14713d6e01a868716853b9e7738a3b0fda28ba235ca35147211ac51d4f5998fe1ee27abc8211ba52d0e1f183e700122d0a7a8c41708ee0f9a7a5c4770ebd37c601380290695104e20983ad07c501de03b8e5900763d2c7a88f3d1be13d463218f469be33d2c03b8df11cb200ec75f82f50fa22f842ae85bb01a60d8c128825704be002c1a883b51ea23d4c3f28f4d1dc33b8451d87ef14053d4e7778eed0cc63d4c3448f57146a28e451d89cd0fba1adc3c18edc9eaf31fc74987dd12fe25f4493896d0c6a1ee47aac9fd062e271a7a9ceed13c21f744ed897f124e3c427a8c00b0f0e3d3474e868f07ae00ac0ca82349e9b1a1c3af847707c13d2e03b8e590076095c5718f4b0c8605e276bced713bd3d2e79e80351be23d2c20d8f4c97b72f6c4e64f4f82aa00aa7a6c0071d7e3cb42834f4b806a002c00383e1004e037475f4f498f0618ea79ac56d08613cc663f8f35146937263bd8dc89be301dc0058f311be2190c7a3803b01b204dc2af8be10896080c1ef86ad0cfa1c927a3c25b1e8b07f40bc4df19e6201dc0058351076a198c1f2834907c600a46d1855d026e00ec57181fd06c61a3434384031bfe37c2201c5bb1e723d0c7708a35147226dc51d840314053b863f38ee09e873bb477789db0fba25fc493863518fe3cd651c86b714753c9677789db0c763cd44918f2514713cd631d8923155e048c6a68a369e633cd43408f309e831e743d489f29e7f1f743ed870b1e013cf612f82570d593cc600583e50692009c7984f3b901a1d7a79cced5146a1e0450e4f37934617944c54f3580160f7c01384711e633cc4799c137025e157a798c00701ba1592795c0371e5537b679889f3146a37b44e64f319d2617d4797c9ed024627c2796c0fd01b901de01b80771e5700e41b64f298cc619ec3418eff1dce3c9c3bf85f513ca27bc4f589f107e636d45b34f27938a272c4df8db51e3d3c965578d4c9e471fa44e24f21977e28e2582c29916093c7e4e48a51137d3c7605b80b9020601f278dc9f11402272c516884d13393c5e26c8a1a9db318a450c4cd589b2279a33fced9142d01de01c807711c20be466a86430cfe3b8a66ac8e105ea1f4403b800b06a20ed4331868707c211c46d1855d0b76175c78b817b1dda278466a8f199dde249c4988f0f0ef618ea78bc55d0bae16ec6d186890d0e238417a87d106a2198c789884b13c21e7478a8cd592fe1f743f187e919a93c5649389311e223c3a789c039006e0daa788ceef1d263c32787ca3114160fcc5b34f0d8c76322c4e4818713653bb63ce87a514713bae3898a3080ef00e447082f900ee3b7e321841d8d063b8a03bcedf11c20bd43e880d305f2001c1da866300ee16ec25185d71b463c3420d841d0d1a0f5c283802b1dda05ec4f089df18fe1e743f38eeb17453c36331868f1dfe3c2c74ec2d51d393bfe5088eff14753c2e7778c7f0f3a15043f38ba312fe249c4988e930c6a28c4784ca51141518e616a82ba8a8331fc51b8a331dea1c4c3bd8b7880ef3b7c47082f50fa2034c17c8039006e002c00383b50cc61574217844308a20f84015841b083a1a342838eed02f6065403b878706d627842a08f0713be3bbc63f879d0fce2e8c4bf897d124e24f431c8c8f14613c1e7808f031e0b170c5174f0382463b6a780c5c314593bb601c8037046a0a541c08387109636cc03b4edf8072002c76f86810c861a0c1ef84711dd93bfe51c8a2f1b6a2942475ca371dea1c4c4754efd977e28da77ccee71df13bee5088a3b147235cc4cf4ef986a21e743ee8ef79302253c6004ef587e6283a776c56505f23b8a76fc00b076a198c1f2834907c600a423b84130d1a3bb476f4ef3947628e451a8a1d145e1adc3c086351de32be44474eef8c4218a45184eed8bae16ec6d183510aca0be4774817b0356))))) (q (q (q (ReplayFast.packedGroup 6 0x214c01d836b187e0c9c2dc8eed0bae159c25682f9095e08d41318f631e861f6c5be8f529e871c2c7a14f538fb626044a78737141e2e3c51b4f438e2628da5c0cf1f17423e9a429c56906a20d8c7e3830505ea367c19985671f1a3bb477085bb13c2214c3dd4b2d803600242b48351127600ac77680d30216041c2ca85671f4a3b9c2dd8f8d0fba25fc4be88f512da27644f08fa717ee2e040498b2d1f352e064c1891f13ee277c5c089f48ea70dfc7e68e9116420eb41d7800b001201dc23e8569076a3d0c2c7859b0a06166474483cd0ea6135c7a9803b06d60c9c2d98f7b09593d4e7768ee71e620d44331868f1ea6066c5ed8f771dfd3d4e1b183511f4a3f1c7a982f50b76159a3a9c37f1f9a01dc7a18e890a06163c7488b2100161a247d5836b064e1d4c0d38fcb85a60af23a9c0771e863a241bf8fcd1d222c841d783ad0b1e3eac1b583270b32166c00580091ef61d4a7d5c7871f553d0e1bf8fcd1d222c841d683af00ee11f41da83e71ea21a1c3318f43004a16cc2b483511f9e3ce42dc8fcb1dc20d8c01d8fd18bae12b27e5ceed1e623f2a7e7c3330f0e1f327a1c351127600ac79c80d30b2a159c77385bb1e853f361bf807708fa3f247e68fd10c863f3c0f34fd19f9a01dc23e8fc906fe0f947e7cf751d113f3603b847d1f920d447e686430d02079c2c785991dda3b9c77f8ef71e7d3f3603b847d1f920dfc2b483b50cc60f942c785030b323f346cf878f05793f367738f3106a22f6c7768fcb9eee27827e4c67b0d0e0f827e3c25704a208d27e2c6b914011d4e2b382f905ea08d43aa87529d230ebc3588f3d147e0be42b381371d213f0e31a8a71124a25cc4a5873314762f5451b4fbd83f61ac23a9c753046a3abc3a28fb9895a00ea7dac36b164304dc5904fab80721f4c7574f759e7a07ec35686b108a21c9245ac13300750e164ee86b913bd0dfe03b847d06a20dfc32183851e7a3dd433d86830d02079c2c785030b323b9c1b388b5139e17d47d0877f1f713e864e58fb5137d3dd60058fa11ee93e7e2aa86ab09561c927bac00908a63e7a1c2c37f0c8601dc23e856906a20ed47de8137070a0f3c1ea867b0d063dd42eb85950b2600ec015825704a208d47d5837306cd2cd63ff8b349f833f0451687ef13f53f063f687f114013efe2ca802a9f7b01dc1c28009075e3e7a7d5cf631f1a3e247dd8fab0a42279402189be9f77279c02189c09f572dc447888f5155e25c47d58d4d13dd3ee65088fb514753ede5028a1b1f6b0fcc6044fab974e3e9e4e58bab13913ca62908b7087b7042c08682c0870b0dfc3218077070a163c1ed85030b320d9c45a8f289e3f3c7c4e54fa3947228445288a3a870b0dfc321807708fa079a1c1c383070a1872201c17900190dfe1bf80771f461554201813706d93e8e1bf80771f4e3eac2818e89079a3ed401b8035026604bc7d18d291f613ed679e836c9f670c3c18489bc9f6301540064fad93da22244fe437f80ee0dfc2c78f751f593abe12f8eae9f5b01dc1bf8e890b32140c2c7847d0ad20d441da86631f620f34343868d1dce3eb41b382d306e62bb4161819500193eb65ed8fac9f6301dc7d3c47d09be3e9c1f04faf9f5e28bc3f88a029f5f1fac3f489fa9f5b32742fa89ef13da27cc35f8f76817f202405f4ded9dce37b2772cf31193a3b5c3db8ee512e12a267988a88964300dc0978be10acd0dfe03b8349167200241bf8b210b26159c7bac1371ee92c8603b847d07ce0ed47d685bb193a3ce42b483510cc61a1c7778faf14762c842354faf9e62327479c83511ebe3dda7d6c0771f570d2459c8fa780123e7e1bf85669eef3bbc3db897112d6249c55786351dd61f6a544c92512da1edc235437f820204bc06e407780ee0dfc7cf8f771e7a2a241ea8e591f5a3ea2544cf770d023e9c1bf8f8715113e966cf82c09eef3e9472c8f9f1f4e3ddc7b4837f00ee3eac1e6800c9f5b3da40064fab89be2a227d4ca7500193e9e03b837f1f3e29d46e7800c9f4b0dfc1a4855d15132a243554fa38d0e1c927d0c137193e00ea77ccf871df20f7a7cfcf771cb20db27c2c55d0ac2137c796841b0a0d3dde79e837e86fb202c1be4ef9805239b2201c25f0d550dfe03b84030c863ddc1bf8f851df21f44195836a9f3b036c0064ef980ee100c321837f1f0a3ddc33d868100763e442eb85bb1df23bfa7cdc9d51da634227cccb7d1a993e4653a8f790ab93e1601c825704a22f846df8565001a0bd406983d31f093da601d84a31b7d0dfe1b38f690f960dfc3e84f699eee3da47c84f978a6a3ca268fca0d1366347c4cd4f9186ce3ddc201864306da00e45f0867b0d063e442b24f959ec63e2a6decf8d1dce17d46de89f298033b9c3ee8981129e30044f04f938f7615fc50c8c5114353e4679688b51ec63e3e7c58f8d9f1a28743c289cc9f1b1dfc3be89c09f1726e402189ce9f1327cc02189cc9f0f11c41d783de9f0b08d40154f83909a267a7c0c06900a9347e1f98d1e9eff2df45b34f7d93ea29445004f77806e2f847994dbd9eee39f44f389ef13ca27c46de89ea9eef272c4df89c5139236f44e04f199a9a27fa201c077080639647bb8ebf01b60bd406987d11ef2157478c83631c7e3dee2dd83b50cc6177c00684ab093a0f341e8802b0f0e02fc77f868f1e163db60cd86389e33100c7bb80771d7e) (ReplayFast.packedGroup 6 0x212c6df8dff207a159417b904308053ede7a18eed1f6e1f6c3be897f12623e8a821c9d50efa2782201d043035a100a821c6631dda3b845d0cba113b9044e4988112a08325fc4988b609743277c4f081131742314281fc70913bd3d167a2803aa07b368c0064f798d563fcc3924f0b88e20d246cf864305f60bf47d280db147a07dc7bc40f981f203344299002882f17d4805900d13da26944dd89e30e123ad207cc0f9019a3c2c20b5037a06a27822eec0390bb93c2e34384df1e163f2281ac7e913b140c67d784311fb72d943898fd2882f03e4066841709be0f84785c47d1fb53c0e77f85411e063c2a7edc78d1bdb3f7428344178d1a105c0668ded01f23f6c2818ff79d1214063c78501045e0af27edc41b01f2141c7ed9038886327844bf8985124e209c2188c8b13b53f6e07c83d70836141c03a802b00da105c0668fdb001a321c694441781f214d417280cd0ea6105c3438ff6882f03e429a82e5019a1d4c20b8ff789be3f7220bc68d082e3fbe7b19034882f03e41eb853505ca01dc03a802b082e0b4c1b9880b072a08a415d441781f214d41728075019a1d4c6d884171f2b1e1c1224ee58fb225fc4f0892713b61dec31a40f981f203341f1868d0d0e3ce47ca40f9819a0f8c346868707ca2ce433180f9076a0d2477282d31dce3fbc7ee82bc9fdf3d0479c83051df63cc44f087b91e4b25c44938faa9dcb00a46f88ee71e7240c40bd81a502ea1ac477789e11e4a3b9460a900881f303341f1868d0d0e106c1f2802706923d4459c80771fde1a34169880b1f5a3f742b280f9000e32327f7cb3906920f9401480271be20a5c81881a502ea05cc00386b11fee3fbc2d985d704c200ea066c0cd206e1e1c75e503b93be268c67489d0a06f03343408b3d20071e1c3e54ef9939e3d0c60b8ef792fe10de46b893113b210dc5b38ef511ae3fea066c6431df2033428185011ded3e5e2fa89ce9def19ec2c78ee70d0640d273ecee71ded14063c782be819b3be41ee86810d0619ec3318501206e03347cb90390a0d21be7739034819b033428e8535139e3b9c2fa87650ed221bc5178a111cbe28ea437c5f50ed21d9473e89bf1396397c4e240cd8a0e3d8c68180cd0ac216ec43789cf13be17d43b28769200628bc7f08a10a007273c2fa87690eca277c3bf89bf138a3f862928bb290df340c06685610b76134c40590030c3e055c01d8fe10e0a27843ce886f0fb140de28086830cf640da81ccfdd1d7e2f8401b8f2c9f2f1a047cb486f92fe40144f2886f131940de77090359372273c73e89e08a033be41ee86430a0240ce16983730575140677c867b0a023bec68b90329df73fcc6818b9a8a03190c33d86811df20f7477d8be1006e128c24d90350a021e6415f50359dc2141c6d8807502b2185c77bceff1e863bdc5b250339d7e3cb43c685069df71144269878d0f0e1e3c2838db1057601d4066834b048a15841128c870d593be6340867b0c86079c59e8ef9004e1a047c38b3d0d06006c33d86430cc640cc81a8f8d1fba15742b2878d0f1e16ec5dc80b71f16278477d87e71e2d3bee77d89d50fce283c29088eaa06b1a047c3864305a63f7415f50338d0619ec7708df11f1e40c67ee82c0a05f1dfc4dc502d89b2147c4944f5d92961cca76bced71eb940ae4f0902993aa15fc4ec5027947615fc516502585820aec16b80789c7738ec44450238f3a1eea810c88916362ada80fc79d0f763ecc4dd8aa513c540763dd8fb313d626ec5fb89e2a03732747d18bfb8f761edc5fd86b913e2222450050198f5235c469b87d89ea727ac7a989fa886327bc51c8a2b13fe26cc218899aa02f1d541cd50158a6e36c2809ca391456342450c50118fba1c4c596500f8d721cca806c9f10086272a805c9ef00862722804c9f313d615fc4f34eb99d721ab25b2cb65156e27cc803c91713d5401673e89b89feb01c47504d0388a2340a67ec27d046907fe0ff8cfc99ff114467f40cd819a3cb277ccf8707be3be435586b11fe6009c0038ff5006e1c92801d0010bb203342b0500188a2175c2ae4cfd8d5a335c2014437941a33f421b42198e6e08643984fff862e278a7fdc9d313b212ec7fd484381fe210a7fecb4f13a53fee21b89d29ff3285473a8a049ac304246b04eab9fe600ea0c5ceab03153fde2ec8fee9feb03740ff84ab0ac53f8e50b8fe314393f867f9844b1fb21ab40fa8fe09fe71aac12c86b09fe328744e68acb133d033601a872501993f6e2ae84510a0e3e147ed80350e49035e06b800c8d8f1b1c7024fef8ac6185c09280dc9fdb066c15d4feb93b63fa609189de9fcf048c5004af995f23eaa7f2ce0513893f8e0918a1a9f9b18d433f437f86fe3afc7e685069c7f176471f4fd983fe1ab2066c0cd01ae3f640154b6593f63d045b24fe180563f7e035800c9fbb15747e685649fb7158451e80511fb334a40064fd7969e28427eacbeb13713f4e5158b2d15d53f360988f2c96db2df43f14aed81762bb45b680b69f5b106c20b86149f57276c4ee8ca719113e6e4f6835713f93dee26f83e108fa15727bbc9f306ae280a7a9c713156d2cb64f7835713fd2c860c389cc90a7166459c47538b1e2ce21bfc55d1f0a00dc5f042f99f5a1eec5ea8bfa80ef0ed4331835100ee11f41bf8fcd075e0eb47488b210ea6190c1e783d50cf61a0c2d98b2d004a)) (q (ReplayFast.packedGroup 6 0x1dec4938db11e1931a6343867b101231a4808c3e7004e32342b24e8b93de41244f64c699bda1e642b28ba190863232590cb2116db1fec3e54b219642107481b4b218cf61a1c59083e7005202641d78d17083a2db434485df00721e1c5d04b6d883a1a1c33d8099075e05f4590868900160f9c01481a5076a198c4258eed0b76278467c8f391dde3c544bf87d91dd63c3449588250e26404a590c099075e159406983d10056345c0be841d00ee0ed45908faf0d121a1c33d85bb0cc6177c7d48d9f0f0e0bec1108b94964300ac404832905161e3c1ca441d900e1f2c04c841d16412d0e51c8a111eee1c4c5b68b8e96430ebc2ec86870cf62c845a18564964314d46f6441d81320ebc2ec85d700763fcc03b86890d0e19ec2dd800b076a198c2b280d3164231a420e83e7005206947458f391dde3eb477eca3914223bf450e4fad8fd627f44fb87b313e93a2e3038eed100e16ec142815710961d7c3828f391dde27847d6877720223c34745892311fa4104823c5210a462642820c7771ff940465058b5113313eb679c8eef1f5a40447868923108e1364745ce8b143140465058a170a5e26627d6cf391dde3d9c78689231256211c46d8d1f09b23a2a7b3ca0b1ece285a20ec807083a0f447908f5b93c23d2e3f589d09baf38e44fa4b21813217642eb803b100e0ebc2b280d3083a01dc7f9867b0d121a1c2dd800b076a198c63486071bae3ce41f38029034a2c840ac8f4b05ae0bec524830500ae276c4ea8f5b0a4228348248a109eb7136427d8f5991e223f47fe4f4b869e0bea590cf391dda3bbc403828510961d7c38287d912fe249c4988f151e1e2c8431d4dd79dda201c1da83d1005609fc0f9875f0e0a3c840ac901513c23c546eb4f2186520bea634c3af0aca034c2ec85d70076201c33d8c691ea21e3430f4c69900e1a24005853507a2187c01581b70eaa1d0c63447518ea2185a77ec7131dbd3bde80887d89dbf0fcc2908f5a9d5727040c389aa99fb07cc67e4e8b943a39045024d0389b22d3a0e9c1f303a608d25d0c03b051e2e5220ec24d08392e5624e84ab0ebd10760f982591e9600aa0ffc931161505f668b8d031d55026607c80990fca1f2c0be8a750aba3a2c2388fc91dce07fc7d68f9117c2137c0fb80391dbd07fe07c84711f9201dc770800d064e30a20bec0990fca1f2c7b180f9080602643f287cb02fa34446df800d0aca034c68b80770cf61a247e4802908ee06ac20e82fb069e07fc5ca441d83fa00ec0ffc5d7206d026607c81ff01322e842ae85611f223a2c5f082f7045e00e420e8f7b0d1a3b8a5d0d00317413bce3d289dc9dd3282c5198f0f1b6a28a2616ca0d145628dc7a18db516152e8607c809903fe34442b28403060a413c17b85bb076a198c6168ba108d72f6c7768eef1e861f644bf897d124e25b47ac846a97433bb42dd83050cc6190c0bc81ad1dd23bcc3bf8ba09de73bb47904ee9977e272274aceed1dfa2e8c82089dc985b07fc07c84030132413c688856505ee034c68b867b0d123f240148477069e06ac7748b959012411a04cc1ff01f2100c03b87d101323e4474a8e8a813334442b280d31a2e16ec1da86631dda412c82782fb03ee07f4015803b0bae3bdc5ed8f311e063bbc34683d71de62e543db867f185a3c3404c89229def00ac77683b50cc61a041ee8cf91e863bdc3ec504f9a22409a825c5bb076a198c33d86870d123ea64f08eed1e2a25fc3ec8f958e2627720ffc0f91f523e5453a855d0ac2045c06c822f08a207fc0064f959f5203e403b8f9502fa0cd4199802b08e2409a0becfa900ee03e47ca902702fa01dc07c840308e2156c1a484df0652106c2838109097905f603b80f908061a047ae8f8708e2156c181832903f61e3425e810902f93ea607c807718523ea403b80f91852409c2ad82fca04f36fc0064f959b46156c2094f5d8aca0bdc3584f4d9e861f62745c55d0ac211c47454f0b81b20c0a619cb6f0e1230ca772c1f702f1397e4ef872113452e567a18b94970f3e347d18b871fe132965068a371cbe28aa0e9c1d304c12c8659089b6985b409c50d4c25862e3142209c2030605100e07c80770806104c23e85031d121f066cf8c2d1f49104e3c684030a0e01b400683b501f2100c6ff84131e1636c403b85070f823dec2dd84df1b463b9403a8ca507c200a468b85df007212ac6124ddd941a266c4d98ddd1a3d309634487870f1e3d34612828e9dcb3bb477786631e623b9c7a18ee48f8301b403a87c09e17100c29a82e500da01d403b901501f2104c3e084df07c23dec68b84770bae003401d81fd05f60c947ca47c187ae367c0158e950019104e32183dd0f1e3682201c40316721a0459e40ad858202b415d440381f201dc7858dbf1bfe0ed4331840307ca0f8c7a884131e72009c01486870d1a412c0068da3209e0c141928eef1e623ce476b8f5d0c6a29c4492897312961f044db8a3b1472280c3838c18a09f0bec0ba90248f83243c3e0904d93b215fc50c4f5d9dae3bbc7988f39146a28cc4d889fd146219fc3cf870704e62a247ae504b9b7e37fc822800d1b463bbc77685b31fa200ec0fe82fb060a0c9414b8ee11e8609840d6865b13c224bc4b68f58a093322c410890ea08f00ec7a28ca3049e1d7a822c0d90bb2157a201c0f900ee3c2c6df86430cf6079c0139025060a) (q (ReplayFast.packedGroup 6 0x1dc1da86830d02079c7c38009075a159c08080d900563ef42a0843106661e1c6a144318202002403e85b30056006c2b486630b72014c7c6846b065210c401d84ad095e182c30780b31a2a277c13186750fce1f4c7a187368fa725344a588d712da2eac5068a190a42347a2a0cd9f204911ae2d9800b036e00242b4807d1f1a1504256803b03e6098413189e11dc23bb45c084d712e224c467e831713be3d0c2358c208a833e3400d8569095e182c30780b313be150433aca1d208e2e1a2a0cee11dda135c4b9894f1e8611ac39844d78f761edc7d38403062e3f12201c9c9154a27fa089c4c71fa103e60d380990226163c3e98dbd0b32166c2b483b50cc6100c07c8009075e0f342b380dd006e3de47778eed1dfe150433a8ee88807026423e81130b1e1f4c6de85991d12140c2b48077076a198c3e08bdb172a3bbc7768a8912fa3c1c7a641138132163c3e98dbd0b323a240d3847d0ad201dc33186430d020f5426b80f908061d042d98eed0482036c2ac80d907f63bfc7938bb9095a1dfc00681f31e8a0bec0d683051d2a1eec7808971022627725dcc5b307f63ee23e9c1a7013211f433d8fc900121a1c344801b09be163c2cc8e890a06166c27f856900ee0ed433185671d163bb47868bb901ba00dc01a81250fa61c9c05980bf20613c367868faf0f82276c4f08f151f5225c42e18bd514553c36404828b06520e641ca82db18453a2e33d868709be069c2b3809908fa1a247e4858f0b323a24281856900ee28fc52a8ff31f7a1c1438e8745044a088c01d81251a2a0b047454f038c422c2a745cfaf17b63c343ce901d16362d925cace890e833ef42ac8240834f026423e8b951aee069c03b8dbd1d160f9c1f2868d0e813a2e0d3809908fa2e546bb8dbd00ee190c341874103cd36f677384371f811d0600587e50aaa164c2ca85d70bfe38fc770802b1ef216cc3a04d778cf61a1c1f34b958132163c2cc8e89034e1f942aa80771f5e3b9c2ee828b172a1f4c2ef80bf02561c9c1cc8c8d844a1ac25a1ca1b13961e14806440786520bfa1e8c9e513d6291c4f341a7834e02642ab847d0ad201dc1da866307a224ec2c9859916861774005840707ce1a347cf8241041610dc14a8c01882e18c411a817b13b23bbc4ed902d13a9105e20b8b3197d227043c089c6886f1ffc598440781320f442cc81a70b761a0433185930bba3e7c67c83b513be10dc4bf8f4d16de1db461643d1834e02642dd847d080e30042ee8c8d07ca3e7c1e84d1587321e541c94c8d980202647448b43079a101c0d385bb0ad2198c6438c8d1dde3bfc6168f4303e23ba25a1c0990aae01dc5a14c8d8132155451f86af03f603e2600c407034e02642aa85bb0ad20ed4331858f1c7e3ce47f98eef1dda3d34544897c880f069c04c85550b7611f43408407190e1aac60083d107bd300604c855700ee0f547448b43848203e2203c6810d06069c04c85550b7611f42b480770b1e16542eb85d90bfa17fc1ef802b1ef200ec0058eed0b663d344bf897d126225b47d184070e82406c57cc77d13a91d0613e8399036e089413044078d0634520d3c0990cf611f434383e70b1e166474485031f92002c34485570b7601dc1da86630bba101c4a8820b0a022d0c0d38bdb0bea0a2c11a8f0d060a3a2a203c0990cf611f434383e70b1e16647448fc90aaa16ec2b480770cc628fc52a8cff0e821c143a281fb044a177c095839916ca25fc480893113a621c45178a290ef628bc4f58e3b13f5074e2038970813302641d7900303a6157220ec53d1b610dfe29a8750858730644db41d383a610742dd8099075e05f403b83b50cc60dfc1618ee718023ce457c4c7f80f2292257ccc9d13c22be47a64c018c860f3c1e98c7f206632744e78c15180131fe3418dbc85870b0c8084c699dde404a161c2c3075e002c00483cf07a600e4269868318d216cc2b28c8d004a082414b81b704c131a62b2880b191a2e8407d87990c3d0dfe16180350072177c1ea853506fd0b0e2dd8e3f05860f467738c68858738fc1d7800907aa0f347738c9d076a198c2b28d171fba0dfc6468d770f261e644218f031dfe0b0c0bd8c7e83a710740e98ee707a110465088a1d136e28d45178411133d33f67be89fe87a3074c04c83af083a05f42dd83af0aca034c63483b50cc60f541e683d100563c0c3478d9f1ed931a677683b50cc63d344bf897d124e25b44f08c691e623ce47778fcd17a131a633183b5079e33e421b41d3883a3d8c0e94b21864a0b4c63443cb9642002c0d3843107961a3a0e9c099075e345c2eb803b02fa01dc776856501a610742dd83b50cc6074c67e868d0d063cc479c8eef1e9a25fc809c927126218d47874cfd875e345c2eb803b0aca034c2dd8d152021322667e8c89139140464ed8fe913c134560058663079e0f4c2d981b7005632447a181f312fe26041308931129e098c7d189df0e6611ae35c89dc83a70ed433183d5079a0f44015868f04f616cc0e983051b3e11aa67ecc891a2a26ca634c2fb049a0e525b6ca0d1366272450c899b09b2411c54f4b218c860f4c218c32919fa00aa20ecb6d083a40dc04c83af16421a1c33d800920221e3403b809900120ebc0be841d164231a4344867b0b760ed433184309e1b17d44f94b43993a2d0c78a897f1ded10c664e8eef13b632544f0897f0862) (ReplayFast.packedGroup 6 0x2dd44f15093936618a44d589b3134213643d640fb81f60572848cca90ac22fb61178bec96a727644ea89b916a6262a847cfb708961aaa700c4691c01423631089c6a117153c2b04c578a9e315c2ae507fa0fe1ab2647c629191d4226228896686972984112834aa10304a409980b89d9b112c7664f859f0a4202843c4810ab9421650e8b7713990496092803aa1070494796440f8f46103a840c5611e5a142a83fcd670c9d413e631843095cb0c243d1896d115a374c17586b515c91eb63d6904ea0fb41f4505504da09a28e283ecd03142d41ee50289bf09b2413a83cc9e519aa2d3a83bcf03140932e67d98cb8915f00944574df39266253c3868df304761cca83acccb1a4d41ce0fd8dd120e32954006506f80b607227eec5990f9e1f2c198863108fe11d47ee850aa0db29342cf906b94ca1f3a834c4d919d520ce41988d0a0cf382c26a849f0d5537460fd8dca977f24ec3e182870729076635b87a51e9a2efc619897f035a098c4938dd103b133ae3d48ceb19b71ea466d4cad86b232b273cc07105c909ee37488bd04f639e435884a50e4941963d48357060e0a642604c5b81a6316c72b42cf859e0cec7f6893a900b20145b44f538b863d4a831c0571d05398e73188b8a0c30d8c01d505f9d12141282ec1231459163601189150b19416e0818105057941662c884c90c2914ee29d8db0a0271b748095057834a05d4801505590022da2829c3f5075507e60fc803b001a08046e5501b8e92406c579505184ae0bf2827c299108d412e22184830e7212b2820c1f305f53aee2cc8b471bd61f2c5798bdd01fe3aea212c60302ae109281bc32906c60e62819ca0d18571e94615487193d60a644e240f78b862822077ca0d0e261f6407b8f7e80930fcc2b48e89041a01244bf897d13062404498896d123e21c428c90230be61c6c08a80ee80930fcc3ce862117921f643ee835f0e363f6441d88ff1236216425a85f3009204fc6784fd9924a25b42468fa89a1f26ec6b889bc91bf0ca474643ed878a1884492896d153a0b9c0e18c8b030220d441c88df1a1e10fc484829d10320fb41d54fa986223ea27d1c4cd1f453f3636088210385171e36f8fcc87971e742e385c90ce63ea441a83cb0fb53aa61968fec86231b4c1888c4083f310c40fc803a846b002c75441f98e3e3f620c7c18f03f208d2818c54f022d406e082861aa027112c6d1500d821600aa726c7d31c9a00ea801ce5708961ac27e8c4530862190c04c4fcf81a6159a72bce57005537862668de09f9b0cb414481fb033608d27e4c6310f9d3f166d18c2908960ca27e1c79d12e203c421dc35908750c6645180f085df1c641fb865882df0d844108318823f24944568361107a205c44a8a41023e0bbc0b782ec9f7f3a2408b4fb99b3e3a322cbc6dd0896132c1eb859709053ede31887d096032c0467887dc9f5319cc6784fa38dba01dc6f043198da60c6462041b183621c6c6f94e0188da18d26f0c6dd089634762c8848299170c7c6f04a8d8446380221dc31b1a390b9e1e386d10c69086e248843a81ef1e943ec897d127a25b44bf892703e23724645890f151a11a410d80f7091e0b9c21d4def924a25b46f74f7d824a3db607d81588963163c2584f25830e37226bac0291ae93c3638989ee9e0f01b42854eff9dfe068449d8ca89dff08bc37081990c62112c7364ef992761f4274ac5d90ac134964a089809297114c5c08dcf0ace040443342178c82085a477c62b0cb122be03a894a881b207c477840c898322bc4bf82eb0fb60794692440f861e0a6417543a783620e9a206c40d081e118c260463f8c7e01da745c8370f3a2782711c327177936f674485609aef2ee45084d1f969e300626c89d497f7115c6df4bb9940a15fc5044741845e3dd43a08ca8972b0ccc49d4b879bfe068449d4b8188a60ecc35584a91ef12a266d1820302f21144356825d0e49291658e87da92973a2428544478ac21574069844700551f4e06d8a7504820bf42b38e890a9e043423985b88ceb2914006441f8c36107c30c42d185a23ada321c71f04021ab22a7c5911f7d10c6228871d0d5508e6290823887971c6c42042958e262f12105c0291c45069e17e830104ae081a07cc22f069d03361698a48813300ec06c856680ef01dc21b81a701f2026423e80cd07ce0f943468d770692159c2c9859f1276002c0048569076a198c6de83cb01ba00dc01a8f79052a082c600441b8f0227521e5c09900ee3f3c49d407780ee03e404c847d019a0f9c6bb8f3907ca002420d8f510692069c2b483b50cc637342b3859501ba00dc0928f790c3a3d943f2880b13c23c9417c407781f2026423e80cd07ce1a346bb8f3907ca3d441a4854f034e15a403b83b50cc637342b3859501b200ac7de85b3095a00ec0f9843110162c841e544318b663cc47768eef1dc22a247a1892f1296196c0d6826104c63f0c3998a32819b0264321859301f210c406683cf034e167c1d7856719f211f46bb84370012037401b83b51b7a3de43318ef88c87026423e81a701f210c406683af079e35dc004856900ee159c08080dd005616e401b81251ef2190c4058e7b0f320e5c115839a8c873d9477089e10c862fec7db877d182a279a321cf4312e225ac4988aaf19fa2adc4e7446b8f1a1e1c73d40ad8c6202b2218c67b0c8603e40d3809908fa)))) (q (q (ReplayFast.packedGroup 6 0x2e245dc80479f82011a5dcc7fd0a7e2da482c863097130c643ff8b7385a63a7a437ca191a5e28aa364c9ed134a27ac4f789e30b8609cc35b8c328837012418c8e631cc21f943fe89df008f273c4ec8047035f106c4ed404793a2268c4ed804702831c2c2e18268808f276c33186cb0d9218844ea87a90e16305455b85c309b2147c7398bc512fe260c0d783f51202212448f8d2f008e050452943198ff63b0449d8e9a813b0b2c4c54049813a1a0c31f831900922dcc469886e96e7278418c809d0d0601247af8f8e96cb17d44dd4b159016150c0ab82db1cf600dc6d94af797ce38944d34a999716268a458c5210ad2153c5d3820d12e225ac47a88d7155e2dac54c88b10fb52bb63858a3a92971c2c51941f5986e07d445e8de89253202c1ca48dda10a267a1bfc4810e050c661bf809d0c7e234c3408049063223741698e7c91bb027431f837f0f1a35d482f48d38b1e1f5e29a85048d0b0dcc2c6d05b072d13d6342865886ff27841bf8c9d013a1a040248af913a613d44e745198d021e3c3c3878d1aea153c2ae849b8c2a126c23784d289eb3d0c4ef838513ba1f9c3148a51125e24cc4b6893d130231445c4869c87db30b43b98ca486ff027402483198d061a0400d863f0f1e1e344a58d75042e193c0cc8e6d08a2112c18c802b006a003482d806901a236cc1a5c09100a90c66392907e85f313641e285211e063dc449786cb0d921632178c44b0b2215720b8cc1f0f6d02764f08feb0093278404e837f00921a2433d8687139e3ebc00d8f7301de268c4c589d113b2170c79a40ef80e60b5c29e8aec809319ec4ed809d06fe40d434389d3139e2024077809d06fe1a2433d8f7305a60bc44c585290ef6198c4ec85c3009215847c2855d184604bc2258171072d0bc6039853d1fee36c204ec67b1e7202745fa86870243274c08fce3913a902765fa868701de027433d8f391e821a24331862107da048408f89a513ce33544f289e31376389c1f98521078a05bc163831712522c4c17885871f85047e31086890d0e047c4d489f520f626fc44f830a823f1a2417c8621100e1a4433183c509b214847ea811f10923b1c2a18971095e316480f42f9935627044fb830b058e0d5c18c4121939e19ec34480ef013a1a1c7a08f3907da198c4e98c150c42201c79c8f4113aa300485085210e0a0d2c4d180ed8a420fcc60a8621131634ec46a88d311ba27444928ab3155e2a8447e8827190205bc24680ed02420be21a5c2d70a8614641a5859502a618621f6c6210d0e3e8c34886890036198c2a484f5134a279c66a89e507e61484589874713760fb446a88ff1a76145c4c680811a1a055c2a180b88e8f0b4c1b9841c89eb18843438fa30d221a2433189b30e8e26a4502907b137e248c4b5889f05320c3c0c38ba7056613d47a447479faa1ed408fc6210d12198c1f9874713aa0f1426c8b1315ee211c08f88f1159626823dac8070d0e1a2400d82db02ae150c05c861d1b6604cc80b411f89b20f1431086631a762354469892515662a8447e848d0c6a2dc478181b1169e16243da87d7023d2bde4c489870532061c4238923153926ce403801b05a60dcc2e489d30a321d1e2908529132517260ab8543017236cc09983968a33300431089d5083b0f1415e82bb00ae05ec57b43f193fa3b6c71d409d8cf63ce43438bf5013a1fa45048e3914290f2e4fa8bb901ee38ea0ffc1ff06c30d5c1afc3f3162907fe4fb857f213d02763438bf503fe3d0404e41ff93ce27944f59009213d027634389d30d0e33e44ec81ff07e227643438cf9013a23fc1e5409d8d1219ec79c862113b219cc188868719f2198c4928361091a0d7c04e41ff8cf63ce431089d90d0e33e4331892f126a24cc492896d123e2604246902903fd0fc64b889010797170c68f435f86be25fc48082f90b92347a1afc35f13460be631081b105f20fc452d4361956627548148b7285f3196438c8a5a83ff19cc18883cb08cd03be4f080ef0e8e01dc40388090f261f9433d86870cc639042828569193a07fc3bd82f912d62abc7ed41ff94160fcc5188f7f209903be4f086630d0e19ec34490831dd6276c3bd8eef193a152407781ff13de28ac29285c30fd22f240248f73083a1fa42e1852507e626cc3bd899b1bba138c1e1892312d60d847d4867315d620d44bf8901126214640d88085108107fe2a486630d0e3274841867b13b63bbc0778713200e3ebc5b281ff12fd03be50480f70fd203ba803c7130cc619ec344908313b63bbc80390350e263dcc1698def125e3c0a803cb0b126626048034e418cf61a1c3318e40a09b28c47cd8d4c9dd72784331867b21061a1c720cf39193a3f647208a0d1412282c5dc909d01ee1fa40f84e4199f23bbc7208eeb1db63712720c3c51c8228ac826909f8b86251a720cf391c813f667778a1513ce281450b909b0b86245c3f48bc912fa3f6484f5083a106163c29a86150a0a1d2403b458d956616345b850838cf61a1c33190a29e231fac7184abf878a3c421bfc58f157e14d41bf90830a0d428e79c8eef1f2a274c4f08b0b125e24947d589d5078a276a2c6c58d09f54286585893313021f6c4ea8e3913b5427e7778db9161542763898a0ca1371c4c50c509992622c2c4e950978dea16743e5458d81ea1632046c55d011a159a837c4f900c241ba84ac9f1134a) (ReplayFast.packedGroup 6 0x35c411accdb12f904ee6a182bd057e37c45f641259f5e3f6a024c04908de04ec16282d905b6276411a89e10afe049209dc13b13b1104626c8621107e29c41e286671e063b1c31a87051aa904ee02388090f36012423785610aba02f409d84110a8a308c4f0857f15722702208ca7b13c104ee404879b0a3a04ec2088545051a308c414839d073603fc097834d15c608bc0ed413b93c222d44f389c109961fa42e1813b092d2ae680482990f3a15fc18782350fd20a341cd8351157129ee6bb8f390f3a19fc2bf8667046a3f64146844b08a213443b186a30ec1132e79c8a1d13ce08d43ce830f0fd2170c14687bb17260e6c4b5870506a22b62237c809008e0b4c3cd85610aba132c53d8373089611d42378de88997151c6a182bd06e6112c23a84cb1bd3110c3ac876304a61c9a6a1c05101fa01e253dc2bd01523cb40978396809301244ec47778eee29ec15e4d418cbe144a1f8cd43139d0126394804910123ce42b487e51a820fc44f989ed0b8603cc7a08c949b633d046ba82991b6237a26bac9cd1a7626f21f8c5691ae907fe1e581ff07e135066a089e69c1f280c7bb8f829bd33ebc7828a031486267a6d8d01d1a4625c2024c5690e5201244e789d91aeb3ebc6a1cf391a823ebc4f083f113a203cc4554d41943a27dc69dc5c31c7532762a288b593a6427c4ed40498ad2012416282d305b20b6c09289d88093011c024828d019b023445a85b8811b12040464049808e1e6c28e80491dde32742b48f39019a3f5420890a314ce3b6c7b340cd808e012469085b9090211cc23c85670eb21d8c1298727006e3cb406e8007019901260238049051a0b6413288b5821a041c1ce426598c616e4046c4790ec5012602380491faa15a40468411058a0b6c0928a2f142a27ac4e28997061e23e2092cfd5046a27840928cd51376389c132898c88233f543cd8545082228bc50a89eb138a26bc4cb830f013a23e2208cfd5046a104466a89a51376389c4c6809d04c910467b987e913c108d650e89e7024b1fa47b9408d8092011c00d808d05b6273c7b981251e462732092c9cf1ee63f5481a8410811b082c3cd8547046a16e48278ecb08e61c7c2b3808d024a30e4058423582a204340858397073a02c4795828511690126023820b05a61e6c6e680490a8a005c6908c630b72413c11a84cb07fe109a690c33902160af2024c51d05a6082c2b4801b0a8e3adc01386dd08e63b348278ff30ace023438281250162015c79c89d500922762686ca671416314633789b0809313645b588f1155e23f448b8f051fad011e024804717ca16643c985070ac2141407e8077149a40e260cc9c1138e38bc4df4c0991f2265a5f3c9c7134230644de4bc99e36286a2b1c59d127618c411887cc808f012402385630ffa164c5b487cb158e215607f85608ac70124023841f966a19ec7e086830d02198c20f8b4319f21c2c2b189a513ca27ac4f183f30b8612ec139885512921cda2b1ccf90bea158c3b487a917660fcc2e18c0906ae27ea2b1ca050f0a26fa20fc78708350fb67a18f651f820fb4314909912fe3d4c648441b9a86425c31840478092106c02387fd0b262da43e5901b04662ee460183450dfa03fc08285630c36114420f84d297732da42c98abd15021572442c39d1e5604a457140478836012433180470d1a1a247ea868f13b620be4428bb88d1f27c450d8a330f5218843c08cf6808f106c024868f0d0e31444178d1f1cc2011a570c9fd13da271c50b8a2913320d5c42640f78c422f9c67c870b10ae0be457080f7078a12ec7074ae1979226fa442cbe70e521ec42a484370ffe350435a8f271e86215c44287ed05f30be450448858c4203dc1e28f7081ef279407b906890af281450a8db520ed20be39489ed138e28a45f487ed00850eee394862117ce343468f8e611f822d942fa8cd5134a389c4f589e30e16170c28f8273178a0fd41fb882f10ae0c143e886b5212a0eec5c5485784e60b1c2e1870b110a16042be8856910b09cc16385c30e16188481688f3078e215e42b895b15c21b2c69048578ee20a7414d87d9103225fc41c86cb061920be163851f0b8615a449d902d148623cc10683c7107220bc42b801103a222144418ab3155e23f44b78d59011234ba68fcbe71a1a3d9469d87ed1a3d34ee43889af138a3d845154d1f8e522d942fa900b134a27ac77887209a1b1ca450a87ed1f7533de5078a2d0a563c0477a8c448bd317a427b4c5188360124347868713e2286c51989cb136a3c5c3d487810c420a644238923113e2e2c18586b5086e2802347c0490d1e1fec62890550b26406c3e54c5180921a3c3fd841b0cc631441b44c59935226fc69989f498a3200c60f8a4f8ad2293a60fc9ed138e27f45148be90fe20012527ccf917ce307c61b8a4f14121fc44fa4a4f8c420f145b8894707e623c43ea8a4e986f28543f889f6983f2f9c2fa89e713ca427c4f54be78f061e044e0441b8092198c6168be708361a34167c31917ea0b3c60f4be797ce0122616c7fd0b262da43e5863108ea421a60fcee917733f045dc42cf8ffe0b3c57d4bf597ce398c73087e50ffa33e45dc89ed14163b6c50b87a919ed2ee63858bf513ca2ee44f54bf58e1633e460b897f126241dc4e988d7078a3fea5f3c31913bd2f262e18432977336d4781441b80920c64347841b13be)) (q (ReplayFast.packedGroup 6 0x30f42fa8d6993b21fc44e844d18ec631ac26847ad803e0c647ea8f6510061fec02389cf182a2f1c40183190ff637c46b487ad100637a42b64df18ff60da26f4cb311dde167c49d8af305121d6c3828d9d94f61f6a6bbc9c50fe226f26b4cb310bea1eb661b84d916623bbc4ea89d11372262c4ee83070f5a227c0a34bc7a12e1bac2e7446f8fd2285206ec66f136d0126024866f0cd626d2024ca0f0cda26a200fc049008e037400f82d308de202c208879b0a7e2f1c1b985910aba3e1c23a8646978f0aec15e81a11a86422a237c9e1008e012423789d50f3a3b9c6b480dd08de3b9c4ea89df0efa16e404a836f0e162be44bf897d130624044b6891f116227625aec4e516b9266e0cc8d9c91631a642bf851f0b8619cc83a45b99da6277c3858af912fe260c48f898b13b240a42e18e4488df011c02480dd003e0b4c2378d210df616e423e864690530a6426c8ba71baa25c479f85d311ea212434b896f0c5618b440a42f1974e2bbc5bb40ff932e20a44cd401f9f1a037402480ff13c235dc5e389cf1372011c4ea84d90f3a202c4ef87e7200a0b643cd851d0a7e0bc44e9870b0cd6007c1f988b11b9e400454984d3033a3d3c30d4d77808e2f1c5e6c4110db21b3421886470a7e133c28788431d4d2f1e4e789d50f3a3f544dc84d9008e1044187898b13ba148c02f86290ef2211c45488f105662f3456549138e26244c4be8bc681ff03fc4f04d6997c227aa07fc04901fe3b9c3ce804713aa308e4ec8be18a3e13642bf8dd50e2a245a58bc9eb19aa20a44f74af9922e276207fc0dd0092011c07f8ab78db2191c3668843139e3e3455b48439012354414684150ec503fe7ea8f8d01fe27ac66a89ef0fd220a62e18cec81ff011c02480dd10123e3407f82db1c061514414828d156d20a6066855d0ac23e1c4148647168a1bec3b0884304be1c9a07fcf8d01fe2ade81a85f481ff202414682d9019a15742b0882918462f841ce864701fe1bea06ec0dd13c11b366bb884c8b13150c13740dd939e27440238049162e03746b48af91dc21e7469f89d5182a2adc14f82a113be268c385866d1c62408460586cd0d9e162441a83f510212ade60a871506122ada6eccee11e860e147184d69808e201c1a98dd71a72273c279c9d115f234fc3ce89d509b213ca69fc19f05aa3672279cc8109e6352c4ee89d30eea268c389866f213113ce1ab87eb0612230c4b8897f06e2374c3ed82630d6a13ca69cc54305ae1e6a155c05f0a4623d44518acb179a0aaa06ec0dd1dc23e344e789d11f663f543ce835713be1c2c55bcab7204225f42b488ad1a71229e30d8f6d0abd03767c68b1701ba0122426c6d90c8e19247c38d6881bb011c1a980dc84df0b743cd40dd86aa30e4029826f100e150c3cd82dd003602cc0a9814d0df6037432380091f0e2cf42ae43558ac2159c2a78f870dde191a137c9d11faa273c7d989d5137209bc4c54353900e14fc267879b0c3a18545aa81530a9e2a5437d82290ec509c6183829909b2147c0a1805f059221340a38d3f06aa0d4c44f88a715b623f448f88c10b820de452082710d252c5e58b89e09baf1b6432386491f0e06840cc8e6c9b6315fc3be8faf0f3a27444448971024a23d436c8dd91a1135de36c86470c923e1c0ce81931cd935567c386469a97212469dc62913b9348e0cc8a9299eb3e1c608cff31ace1ac258bc9cf1f5e27544ec877d0afe2744444896b155e22aa092c96b155e0492438cf8d1f5e1e74769856d17da2c5c4388c4c962f3ebc3ce857f182236c436c87730c8e0ed458b4c4d9f6627ec13789c498233ebc3ce857f203e36c44b58629155e3f4a5f6c997131e15fc69d456d942a27dc4e0899306ae355c2b68aea979b05ec6084b178efa2f3480e404980922782265c52109b21884265411f900e14fc3cd811f16a91046405854319e904ee1c184c3007501264ed80491fd104861a48423076212841ff40ed87d212bc211404980923ce40238807027627540768e3705a60b6416d89db1faa048466a89bb134a26344f29047136504863d1904715b103b64e789db1e72012409d81210c421e8c4ea8807008e136407682d71faa2424497811f13a61484208411f900e133c58b8615015e19dc21583ad0ea503b626c87a3100e011c5aa904715b23f5416a89d31346299c08f80ec96ab201c267861d0c2a041c2a78159006e00d46fb8a9f8ec61d8436f87268243012409d89d5008e3ce4403851d0a7e1e8c2a184d915b23f5416a89d31346299c09080ec827704ec4e749b385962a7a090c12113b504ee09d87a3136505ce14681e103c605cc74281a9073a08c462649b393b6011c02488070f36150c29f80190c22147479c8a672146275456c8fd505e226ca308c28d03c2078c0b981bb04ba096c3b0861107352b6631084d9121224bc20889d2827701240238f390276276c403879b0a7e27543f58dd684df0d5c13744cb9a96104209dc9db0092011c4ea88070f36150c28e8f3915b204ec2b085690f46132c4e84ad9900e1e6c2a18fd513723ecc4c589d1182a09ba010cadf00420bb255cc66b141529ee691897e8d8728bc82e8a2887e33c14834404993c23fac024872913b227847d786c307e109be164805f04de03c2265c4d90c4222248108e3b12e21c6438d85d511ea212442284f7053e0a845aa449789b2) (q (ReplayFast.packedGroup 6 0xc42590c363164106c633481b085cf1dec1734bb98efe322a58bc781198d1f0601487c0960b140c81c4af78efa34224d9c52f13652b2e2968d2c94ab1df472d490b8ad638aa02cc29d00b123b614c8e0691570b8445548558a6e39e23e2c5211a051eb67b48a748e1b1e8c582468f890239fa2dec5250b7917ae2678e2c88bf1664282421b88be086a2e2c3af1af513a611984e889830a643c2857f0f46242c5d343eb87d60f2220bc6e10c910fb609e85eb1a810eee2e2813d0be50da638682470cb507661ac871b0fc102b62e18c2a808f1b64218401f803e02b40234121941227d44df8d57132102b63fe859306d1011e260801f015a39840908549008e1ec41a483bb1cc23f040ec89d30cd62fd20ecccf913e21ea40ec43bb9f820eec07bcb3119f21c2c07b8a171db6282c4e384d9176627b43b68cea81ef388407b43bb8d1e272a1a4c6e10c8e33d43244121815a130400f80470692398c0fa8121008e007c056834903ea100473084c10776273c7e083759da630544ea870b182e26144138983123e25fc4c0885513a2276448084d90f52170c6978d530b02144c1fa898b0286376c04189db0f0218843328849053e197c40c826b1be620e410e837487773b4c7e08a2d13e2286c78b8a01133a3c0451987a90c42050c6b8878112fe260c47a89011092247c6638513053e0a842fb85c107ea20544764349803e02b473084c11f82011c1a48361031e105a1b0c6e10c8e19240bd83b51cc23f0413d83bb0e160d821ddced313ce27ac66a89e3131a26ec2e1805f05921e14565895d11f615a44548dc319510d863708647076a39843d4856d1da6305c4bf88f513721e14565898a8693100400f80ad1cc213047e080470692063c60f8b430cca0eea1a4cb31003e02b473084c11f822b847e08fd5139e1ea460a856d1e7e25fc26c8cd084f71eb44f8412185ae048449d87c70f860af415d80650446065483841f58dc23bfc324418f831e1b84323864907b2067449d9090831f0b742a28015187a3984090859d0b3e24ec3e387c304f6063c83381f5085a0d2435841d9945a27c478b8a0106c2283a056c4c1008e007c05687e50ffe2bdc7a181d91eca277c3e283ed139e305c4be893d14a90fb63e28047003e130405687ff0ffa2bdc0ec8cf9162e067c02483ec962f15747c3864c94ab157421789dd191e1ad460e8fb68f8b011c00f84c1015a1ffc3fe87c513be07640908cf914a904862a2855d1c16048257bc01f015a1ff43f28fd515ee279c4dd8785162d2bde05687e5003e1ffc2608f43182e25fc7ea89d51eca13644ee8629105e212255cca1b1e2e28dc78089cb0f0a33b242bc78519b51f164e784c1003e02b43fe8f650fca1ffc60a8f3f12fe24044ef89d5130a209c7698ab9008e136442b87fd0ffe27444ec898b0bca170c4d18ffd033e0b5415d87c518ce18c242bcf6513aa3d0c4dc87851a76215a55cc9cf09823d9400f80ad0ffe3bbc7a187fd1da61f9460b897f1302277c4ea89db126224443328781120213641fb83f510920a7c150898b13ba20546ed86b71be6290242bcfd5139e2bdc2b646c988ea1bf20ecc01f015a1ff43ff87e50982011c2b4893b0f8e1f0c0ec8857110a0b5c55c8fed0d912ae64ea8cd305ae3d0c60b897f13aa23d415e805713b61e045b54a5587da199455c48858342192242bc0ad003e13042b487fd0ffe1f944e78f431da6215660b8983123e27642e185f31316050c4e8468f93e20a6434747ad94020d5c5e441d9803e24ec05687c30ffa1ffc3f284c1008e1eb40ec8885082f20bc7cb41d9939e3d0c20b82dd16623bbc7ea8f65182e25fc42489df03b2005426c885683b32cc44ef84d9142a286450b86650b8607623d6c0ad003e1f0c49d87fd0ffe1f947b2804710aa1eb2417c82f137121564e7856d10aa22160ce864890ab17d43c289b88f5b007c05687fd0ffe1eb2056c01f015a164c6168b690f9608cc5dc8855068902b600f80ad06d120be3c289d4815b007c023859d0b3e02b456385ce815b007c2ce84c1008e295441782d70ac602b43cd482f9faa2cc441782db110a1e6c4ec85451f161fb4347482f96623f547778f651f82105c61e868f10ae3d0c4178af794f6305a417cfd50d1e27b4710882e90af426c50b8e2110ad295600f893b0b3a15a42608a550ac618c431c8b891f82275476986c913b61e0457b4bbf99022742364cfc113da27c433286c895ef27547a184d9182e25fc47a906309f12956260801f008e1eb444289d9166229547c587ed13e1221649d8437045a08c42ce8abd05b22efc44281da94ab2cc447cc9d90bea214e3f689de8f5b2cc47778f6509823f047ea89cf0ada305426c890912fa3cfa260c01f008e1fec3d68bc7014d10863f8895c814f1b6c3fd87cd1bd624ec1128a550b2637dc1158c6b07fe1d6c38f822f10a6108461e854503721e6c21480a701561ac40bc85591f6110863fd8deb0db61f3449d831916623f542c98df7045608bc18285691006273c60a84210bea35dc57b88f888431d6c382876308420b1447c89d50f5213046ce88f50ee62d4a210c79b0842078a3d6c01f0ff61eb42c98b690f96215457948f9986e35dc60487f111f2263a3d6c01f10060c643fd80470f5a37c46fb8bc71bd337a44e74df78b3a167c49d8af30f9a08ac2684de99662) (ReplayFast.packedGroup 6 0x1f9414c830f0f6600ec3f589f50d0e09c461e879b0d6a269c162895a846b3b8426c8299046a280c4cf83071be108d63f284d905320c3c3d187b3108e227c3f589f5131e14fc02f82af058a2cda0ffc4d905320a8c24b87a310da211c484889712d625f43e28cb900761ad40ff823504e3201c34384cf165507fe6b889f4839327f40a3899881ff0a0c43b402185463e3414c89f7143a0c1c3f587a9176a0d5c6458d7108da25f44b688ad0041029e00f81c90eea1db42dd82a30c4218a4053872d01fe279c4f589ed13de27cc80487e919ca1f6438589f10cf62ada07fc76d0ee6029c3b386210c5207fc1518ee70bea2754316862b0eea16ec07f8de919f209c434182f104f63302178c7730eda28ec5d98a1084f73b9c5f040ff9dce03fc2dc8a2e81ff0a8c77385f501fe1a0c769827b14762bb44cf8bb30fb225fc67288f5120215f467a8d2f0792020c66f427b9da615fc41441ff93aa09ec5e781fe84f7200c2dd82a304e219ec09286cd0bea28e43f48a2a84e333e451a867f145241f418787e9188e408a0ffc803054603fc33d89dd156e2782092c80905b20a3463685df026e312207fca350cfe28a44cc87e905e1029e05389ce81ef359c35640a785461d9c0538fc10bea1db43b9856d0c5218843ba8549024a1ec407f8de919f203dc3418349194903de7e080f7146503fe1518fc10bea2b8413d868306c227fc515827101fd049615187671f8217d43b687730ada18842dd81251bd233e460a8cc10c421dcc3b6865106be2842092cfc10eea1d9c1518a7b17da194462640a78c5218843b987670eda0a8c0928bc71dde307c34480a6824b0a8c2b68faf0bea1a244388de903fe1b3409289ff14722f8c51541ff99f23ebc51a867f03fe28a2438cfaf05462b844388c888adb279c4fb8a15186e17d42b683571bd20d7c502472d966a398477746518ee61d9c3b682a30a3e15fc80e865112e223d44808cbd0a250be63b08bf90eb5072600f81c905f2273a1e8c9f113d61fb4385851f09b227cc8048f411e5e245c1e883f18d02375217cc9d509b21e1439685bb0546152414c83f114da1ec459a8e61086e3d9435a8849107e25fc5388ceb19ee1fb451482f91bd2347a67bc5bb1e9933ae3c28cf7146637a45c589b494db1e142dd82a31dce17d46f48cf914d90fc626c878507e239844ef8d3b19d61fb44ec43f189b21e1477383f11b06370c51643f19dce2bb41f84d8385321e1426c87a3108e23c42bf84c116ee1fcc4ce472d8e5a273a536c29914da360c5084a6d89b20a643d18a6d16f60fcc3f48a08979f0b6c2a28b4a8e5b200c4ea89d913c213643f484c08393273c0e48fc11be50be63328a0905f21f141e2872d11fe24945e74a4f946638845274df3803e07244ea85bb0f0a136411a4de98a8a00543468cb10bbe04d40958c30846b08d480c4a4f9466283c1e287c5128e293c47f4d338592262a53dca2f140628ec138899e839307244e74a4f924a18d42b486b50f95072600f85bb05460a644ea878514f61f947d78bc7039234cc67c8a4f13ea360e1f987a91889293e67c84d9178e1e1414c8a4f0d12029c7b28c59921223fc7fe4a4f8546307c62c8a67149d34ce5e38de883933b4c7d787e50f0a0a6426c8d3313f6263c4fe87a919b6017c3bc884711fe22a447885150b0215ec5bb80830ad207246c187ce9a6713643c28299060e34cc6f8c147113e1ea44234d338fe2265a53dc01f13aa1e1414c8df10b760a8c2fa868914f6125c3fd8bc7187a029c7b289d30996276a24bc785092e280a53dc78505320a8c6448bc70bea1a240538f6514f63252644ce0f145d3166533878505461f2c6f58d330d6a248c62c83c5191134ce15187cb1bd61ad46999092978f1fec33d8bc69be3273c3bf87b10b760a643d18faf1be2136442484c112fe35c44fd4a6d8f460a643bf84d9098229b45bd4df18f623ebc3d182990efe16ec2a489f7142a2ed46b88c8b06ae15a4236858512fe25f4424896d115a13943868adf017a20d42b288650946031c08885de90ef1a243ad405b8f0a20d441c881110ee016c15782b3058e06322c0c78500c2160427c4dc38e1633aa6cec785162e062440b869300c213e20c4c6cb03122a6a233c7e908cd23663c288d88927136c2494af18f0a2bc2138c78504e134b63bd8d2c88771fac21d41198cd20462079c77b01e531be35b8c6e9af71b6475c47b38cce1eca0b7c77b02dd1e7e3fa879e8f931f2461f4c098fda30226a9c6e91f7935063338f0295ef147c57b457b8f0a15ea69dc7291e8505f6229817c96833af45a0480190023b046028e9a91b30b2446c4ce58f0a3392138c7f904e134b63f48fa88e8f1e043a3443b8f3a10ea1f8c78507e103ce3f480f297271fa45c942ab8f0a0aaa626c77d1899203616989b889971e042654173901a05ca62dcc5b0055342606d8e4c98df1e9463747778ed61dda1afc52506bd340e012903099eb3e347f847b38ef61eca523c52b148d2c4e1fb8b1299a3164c6fb44258c0e1092612c6651be51ed63da841082df1fac0b7479f8f3e3092663c7eb20412ed63f58e3a8f931f245da451b8f02146a647c8091c6d322e3f58e3c98cf00a47414c2d8efa38e2479c58111e5302628f8d52803b0a8c00e4b499d262d220a3c785028d2fd63c08e3497931e7c7e643118ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305401f8a2b145e35c4572897c814f3f043b3801f1382029c2fa908d1392107c1a48de906c100fe4f0851f0c5a18ac31087670eda0c242bf87bb12e225d447a8901123e2bdc5b587c51a4e17c401f846519c105a600f85bb02d20c644ea87670c42070c4ec867b0a3e36c44f041c3946a27f4514857f176905a64e080a7178e423205ac0b5139d05064bf89011a5d02d64ec81db0042007c4ea81c3137213640b48c151f8216ec0a0841f03ea3d944ef883706be25fc4c28901104e274c697808113a23cdc16b8545133602d4032806f046a003205ac2bd016a0d0c4594235958e309a0a0c1db0042007c4ea81c3137205a460a8c871f8217744ed89df13a2268c11a81410d6a3e7c847423598de27720edc02113aa070c4dc8169046a0b5400f85dd083e067c4cd81bb03b635e415d42358042007c4ea81c3137205a47e089df046a0b3c33589d2846b37a41ba416982d2007a0ffcab312da24245d487768387007c2dd816906322f1c6bb8b310f52343c26c842482d316ec4f0877d13a240a45da40a79f5e27144e68f8d0afe35d2010c01f014e070c4e785d70bb216ec010872d0eea1d9c3b686210c5227540ff8169046a27847af83468393055c16d81c8868f0c3c021868313be277438587d912fa25b43dc86b51aaa3de211ac6210ee61db451a8a3314161f9c2908bb282d30a8c13d81690cf61b344ee416980320a8c51a8a0b13320c3c3e288ff15b605a411a89b083ff202c29f81ff060e3d8c021430785b21a343cd41c98a8636ca010c5d70b760a8c01085930ffa2da43e583050466300c1a28105068e1ff43ba87730ece1db43108629060e0724269861f0a3a0edc3708a3713fe0df450643b78c421dcc3b689fd1466282c1bec7ef17650d1e5e38deb1ddd07263fe828103921b844ee41c9929627f451987df0fde25fc02188a3187a0722183ced90dc2285a02dc83d112a084a010c5490b76178c01087750ee61d9c3b685d705461884314805b060e3b8480c8043068e25fc341890106fa0eae3e28a1086fb40644be896d12fe228c151830f174e32e435a86470c923e1c0bd8f79056628dc50684f117650c1e1a3867b0d9a28e459689ff060e28321a3ca351f3627f450583078fd61f74155caa90f89016e31085490b76178c01082a3068e1dd43b385d70bb214fc1be8ee12032010c4bf897d0d1a228c4b688ad055618242fe805b0756280c1838147133e0b7472a43ab85460c3c65c86b50c8e19241ec83cf02f606740c982b30056003402b80d1021d016e316862b0c421dd43b3876d054628d47cd89fd14662d241878bb915be161c02d42ab91461a3429f879b187a0b141d589e1061e0aac4c543ab946a0c3c0e4437d8c521d9c56882ef0d6a1b6451c8c8b13fd0bbe138803a84df1a2413741c3803e029c2eb85d90b76070c66a89e700760bbc40583ab0b262cd47308437100620144f68f0d0d6a08cc55e8bf50d9211fc23d837d13c90eae4f3878505463d041d589e507e614847ea8c4487573d044f989e70f0a33540ff89f10fce1c2c3ec897f17d62122177c23713ce0a8c2a489e30756164c3fe87cb0f9e08cc1a280e3020a0bbc4f287c5120624cc1db89f10e1616e21dbc6b513ce2f1c36d89ed1e1a2fd2177c6b50ffa1e14151853f0502187c4f884af0fde1c2c3288f650dc227b43328731129a25244938931155e18d40c482ef1ab235221d5c9e3046e1e144f98f410fd613f44f283f30a421f146228b1311fe240414d829d156625fc6ef87dd18560d6c40f8a4111d2205421f83b7075513f64f189f30fd63d043c282a309fa27c438586518fb21096212897e89fb278c4f98f410f0a0a8c13886b5150e25c4212cfd51091070e00f80a70bae17642dd82990386164c3fe87cb0f9e08cc27e8b351cc2200c55e8be91eca16cc364847f08f627541be84d9149e21b441f89091a76225c499894112fa1f14506803b14160d7454787e3183626a40f28351035a1aea1bec5d70a7e187c1be838d0f361a34212856507fe00245d044fd89fa1942414c7ef13e919464ea87a909b227543c28299121225f432847b385be1e6a328cc1513be1c2c3f145b98cd62c2a27ec7fd0b261f3c15187cb04660d140828299178e1b6c5f48f6513aa0a0426c886d1212225c4be87c513ea42741ab87e2850314fc27e41c3803e029c0e189e083ff09ec343856c838717642eb85bb03863d7c3d182a303fe27547c6829904f616e434382808b731e8c14c856d050313648238c5883871e8c15185d90bae16ec0ff89d510163e340e182810ca21ecc26c85b90a42370c50747b3987a010a328c7a300861a3482385b88503202c208804305b21e6c301853f003200ec140839b15c607822dcc29909b22dec6e18ef483871e8c15181ff13aa3e3414c827b0386136443688970f8a16e433d8687141516e62b684d9208e21b44848b7b112e25f41f9907d179a40ca2b6c53f099e354424bc0171b5d09ee208815705b6150c5e7827a83871e8c14c84d9108e24244b5897d174e2ee40e18587160109ee344801b1b6508d6344817385b205cc6a841ff85463e342f18549004213640ff87e51dc208d47a58a03146a1ea41ab8cdb11fe25f43e287e314221c147ab84cf1af508d677087e509b20a6411a827b14061ea466d884711fe227c3e2830b142230f44db427b8a86) (ReplayFast.packedGroup 6 0x158402980b68a23203c61e89d289fb06f428f89311202217c47a86331316017c164814316ee15ec050857d074613c4279c5c30f8913c60098833079112e640888cb19c20fac25c8bad12a511963198ce109da268a1d1c3f507461962212c8f516a50ede4ea84d906260edc4e28d771396147c33d8bc7139a15fc48b879d1ba90ede4ec89d506260edc1e889e0876f23d43c287b1062e1fdc2bf8af7076a109421f8e6b076d10fe33d8d6c884b1fdc18b87b11dda0ede1db87ba883f034c18143d1978e277a1e5c57f07950d861ad8cac868f425c531431393720c4c4ed40878cca147c2e1862109b22f141fa83f7124e23d44808931031214446ce85811a5e06c427688391482021c40c43138626274209fc13f0be50c4e4ec842513aa0c4c7e083470b861c2c479843306c2268c1638273030e1364332851f124e23d444388a30a222bc46ce81d100be37d21a3c9d5084a0c4c7e08347083e235c4e983f30ce10d1e4ea842506263f041e88347083f170c385841e8063147c56580311a4d107e4798360868f10045988347031e06f428f841f13150d1e69d85c30a3e24c431086650cb20fd426c88f50b023bcc1a344258626277a0c7c68d1bd2063a1f7c3ef1715107e47a885f114623621f6c7cb172a1f321e8c31320210f2e55283b79636245a1bec45301310dd6209800c86c3188428f84d90cca2f141fb891d129a25fc60481d91ab221042c18834868f199431087d912fe249c47a81cb1092062458b8d92862700fc18987fb16be16742cf8a631a8d0c4e4dc89e113aa3ebc3ce84d9062627f45148edb0cfe147c4ae8bf7133225c44ba88f51202247c57b907d0a2617c41da86870a8a03b2189c9d91f5e27442e1851f0afe13643ce8bf712e225ac4ba88f51202072c557891f12de07642f883ed0be50b3e2288fcf209d0a7e22982030019076e29f86810f35052600f85d90bae0b4c405867b02921e6c6eb86030c02076c142839b04be1d820edc72706da076a134c26903864042134c9d5003e175c0a481c31e7217642dd8ad109b227844ed803b13a60a143e283c50cce148447f87471b8a249401384cd0e0a3eac6318f3a80b7016c4e741498d0e083a02dc9b90292016c3fe841a80b709a4314829f003e275477086290ece1ea42eb82cf13c230542dd901912fa27443b388ad12da1dd456f88891ba60c2418d8ae50b0e0bac392823700b50b3e4ff8dd914710a7e00f85d7100e19ec69c820f1bae13cc51c426984d2007c2dd85d713aa0b3c82184d91dc240644bf89010f8a25f44b687a913be24244e889e113a60a8414f88891ba60c6c34c86810b0e1ad441c86471ef220641da842f20a50b3e770901912fa25b482189d113c20e146e94269803e175c403867b1a72083c6eb84f313c1083e403853f099e077e3cd8d951b5d05264dc801f0b7627540a483190b261ff43e587cf11721ad460986311eca11fc23d8f43182a1f8c4bf890113be1f1460a89d113b6274c3f78bc104d214fc1f489a31ca209120a4c7a9029240420b4cfe713f905264ea801f0bae17642dd8f39182a3d6c3ee897f13a200ec4f0890119161f1435a827113a504ae2bf8ab312da2c9457b40b5833e266c053c1e303be093c0dd403f807e008405a872d13c2008401f80b5014e1cb477387730eda3fac4ea89d9003e16ec28f83470d022f82053c021007e02d405386210e5a1dcc3b6801f0b7604ac4f59009041e27b2095c021007e02d4053812b0c5218843b987670eda276c00f85bb206a2024169867b0f3614740a48bcf1bae27720a4c9d90afe05a46ea830506260af402b84f9156623d448d897108cd04ae31082d3003e3b6450b86d9008e19ec32385df1bae0f6409b83730291029e05a872d0ee61db400f85bb137627044e2908d014e273428f89cb0afe1fcc52389bf0d0237546a28916816b007c2dd80b5038604ac16783d113cd0b3e0e189e10f46007c09581c31dce16ec7f589d509b20b3c3408cf9068f277c5d989d2859f1e8c611420f8fd2279c28f880905a619ec3cd8dd5015a245c3ee89ef0e0a0d4436c8dd703b61054323412b838604ac4f041db8cf6202416987590dda1a1437d412b8256007c2ee836d0bbe12ac24e84a713aa202416985bb041e19ec092879b18da1d6414586ed05a2076a107c9d5041e1a1c167420f93aa04ac00f85dd06da177c255849d094e202416985bb024a1e6c63687590516076c4ec857f1939076e28e90351b22076c23f83050b1a00aa095c9d51012070c169801f026e04d4095839707360c1419c8373066e0d1c10789e0868f19ec37d864707b23e1c23e8d16841f0a3400f85bb041e198c34387451d96428a107c8090f36147481a820e859f276411ac57f1169083e3be84d903b62f3c4ec801b0afe02c481180571699076e4ec81698efa15fc0b4902283872cd47308b8882d325c44ba820f131502d61b7801f0b7626ec4e089c509b2029c4e587a90e161fb43ec897f12fa260c4b6891f016a2cd45988fd5121102d648087ed1382147c7c689cd116215fc72240a790063e344e68f230bea1a24092403f939e02d431486210eea1dcc3b3876d003e16ec01081691f82029c01f89db083e07d477b8d4b12fd00fe00f8c871f8218843b987670eda16ec4ea81c3182a00fc4fd8a0306be2f8434083ca807f1d9c7e086290eea)) (q (ReplayFast.packedGroup 6 0x40947ba9056843300fc000821906ee0c4c15d82c105ae350c18082fd03f608041b5826b006e003472c872500d23b3401543139b3e0cb4225826b001a036c189856719fe3de21bbc03f06ee06945468231045e3dd417d4377807e0b540cd826b001a036c189900305e633fc2ef8f7918ca112c6cf43138e060dfc54142f381b6045c3e9856705e6112c80682bc84d7114c135870306fe11fc6e78d17053f326c2ef426b88a63bec5c08ff31f3e373210cc3311cc60864123c78b0575086610c81a504623dd46304219833607fe49d8dff0dce316a050c6ed1839022601380250dfd004601f80010112004433d81d90142002c0cc8a95004e0f6c19780d31cae0bf40fe836b006e115c79940a183b202840e741d9804a068454a41cf9b3e00ac06981a6831f367c6d082bd0342350c0d340a18dda02820c2c4d913c227742bf8dd5015905963be81fe8143191c23880a082bf09cc6194089807e000404480110cf6011c21f86d90c8619240cc81a102be3ee46cf802b1d220dac632800d00d234220afc44b01430f4c23e90268023000401f80890022028206ec2d701b904f6371844b1fe63de477d8f9f0882159c06d903c82371a0c69f40dd9b3e368415e81a100de00aa050c9e113aa27644ef857f0f3a136428f85c317663a2c1f889d281371b8c72b408988360cc4044809b0f8616742cf893b170e40946d080db1b961e5456781f31f6a192a04dc3311bfe2b1c37a86f701a6395c567848903fa29dc1b540898dc22e1c01ec64f00ee1922018c39f00270a6c67040038ad20dc41bb83050bde2c643e8400193b200fc189800100063e344ea8013140626f428f870509b218cc00885c30e361e743898d371a7a27fc36c8047087e190c35586ad025600ec1da88ff02220a7c57b8513007a23c432a865f0536211a009c3130022275400080130e321c6c4dc85c30afe147c5528a4312e225d447a8901123e25bc69783bb17b1004e01f831300022784001c705178e3d0c37080030d561ab47c381fb040629a2000c9d5062600fc08d897f000227ec00989171405004e4fd851f178e2804008888f0b8627fc3ec876d000627d43358dc480071b8434084170c8e0f643a08a631df100064ec89b90626004400089d5023625fc0018013122e0374044401388022f1c024808880233ebc5e38fc08007046c001897f0135000e000811b13aa0c4c1e880030cda268a001c7b112fe253448e80030b86253428f891d118623cc4c582c9028600c452185f7199a02142b484b319f61ccc56e837880071e14319809513460b1c5ba82730b8602b46ac87d903b2302439b88f30ee212cc019884112861b5c42888a1002100064dc8313023624744ea803f0002000c33584010d0604f41e880128137245c4f0401389b2170c73a8a6f0a3e27842bf8af7081217c2001c0010236247446189d50626057c4c587f102860b2402f81bd0a3e1364319800311e223ec47e88630b82026c0508013105620c442089390cf209ac1ac8376800706f431985c316ee15f42bd84d90a3e16043c281430592017c018808302ca0284278800317860e7a0b2c85d10b62b6c47e839f07923384468829b1776008a001c01309e220ac416800307ea18ac43d88170cc20c5412381b282bf0c4c08d897f0fe2245c05689e1178e274c0c789dc8003275408d897f0112000209ec7e51f5e3f046688b5e8113147c3f885c31c2a3712000c9d5062606f408d897f129a24740af80950fe202244788aa111fa136428f800081130c4c4ea811b123a25344bf815f0f0a1fc428f84d90b8635643ec81d90eda2f141fb8845119e02245ff84fb0ad2015c2c189d28113046c4bf85c30fb21db44ea851f09b22f141fa8771122e25341898633076a0fac09e8ab9141e063c51d40018b8634bc6ac85130fb207641fb876d006620ec32d888110b206cc000808882bf06f428f898b00be0b240a1815f11e223ec55088631152060c56580a10106004c41588110c5a0a6c32d81651705057e4c581430592017c0de851f0c66061448189071266218c0c1815e830b0f2c28f81bd09b218cc4c5805f0592050c5bb857b0afa0ed409e8fc10b82061449a88610142004c278882d073e1a4c2f382191e01061628f84d90c66060c1e488d10b86376c0ec881e827b2f1c21f8faf015a28e208dc9d1137227641db813d0cda046c4d1415f96ee15ec050857d09e1046e4ea84d91202147c1db813d0cd6198c3948313030a170c697851301020fa44e982dd002a1514618811b0856057c1ec803709a906164ea851f076e04f4335866d1202217c47a83130c66262c02f82c902862ddc2bd80a10afa13c42e1839e827b27644ea83b70e523f04480831309fa13cc319851109b2147c47a87850b0224c40c18887134604f4163827309da15f40c2801114ae13ea0c1c3f511dd004641588350022060c0e841859262228c31983a307921194468829d10a2008a09ec931134613b413982c709b2240428f88f50f0a221c31984f712de0e8c25c8811103604f44158859002202240e781851a0d1446480851f11ea24c442f805f0592050c5bb8acb0af602842be8083074613cc27884ed19c113f64ea890109e60c4c4ea83b70e5213f428882dd0d0624c448089d3031e00542a28d2f13ba02045b08c3102be06b401a82928b070b7400a8de90a8a) (q (ReplayFast.packedGroup 6 0xc02193c7630eb2094c14743218be6050c4c541a98352029a18ccb0d16c10c4e5e88aa508061afc4e342f385e62814296899085e714ac2988992859f3bb43ed8d4d08063d5a161c42b085211dc26a42b784e6268a154cc93139d02d634182d5016909967a181c712fe24c470d42359f322d9a116cf4313b608664dc89dd13a2277c75a89a283f3276c4ee86b713bd01fe084807e838f30ac4ee41c3937227744c58c2b15862e0a0afc9dd13a2277c0af89a282b71ec43ce8b971d150496119834e819b11fc1f3408ba0da0fb2043cefb053e1592030c1c70f7500fe54682fa800327544ec84d9019a0004169803f064a0af402b808710122c84425806110063ce428f808b02b60c0417d8d4306a22f3c09287e90431056e63e8a8c81170c9442580990116069436f9072824b28d450886210cce1072066c1250002021c401806113aa27644f0857f09b208d45e78f95019904964ea89d9010e01840008803007e27844ed85c30fd2200c79c8809046a2f3c343857f0a3e1364394879d019a1c145c9828b1d96009c46f835101e62baa066c917084a25fa045c80310120a3434482d9024a03346e782cf022e158436f832701b207e2043c0610002021c0e18fe30d86147c77382d3007e0c9415e80571e72212c0bd82a306de0b84045857f16d623c447b88f5155e29c44b8815b0e4639ac3db86d11e0225c42bf87bb0f6e147c607832082b7252c48b408b8002021c0e189e0810f022c4ec89d5000200fc3ff8e17086e24ec1168cc9055201843ff8e170ad22cc404387c906a2277c3f6826512fe23d46c640879e861ffc70b856906560e541ce836502b6276c4dc89dd13be22d44478c3d12fe021c4d142a980023984045d01100c3000401f8b3500c2212c19282d303320684154867b10122c8404581a7039e036c376864707a60032045c1a10332011c21f86d901160034179803a855327540008b35007e018442581a105a60c9415e82a913c23bb4773805713b21df428f857f16d623c455785c31e990aa6192813d1d1a00ac51e836506c6042c0c2803a84331df43ce857f0b861f74105ca6b16d50616228856480c300040308b35007e082c4ea89d913c2147c776867b0fd20612105c67b008e10fc36c86430c92082c426896301420f3c1948dcb007600341b28fc48417202433d828d10862d143b1406193aa000459a806113b23b9c776851f1f1a18cc7a185c30fb225fc4be88f512da27842bf8f931f4e2dac1548ce480c327544ec800106de2cd47c68ee7041608640308351007e04f446f40618b8615fc28f84d91e7e0d7c4bf897d1306375447a890112da247c3408b6b1a5e37e44df8a0f00c2017c3678cca853f034c43342198f3a082e0008b3513c1067e0cf863881170f4c7488fb8800300044ea40119bde25f2000c0110002082c18c8f3901163ebc4f08eed13b2276c2bf82190f6e25ac55780ad13b9086635f89dc8417022c00880011f82082c3618fe31dda0a7c7988f430b861f644be898112da253c6fc8a03146a0b0c51d420b841600fc00083310432001c2cf893b032a409210cc0110416000401f83311d3a27642e18fc10116275428f89db0f02002c0038eef1bfe1ad4609902502f606540ba8e570d9236a423f847b06a23ccc1b58265007225fc1ff89271202086431b86631c86108a105cfc1011600441058f391e621b0c7f18eed13c215fc3db896b155e0c4a14fcfe30d863f04777829f056e0c4e2e18e8a856f0b5426c851f1dda3f044be816513c10a7e7f186c30afe2782132c5c304c9086626c87810a2618dc3328ef4841700fc00083310116082c06d8dcb034e122411182470f99082e01f800106623f0404580110416275410c80d3204a2a340d28da904620d446ff87cd0ad2276c3c089d90a3e1e2c52480570b862dac4788aaf04cb3d0c3f04219834e0c040148025151a1502105c03f066218e40cd893b039e069c6ff847f08ea03642ae829f0019022e01f80010432022c04cc203076e3b2438e803b01b20c048098d9e8117000410c8319002200fc1db83a30132036c1e88313006e022c1e5806904161e2c15b878f1ba20bf414782651cb1082e1db83d1006e036c04583cb00ae3b4c79c8da10576112c18283eb1b7d02661d1803f000208641db831900223ce4006845306ee345c01b8569041602640d2828f0b7631941ed8d9f08fa25a41f483fd0d0e09943c58a4900ae275466983f189b22c421d1c03f000208641db831900223ce416a85c70746036c1e8803701160bcc76983cb0c72368402b83050dba112c7ae83eb8ad227547d78b6b11ea25c481189e087a3036c1b5803b0f5a0bf4274843085e7036c01b808b07960ae46e58c6505e50f2e06d805519323422045c065011601521d1c03f000208641db800d18020e8a1dbc71f04023b221d1c4530002086418c803f06ee00dc68b80990b7631946cf8ecd08fa1c144b483e907fa37a47698513120225fc57c89e086ef00ec1b5904f004e3ee215bc0db1b3e0adc22580551932159a189ca8d034a08bc6e541ff866207fc135cdd100190866008803f00020864101826b151205e418981b904b6097457e4313807e18e4196832f09d20c4c530426b807e0004008821904d6080c0c8819520ae395c1bf847515220c4e643811684d7080c00383311b523a7418080d3149a) (ReplayFast.packedGroup 6 0x27c2eb85d9016a082401d81c3066e2edc128825715ea1d6c3778e56866f0cdc0698d430df61f0401584cd16522bd219bc2fd0606367c1268af48387176433d88070f6618040e18bb7047f09443b04209816a000404f85d90bae007c33d88071a72213401d81c3176e09443b08af50eb617ec37d80d30aca3e1c22b800b1a09070e6c481c301a62a5407c8e0c838712f4181859503fa15947c38d04816b007c0008d89013e17642eb88070cf6162400c80b500760824776828315ea08fc06985950b760cdc5db812d01fe07840ee86b5058a05ec0e18565085e0d5219bc01f0002362404f85bb100e19ec2c48019016a17642eb803b04123bb41418af5047e034c2ca83370d6a1594181842f1f0e095432681e102f60b140e1835593aa1dd44e989dd0f8a1c4c34d893d11fd070e4f089d513a21fac0e14337900e03fc12c830284131b64321409f803e19ec0008807013e082401c84c706d60d5419b82870b2a153c37d8c6b06db088411582fa86ab131c33d88070b120a1c2ca854f0df60a2463542878c363df42b042098002007c04f8209050e0cdc1aa803b06da16442ca854f158212e21b6c80714ea0db41d1819903420f7a209ca7503fa07cc1efc44700190db66cf832f099a12521aac3370cf63624403803b0f660d5406986fb152a191c07c89631f0e0bec2ae860b1d5d0cde00d867b1b12201c2a18d3906aa034c0298c390df62a54059864701f2258c7c382fb0aba2edc1b582510c1e1d82143c0010cf6201c2c4801900760a0c57a823f0b2a034c2b0423f850619ec37d802b01fe067466b81dc8413201c21f86d91f0e3f4459e83df099a18542a188a6813f19ec00080d906a9021e50e8a1114723d5c01d89b7133e13641f98629046e19bc0078b6709ea2f1449a848b0baa236c206401f8002021c010805b137209a4000802100b626e4169880b003e17642eb85bb166a10dc00c8e13016a01244ea809f1eca3d0c71f89e104120a1c131892906a208fc3f142879e86136482388eb0fce2e8c4bf89811202253c8078286841327543be8f430b663d9402481b7060a0cdc104836d04c609841a887e312fe25f4480896d09b2411c14388eb0fce314a1b6c77d1e86136482388eb0fce2e8c610897f0d7209f64808286813f027c13e836d04a23cf41ce815510cd0db61cb839502aa094c12688670d5909f61b6872517960e5204fc373066e112c3718e6c810f000404f85d70bb2021c40584130bfe16442a7803b04fa40da209c001010e202c70b90110002021c4058e17013e17642dd8413086e275477689e113be1f9c11f8ba2886f104416d81570a8636cc341801a883b040c1ce4413810e027c09e80010bb2175c83088de846b202c16d85c8810f000404385932022000404385930a9e027c2ca85910aaa155c2ec85d70b760eac11a8d9f06ee00ea1d5c1fb10ce1ac2043c0872022027c2dd8413010e00043fe87cb0d6a3d0c4ea89db083a25fc0e38bf5075510764ea892713ba277c43589d28827021c00083ed868e40421d5c829141d0d1e3fe808a810f027c2dd800102e23b8404389e11e863a2c11a897f1302046c4808931129e01244ef8cfd050e1ae45ba89ab0f8a26a2143ca190f8a283211ac9e11dda3b841c28234810f00040b8809f0bb216ec09e80871f0e156c21b836b1e7a0ddc35a83051b3e3e347708e8b12fe25f4480896d18820eac50e423f92fe240482384d91ff908d67a6897f12fa24c44b6844082e31ff41a387ce813f000404f83ed2021027e20e80010826202c1f682350b22153c143801b162a05c41438569047e0d4404f428785b21a0c143819d08220e9e00c81e2847f0ca44058aad1c460bec110896312521e3c32442358ac215740698f87031e1e3424d418f8836297c323417185a6384c0c7409f9dda3e344f081711e863c5c3f3809f1e2e2eac26c8a1882e327847c68eed046a01247a189df13a60e143f384b702e108d67c689e10092277c4e989dd070a26e44c589a30fce0fcc5288d73013a003c11a892f126e17544b6888b18820e9c11f441d80020fb480880010826202c09e841d1b9e0f7c14f845109a6186c30a81550f1a106c015429f9b9e29d481e829f0abd107609e85950a9e219c0fd8f751f7a1564203441380020fb4808841d00020fb4209844d0012036c3e98a750ace0dac2c8803908ad113600083ed083a104c238855d1f0e1134276800b0332146454944ed885e27847768f4313be277431486b90d3624fc4a0893112e611062208cfc889b00041f6841d082611c4049844d001911c600085690b2216542a78471097306842a0447193c23b847c689df13ba11c45d5444d8ac215747c8844701a6113420d868308d614643c7878d0036056461c80b688270004209836b1e7a1b948184413827a00043e98e8d1f7212e4006841301a6219c07c81e68973114c6e7854f09d23ef223dcf430fb511c64b8893108cb29444e94441950e3c7a21bc4131f72090418186a714d1107600083ed006e03642b085670b22153c4a88f87025211ac808841b8c9a08c4323440981b23a521bac37d01b21f4c1ba437d806a00dc1be43ed8ffa164c5b483ed1c2e0cd4531847b1502186c30a90450a860562201c0db007601541bb810910e50fae4978b6687a7120437f43d18ffe0f2e3e48e16874740940698377a0a2)))) (q (q (ReplayFast.packedGroup 6 0x1c7c4f089d313aa276c6538bf480fb00fc07f801f0002362404f8f39100e02d42dd826b06a2094412d825713c21e7403e86631f5a1f744bf897d124e25b40d580f11d5d06ae331803907fa1ad462083051eaa372c0d589d3157e27520d5cfa307ce06aa03ec0011b1227842dd801b1e72201c3b0875b0c0e180435a87b300fa372c18283130fd63eb459d89a686271e743ee8b1b188109ae05a85bb007e03fc00d801f0002362404f8f39100e09ac30384cd0bf6180418980390f6636dc03e800917f501f664180b3187201f4084837684d702d42dd803f01fe007c0008d89013e3ce4403826b0627198c17f89e11f5a274c4ea81c703e625fa17fc201025a1ab2135c7610eb2093409682098e5e0822096c41f18c502d601f80ff003e00046c4809f100e04b433180b506a2278413580f1895e03c2135c3511d5e1ad414189d313aa07cc13589d0816b04b4331803f00720ff407f801f0002362404f8f390fa6044c3aa8f51016a3bb44f089d313aa07cc4b889d10fd60bfc2b4831285ff104c13081b702ee0c1465387b883e7249c4988abf1e1d044e40382870a9e07cc13f875f04c213a4089412d807e03fc00d801f0002362404f8099095e04b41a880f193a226e471280f084d725fc4b8879d0fd61cac66e87da835700d401c89690dbe00340d58f44825b000404c84cd006a362440387d3012604b42ca860f0c1601f405987b2825b104c2b080d3005609fc3ad8261024a044e0bb81b6816b32bc4b4800c8133201c3b0827f0a9e0a1a01fc0ff013e007c0008d89100e38fc09680b502261d0c04c836b0fa60a1c2c885951b3e00fc2a040998e7201dc3a1803703360ff4393812901323e8c4b48a591b3e00346e8854e8227000400f809f01fe02d471f812d02261334263803b1b3e036420483010b2a153c54681fb15824092089cd89100e044c135836b0fa60a24143875f0b2216542a782cf84621502135c807006e09ac0948a590c3a16442ca854f0a861e645608541032a31fa135c0d905120bf412083030ebe0cbc2a78a852089044e04c8fa30506367c3af8fd104d60a3a05ac001003e38fc0968807016a044c3a1836b02521e3430e4113816a000400f8d89013e38fc09689e106d6036409482cf14b2044c2a7822b04420c02167c0ff013e007c0008d891c7e04b44f080b506d60d443318749081215a42a782ff13a627544ed83c51e2a27444b8897f0fd60b3a17fc1fb0d59044e000880714b218743af85690a3a1ad44e889d313aa276c3f5876e816b000400f8d89013e03fc71f812d0cc63ce440380b50e86066c143856913c200ec38e89d313aa276c1e28abf1256209479440b58002007c6c4809f01fe02d414480010226131c01d4113800238fc403875f0d6a0a0c4e989d50e5e04941ef82ff02260a1e14385430c29044e2ac803b02260fa44ee87130a36276a1efcc5f150a002c01d837d87f6044a141cd0318c502d600f80011b1238fc3e9812d01b202d400080d90a8605343a881c38482153a096c0ff013e007c0008d89100e04b40e1836b006e0364141872706fa02641f18e59001a37842a78d9f1ba10a0e75684cd1b3e0c0472382270881070e000801f100e04b469c80ff013e36243e982890386066c01d84c718d61c74143872f0a9e01e43e041c398961d6c6cf8fb90e021cbc1189024825b03fc00f80011b12201c14187b3025a0dac01b80d90ac2159c2a7860b1d5a2a7c39386a904560c02096c289025a066c01d84c718d6070c143436d943a28d450889cd136e0db44cf43a3943a28d45fa8a1086db13644d9428381fe006c00f80011b12027c79c88070a862784141835106d600dc06c814d0266158405985690b2216542a7807d15823744631830504561d6c38283370fd627d44fe8c2d13ed0cde3ce8dfa81e327544e9852101e10a0e141828986da0a3a141c12d033600ec2638c6b0c2a070e2a784e91779066e01b83750e4d04b67568c4b098e29fc1aa40ff803e000440386890b1200640cd85d70bb200ec14180ff05aa1e6c0f0860104ba1d8207fc01f0002362440386890b12066c2eb85d900760a0c00c809f01fe0d445db812d0ec2078425782c513aa411c07840ff9b12201c1418689051203fc62583a3097a0c0c100872e8337000400f88070d12162400c8d89038600d414183df05aa07840f1812d036a066c3e9833687bf007c0e18283006a000440386890b12006404f8d8907be2edc09680ff1896077411884418a9e045c38043df803e070c00088070d12162400c8d8905061a2414480ff18960d541d1c0d300560494820435592a21582144c0350072096466b830305f6077406980f88387000400f88070d1216246c481c305aa1e6c144836b0fa62ff40cd8191066f153c1ef4289806e03642b0854f0c160a2454f41c38002007c40386890b1236240e1836b0076131c14385950a9e0a2463582270413049417d41c3803e000401b81c30e4e03643448d89100e10242ca854f05121d6c11381250601070e000801f03861b7c62b40f193c227544e889d313b626e407883f3078a199c70c41c38002007c0e18351100e1a242c4809f1b12315c144875b0e0a27548238f3913c227544e889d313b61e7456c87eb07e6199c60541c381b2201c34485891b1204e63e980b5811e04e40a584bc813f000400f88070cf6) (ReplayFast.packedGroup 6 0x5c623d897d12da135a09cc001007e0d4405f89e11f1a3b8409c814f9e7a1ad437288670a9e034c2b085bb06ee052618283128273000401f80f186d6176407886e518ad03c67ba854f0811023e29f801505ba42041b58039011d027e3368cf281173cc47a1808b0f3a1f6c4be898112da253c6208f551fce0c5c5f389ca811728d451d8a03139a0fbc4db403f803e000401f807d007e022c808408f8a7e1a3400a858905ba36bc3098db2811700fc000801f0ffa022c61e822d010f27443f789de80fb404429f87fd0b261f3c19a8a630992091201fc001003e14fc34080bf007e03c400b87b3010e00e46d7860d0c0a29d403e408781e200fc00080bf003e1a0404781b9013e00ec2eb87d3010d023e00080bf011d03c601f8001017e007c34080f1006a024407f80db00aa01fc1bb40ff806a00e407f800d036a064c7a240ff879e191c20d86b50a9e111c2dd8ee11d1627844be896d13a22a1c4dc40f1803e000401f80bf0d02023c04f803b0bae1f4c07881390326022407f864d02ee0f64772802a82732fcc07840ff81120492078c0f90ce9027e05f85d901b204e2047c04f0076175c047404f8bb20dd201fc001017e007c340803f009e027c01c80f100fa002406d837704820c0c1a780270a9e115c07f407d825a07f417d830300fa034c092864881e300e41008db704ba03c457f812c81e303c4614412d9a0a03e61e7800c81e301f47a2409f8d0202fc02781b9013d02fe2c98170813f00ec2eb87d3010e023e228829f0b2a0eac2a74087811e027c05a83cf07b21914043800c816b3834326409f9c1a1922047c08f0c9a191c04480f8811f0f3c1ec800d00fa1924043cee50dfd01f64b1841f01f1013e06c81c3081100fe34080010a7e00542c482dd0ffa00fc01a8db30c121f4c0498f1c807f0a4c0dd819302ee35e40f1401f8002007c01f802100b626e40a48268807f000400f803f009e212c19282d3057a021c04780191a860c04546868900f9023e20882350d12006a043c80705a6021c1b28325109610dc0cc81a11a86153c0d385651f0e10fa043c32514960e5c0ab8d42809f00fc00f80011b12201c027836506c6027c04389e1007638fc4ea80b50e3a0a0c05f808e816b34347ca80f0813f0004403867b0076175c04784a5013e31ac37786fb0a9e055455d408f898e175c3b0828b070e153c30d404f803e00046c4803f011e00d413d804f010e0db44ea80b50e0a1c7c68680f19dde274c4ed8abf12462a8458540b5803e00fc047804f0002021c01a827b1b1227541b68285100e03c433182ff1dda02d435a8173072a0b140898713029e04b40d681e504c105ce35a832909d211d407f8261035a3e540a7c9d3029e276c18c8abe829f2fd451840ff85ee159205ac2851e76133405a40f1850a201c6258761016b0ca481b86070c1e104c17d404f850a0004403867b009e2bd412c8f20811f007c0008d89007e201c0478705016a021c00d89e101fe38fc0cd803b098e129438e8eed01e21ce43a280771a3a0ca41ca82c502260bec0f289d5025b3bbc096893f194e1a72078c01f00023624047803f016a201c043801b01fe38fc0cd803b0e3a3bb477784a513c21c1404f8c6b0d6a03c41ca82c50226053c49f869d03ca0bea0a7c93113b6299c83b812d93b6299c0f989d282272db451840f189d2157205ac001100e19ec208801900fa213439385d7094a027c57a8c6b0652310c37d409f8516153c2ae408f803e00046c4803f009e021c00d809f01e203fc71f87d3011e053c01d80bf0e5e0f7c79080290b2202d205fc4c7100e02fc03b854f088e186c1fd8155209600aa07fc7b50bb20722078cfa311bd027e000804f1b12201c2088e3f0fa6027c047814f0076131c3b087590516153c38080b5888e110c1be409f9c7e0dd401d84c705061d62043c8070d1205cc2c48018809f0004403867b0822006403e804f099a0ca40438e0d17e1021e26683290dde1bec3a7854f02aa034c6b0810e809f1d843ac828b0dda1bec2a7832902aa034c087861b0c3e0e5c74a807b009e175c201407d900e0b643088d50807f007c0008d89100e027c79c80ff007e01f4043871f04b2097c1298eef05f60c146cf832f099a164414385bb016a198c07840b59e72201c69c8763048a1ad428e80b50259021e000801f100e027c07f807d007e08dc6c48f39010e0d4412882570226198c1db8eed035613343a48d9f1cae08347e3817b13c23bbc4ed89d313aa2a74491892b14e22abc550882512e6096c13587d5161509ae78c849909b214842ea831b1bbe296a12dcfad0fb906ae00f80011b1200fc03e809f01fe201c043825704a2044c1db86631e723abc35a872f025a06ac2dd89db13a627541e28c6912fe3eb40e341ab84ae06ac6e58377204a08c42a786150c36150c7be41ab9b3e0bd427484750abd04b67ab83a28227312c3ad8d9f1cae372c01282ce810f3ce40008099060a367c26681130b76021c33182ff1dde03c677e89db1f5a274c4ea83c5038e412413e897e810f000404c8d9f099a201c69c808681330bf417d80d301b62a348124087807200d479c8001100e1ca42f180990ec21d642dd824d04fe04b439782fb0a9e0c14122851d010e02d64e989d5016a299c62840b593b63eb41e290491bb901f601f801f0002362404f807d0e0a)) (q (ReplayFast.packedGroup 6 0x1bdc08083db0332069a249c5bf1ae10c76362831d1881122e007840c88ef1c1c04744718dc235aa10ac21505dd11ae52687d0842b299410a446985322b22231cd310b9a338a22bc4e10f4e17345d9444d8aea3752223c6870279110e29f86870af11106208880b19860b4c3cd413d8a7a005461e82dd027a00dc01a8daf0eae31cc3454437821a16da211c7a709261f6220fc0750a65104e20881570f6a072401b846a880725fc3f141599b5e00dc65886150c3a041c0ac43fb901614fc18343ef89d20434327847d075e323401543ed87da16fc574898287db1fb438585bf0f4e1f621f3c79d0e161fcc33585250746170c3b98bb287c718fc46943df826a02e21dbc67b1c050eae01584730a090e8e6e38b0a85cb14d41724395931626e44ea852300be31541c14387860a02621c1c01f13ad0df62b589d686eb27540a189d70fe222ac2b58ae686db27446d589e086ab0c0417d812f176d0d4e1a882fb069f30544e7434d8aea29121a3c4e113ad0cce4fb814313250cb618487bc819303247c043259cde2bb43ec431f91da3ffc5994241848236b417e431b982e273a18cc985104e0c4e4ec89b9131627446ab89ce85ff1e943d38a22827714f409d42158f9e1ba4602413f8ae204fa0dfca9b0e66189c10a81bf03150bde4348a27145e15ac50e42f385e62824297899685eb1ff4177c7cd0f960ccc60242cf96ea25e460b42c3826a177a14fc02b158e307214bc4d909f221a42b58a26852724946e481810d8225b43118bd5121e3804153831f121220e4273826c8517127c255861c850f0b4c65542858d020a0e29c8892817701d416b853d1d0e02ea13fc28f049a094417d427d8ff618ba13dc33b0ffe1f32135c7fd0f9a1f2c134c5a70c61098615e8da100ea2c9a12dcc951636407a0e6c8670c9e06840cc81cd1cd908fe0f7869e846f188c35b8edd16dd08d636f8b5b0eb508b60ce8a94843334cc4dc420f87b64092106c3091a6908261ca839b06520dcc1198105069905ce4e889db137205cc4d141fd942a1f1450441f39f6e18c474041d788d2118c2f841cf80b63efa0e1c5990dd20ccc3e841b789be0f843578477049a1d720dac01b016106ae0cb864883372b1c01587d1045e19220c7ca3b136e2dd450141779fca27aa0b8c06d02e105ce1858ab10e4105c67d2832d04460c0209ec13d1b65057e28782c2829f0b1c4c3413d82ba040c08385068277019c284413989d208c4584412d89be1aca08fc2d51d51045e2da845e81ff16647ee87cf0b6a353c28540618efe0182078d05b02b902fe23c84d4816b2a046df40998f3a2e5c3ec408b88fa0f9a027c04f13b501fe057801680fb1044405853f08560c1c00b405b83f61b7c356404fa07e0862023c7ff1c2d00fe1b2803a8043201c3448588803f000400f803f0042016c4dc880b05a6076c134403f8002007c29f803f009e2d2c5e78687099e0b4c2b685d7191e0e0c023404f800200fc405801f0a7e0c1c027884b064a0b4c5908ea303b60e7415e8a8d02ae350c180404f800200fc4058c71003e013c8088363101614fc0ed8e5306c60d9409d4055901614fc1838411092d013e01f83d12022000401f880b003e14fc18386810822005c02385d70bb236bc264860706520e6417d824d0075011e29f880b0d020c1c82c832906aa02d417d80d3079e258c0158e2303cd00fe000801f0a7e00fc4038687099e1e6c0278047041e34e42eb8b54809f01542ec81290c39011e0238001003e14fc01f8687100e1e6c6c484cf009e047c2eb85d91b5e01f434381d700761d843b182590411013e343880706a6175c2ec82ef0dde1bec2a780d30502041417e40478002007c01f8687100e133c0278047023e176402acbb7047e0daa023c68706a61764023404f8002007c29f803f0d0e201c3cd8d89099e013c023811f0bae36bc02a807d8f6602bc14085910aae254202ac68703ae00ec38f8760808f011c36c82ee807f000401f805520221ff42c983310f9d015601f807f00aa007c00080bf0132022403e8d9f0dfe12e41138dca80fb000400f803f00fa01fc02a80990d6a02fc770859108ea15742dd808a81331a0407f408b8116277a02ac001068e026402a80f11b3e1c0c0128dd1059d03c62c8844b208a2edc1b582570d65026609e80550dca153c72b82010d4e41141b5407f80fa00fc03f80990662404203fc07d007e000400f853f0d0202fc770807f0b663bb407f811709920f6421680f1002d045e6cf8bbd0dfd03fe3248647033206841ec81ce81e33d0c340800101ba0b5c01380290b220f644cd8297031e191c0db855d0d6a16ec71f87d904c225f40f2893d011628dc048c6290d39023e3368b748117268c336815e80ff04f47dc407d807e000400f853f0d1a0b543cd811b0ffa404202acf3d1eea0dac2a785d9022d00fe00f8001007e0d4402a8b3100fa023c03f80911dc2022a048c7fd0b261f3c3e58a6305ea2a0a03fc00100aa0fb203ec055003e01f40004055807e0d44000801f0a7e1a0405f8ee11f1a01544f0879d00fe05c423d856912fa10244b6836b0072095c1c287b9060a372c096800b1e8e0ffc1bb819701a600ac26483d9084501fe1a8814f01e1015600080bf1f1a3b8400f8681007e0d4404789e102723bb40b8856908120dac048825701fe036c6e5807f00a9) (q (ReplayFast.packedGroup 6 0x62e0b686650c421e042b98577037e20e449682b50c76062c15381a6837f19940c486cb037d069e0b6818b054a0da40d940bf803e16bc0d380650ad202fc4ea8cb309cd02fe00f85af08421f1c3fd87e5034e15a44ea89d9017e32cc4e98a4713bd03ee18082fb025e0daa05fc2dd0d1a00542a280bf006e00e41b58db301f60bf205fc0bf1b5d0eee3858d7c818b1e9c28f88f30f0a25fc4be898311ea2404482891f17fe25bc1cf80c30aa230241dd85f1018a121c472442193b2275400f85690b5e01940d384d90842275400f85690b5e069c26c843318021a2461e8cf913a222d47fe87f103e624044bf81c689cf2764210c9d113ae26e44c584db084110ce4ec89d509b2069c00f85af00ca15a42198c3d1316277c4e889b90ff2290a219ccf9003e30044ea84d9034e16bc2b489d313be2d3c2198a471206139c3fc89330d0607cc67e44e793fa28cc3fc8a4689b3007c65941a7803e275c4ec85bf13aa136400f85690b5e01943ff8c3f09020cac556835105b216c4083839d051a139c4bf8853034d139e04a84db084913664c589d5003e15a42d787ff187e12041958aad06a20b642d88107073a0a3461e8cf9196613644bf84e7128e1e9c3f1894b15563d0a273ca0f0fda069a26cc4db08e9135e2cd801e89ab14d425c85071aba3f7a14bc7e5166e3b820fec90111ea300467c81fd052e3fe225eca5515de315225dc203060112e673b8ea4896f192432381a11599126e03a84998b4a141a0d2c2310349095e5e987b8807f39a412b803e8913275c2b589d888cb1b74266875887db01d4285434b8d1214f463a43199ad232cc65b82a306323252198ce890a7509962d187ce84971f6412587dc803b274c4ea872904ca275400f89d706622764385866b0e5214841a587e713c2007411c434b803e115c4eb433189761fb42b5852b07d908e626d85cd0471076e400895713be1c2c3fe82a9139e021c198897f12fa24c41a581f313ba18a424489d5003e275c26d8857137211944e8870b0ffa0aa44e781db05aa09ac4d186b50cda0b3a244c28508c90d2e3fe82a913be1c2c198897f1262198c340868313a6268c585801d8ffa0aa44e787670c52277461d86e1010e09ac00e89b88663021c18d42a985de2b1c2d483350f9d0a562e6829484cb274c4ed86670c4213ac00f89d709b6277c2e6870b047109864e8836d069e369c18d425585a6202c3cd420b9a72405403985011ced07ce37081e18f96191c23e85ce833f277c33289da82e3051c4e8415f810e010a070c7cf0b52344a06fc9f9135a0c2c51040d595a22122036c06501aa037c01b8f2d00d9037e06a807501c200a441184d501be0aec7f68231002e1f343c38dae81bf035403a80e1005213546ca878f1b5d01b606a807501c201b4411806501be003474e8017032a0aec1698fc102e216642818cb302be1e2c3e6415f8d6a1ba44ed8265173a057a0b8cfc10f9e1f4447087950d6a1ba465989db04ca30d40afc2a91e8626044a789df0cca1cc2070cc07005612643e840df81aa01d441183cd07f2141460380df05763fb411880170f9a1e1c21440df879a01941698d951f8210a464286630f2a12bc3e68d130d6a277c69d8b9f063503564118065057a0b041d285070a12365460385ad079a319c0ca8795001a057c03cc03701c20d2a032c33101be1ff43ff87fb00f2001c004819f03c2019403682bd1ab636543ca8797005214240b883e101aa057c01c836a80cb067c0f0835101be07fc3fe87e500ca07cc02b820a834f1f8412a87dc833f07fc03c8009000e037c3fd87ff0ffa0194198819f04c2005c244837705fa069c65486e10f0e1e241b58647006e057c59e448981be0cc403c8051091111d64808ffc834f0cc418081a7004a00a411385b11bfd07ce0ff8079000e037c3fe83311ab600a401285b103e5098603c80df066201b45c682bd03421e5c603850683ff01e40048007003e125c53a8dbf1e0e07fc68841e180f2001c1988acf00a21f046ad407981be1ff4032833103c201e413082bd00ae350c17e8351003e1f94105ced313b227544eb89db0ad6346c3c0820a84c31e2c06f42558f4e1c2c512407984aa01e46ff86f70dc20cc40f080df00ca350c0d3878b1c250956198848901bd078603c8dff01be0cc40f08ac70dea01d41308cb50f2e083e322850c83c3083c03c8dff08ea078406f8dff0ff6095437e849988fe141212aca4d00ea141a0f0c0df0ff61ffc45e806506621e5c3c985390576098400c8175151a1b9c103825503c111d606f80791bfe1ffc3fe83311b520c04097878b057a09846c284750aba17741b542478a0a141c23f8a3c841f01e46ff80df066200a43c5826080f3037c03283310f86125c6af8079180e088c1234079841e05d41118079021612263c582bc80f301e401582bd1ab611f43ca864681bf0cc43e7848901be125e2cc801e89130cc43e687cf0902125400384491a2600ac244805118cd1126012810b1ab5037e19887cd0f9e120424a8d5f044e301c015820f021605d46ad406586620b5c39a82bb057a007c0378065092e088c01580df0f9a12043e740df86620b5c15e806f0e6a007c0328497057605d411187ff01be00d41038a4d001a00ac01b87fb08922e6a06fc0df06ee0dac17e449786623a646d4449586621f343e78aab158e) (ReplayFast.packedGroup 6 0x3c645a89d881171eac4f787af1445002603c8af302161bcc60381e10db62cfc27485690de21ad460080090116112419c82bd0102064400580170f220f9433b408b8ff600243b080790de6301c49d81e10db62cfc579810b020e040427485690de21ad404580f118023bbc03781130e4e097c12c837707320d4c7b281619faa06ea045cc0119660784777806f0ff602fc0458f651faa33e462c400980f21bcc603893b1802078436d8b3f15e615a437886b50ff600240b0819082273004777806f02260e740ea4113980232cc777806f02260b6c0eacf1312a23d947ea834f0377333c0664113858a0b7c089839906a23cac18081e5036b1e9438987e31a4a02420c8ccf913aa276c4ac89d282c301e43798c07127630040f086db167e3bbc579810b020213a42b486b50ff6131404580f108920ce415e800b002e1e441ff842881e3300465980a905fa0c041a881e505fe3bbc066897f12fa249c49e89db1532272466e869c819b32cc7ca87e281533bbc0378f651faa2124436897f104a2d4c5e7834f13b21f8c3ee87f11ed5022e0378569017e30f47b280811faa21b44128b5281030b5415e400998022cfc6598eef0216041c08084e90ad20ed40668b39082a131420c800900161e6c224808b010202fc13783191371022e0378399179e00fc76983011faa3d942f489d481033bbc03782df01660204049813312a23f541a78f6501aa21b44bf88970fc61c4c437407983c21fec3e587cd060a043403c862f08fa00ac55e8a63044a08bc1158fd5069e1d8c3ad8c6b0e0a022c75d84ff0b4632cc2e281bb0f36134435882c508323d943f181dd011b25fc451825c811711f4045801f099e16c203cc7fb0f961f34086821b00522a0404685a70b3a16ac23c875904a606d413d8065064e0b543cd851d00f203c40b0803701521c9c60882be80f301943fd87cb0b3a32dc2d38cb304f60d3c38287e312fe240447a82d500ca1f2c2d5806f0b3a30042d38cb315021f3408685690a2a144c04083e9198a01e402b8b6b13a901e612982bf182206440ea8727001a02c403c41b58ff63004659856903c2093c61f838b051a0e3c3cd8cb713b614747ea806f0c4221b4412889713aa13e402b851d118a14541f48081036a2f3c6c741b5836a151a127c10d064e02fc1a2421b8ff61f2c3e6810d060a07840158631157a298c115834f1faa1d8c3ad8705049e168c2c984cf00de300465b80d512fe1f8c10d8621121224bc6a089d28437173451040d59faa03520ddc21b03761c9c0058ab4849f1fec3ad8705069e0784268824f0b6232cc29c879b058a32dc3f1897f130a228c41382ad088e0c4a156cfd504bb26e44ed89a3030e1e0c156424f8ff63aec00041e18dd619ec3fd81e084370974127875a83df3ad44dc4033892207bc44a88e70066174410d42ed9cf6009c0838e48814319f4050426984d23012175c1571b0e3972134c33d1c9d06be45c826901c101be03781ae8283050444742b58ffa1622037c9d50f0a01bc4dc41e7856a079a037c06f208507ae0058d2283d316fc48c40c19b161542037c0c103d20b5c19d82bd00de2b1c13d41cd8d0207320f4c065069e076c0f587291f821da43b2801f1e7e32cc4bf890103d21a0467c8ffc83d3076c0f5872900ca007c65980c103d207341a48f43023607ac39489d50ece01246e289d283d333e40e6c35f053e0d0c19c40c180ca076c76980c113b2170c4e789d1003e0dd44c540c183b601943ff8b35039a2764659836f03d61ca44ea877d0f0a1da43f68c9112fa260c4568905127a247c4e78c0913ae34ac48584b31e8627740f480c083d7277c0f581ae84fb0cec579874b083a0af20f5d043105e1bac33d827d0c8d030640b8697107a22dc3b5876506460bb406081ea83d31d9c3b286bd03d21a720f5c76b0eca20d441e8cf1108222dc0f5832305d5073624a86e111722aac317810d03990da63e687cf0dee30121b3c06900190d7e37b888486730b5c52e43378db22fc2197c397073a094414841e78dc22aac3e5810d005608bc1f781e6856b1b9c3e58a8108fa11c2153c9790fb10a7e340829e854b191c3248c1112c607b62e284a50d59077e46687b6825f20541de881682531b6c4f086db18c61b7436c871f0d461c7401d81ed025204bc39e873b0e721b7c1a882a50eca1da43bd8ed51d2601d40878e7714521fa41af8a0b0a72077a152c6db18c61b64351871f0e3a00ec36e81ed025e1a94152830106cd0a9609481370e7e1cec1b2839d058a0a947ea89cf054e25c445182d917bd0a9e3ce86b5054e271c1878e050f7e1fa42b48abb14510a9e16282d90d6a0a9c3ce86b513420c3c70287bf0fd215a455d89ae854f26e4187895a854b1cfc39d81291ac507b609481370e7e1cec39c87050d6a13a47998abb1cde0424182835113c20a945ed81ed06520dec3cd82b50a7232cc1a589cf0bea142c15383b5065e1efc2b78a291c662822197cb1f12d50ad65ed8e6f05ee0cdc3df896b155e0a9c2e687e2854f1fa450f42a5865e0ce41b341ed9f5e2f6c1a889d913c2117419b41bf99ce144a0d3c071021a141a0b6ca630ff616ac5af40b78a7a0b5c03980b6818718841df83c71262136c3d38c1b0e16244442487d902da25f4482893d01861544025848f10322244471843d0d6e30cc54781ed152d))))) (q (q (q (ReplayFast.packedGroup 6 0x219c035801f0a7a02ea035c6e10db2001c773806b1e821b9435a801f1d12026c28e8d65011a01ec4f0408d811a279204dc6e10db2001c03586e50d6a3a246b78ee71e8205dc03d809a82ef1c2c7738a2f1e0a28441788db50b71026e4f283e713d501ee3858d6f00f625f44c0896d129e38140bb8dc1137d01ee06d87d8800f1b942a7807b000e135400f407b90ce026c03d801f00ea0b9204dc6e50dc628f4172801e80f71b942a788670ac216ec00f885505ca219c08180570dca153c800806b0dc61b8436c86b500f635bc29a84d30c3e1f94405834f01363e844e689bd191626ea04dcf4117d602fc18f89e080d71b9443380d30136007c744818510aa0b9426a806b1a9e12ea0a4c6b50d4e0c0c1808351029106160c2886701a61b94744856511c21a9c18181370bbd061643380d30dca36f400f409b90ce034c372809b0d4e159c43380d30dc6367c1bb8c65007607140c282d31a41026e04d9002838b33fc3718f131f7106ee19d8afb0f9a042c2b18ac7046229342408b3f0d1e16c20abc2b109f60e7c5d8413b84a23a8a093cef31cce079a077c5cd0556346a05dc0710b36141a05bc2db02ae07241ef8412812701cc16b801b0176024c07783dd0e6a2c8c15f4093816e0b5c29e8b99024e04ec04941b58a7a013c2cc83a500e211aa0d4ce890a0a141c75f83d7147903fe07f8689003e14d4403879b003e0b7416a819185ca234c2c78cc31d7d057634482d91aa220241468539069600e417c40ff809e404206dc5c313b1013e027801e81a32ebc7e940a3821208bc15c8344809f013c5f280a3160a1e241d240a581a20032051c04f01462f92027c0b5009e028e3c4845e809f1664023804f13fe02d43fe89fb00122804447897f124e07fc4de83b51d7e034c07f80a513f9013e4ee800913be02d43c480b50ffa1f942cc804703fe00247798505074a0ed475f80d301b60364661815d01fe0644051804f1862137c2ae85bb1e9a25fc49389311e1202963c186b71c39028e1d281ff0b32141475f8cc30146029405a87fd01b2011c069815d1b6506463848009138e07bc4d08f27012630c207fc3dd158e298c3e840b5892e007c08b87cf0a7a298c05a80fe82db1ff415440cd80de178c2fa8b43019a27940f489e8813b02744d1406180de3f540b681910bea387c03041918fd211bc4cb89eb05e607120b6cf2316c905a64f087e7144a283c4ce89cb13e214bc0e241619d8a0e3421b8eb0829f1e844ea411382d2280a078c0f1131e053c4c440f181e20b2c16489a681e326f416689a0819b01bc7dd40bf84322742054c0cb060502364c6853113d5022e4d089a5134e26bc3c187f10be902061f9870f169d002604680a900121a240f0868700360204077808a811b023456289d4810302043fd8b07015302344ea4081811a02a404089d4815303343108fd5022602fc004868713a6275c4e789b913161ebc1f985290f0617345bd408d82260024343868903c2064404684eb01510236046816100121a1c344801b0ff6055c16d81c90a861ed4134813505d5023600481610d0e07843fd808d05b605b43e5856901e10236066819109d6044c00486870d1202320c8c00902c21fec169833b04fa1f320b8ccbf0aa105b6378874b157a2b520b0c0090d0e274c0b080bf13ad058604580cd00ca044c05f80090d0e198c3fd89d1100232cc2758cf902c218841f98947052a15a445c8a2a82c313ac037856b17de1fc44788aaf11fa124c83c408b93a2078405f89d70116276c0048113017e1a244d189b919661e9c6c48469139d044e05f8346819b07844ed408b83c2276c0458081001202fc34489d11372268c4e789d709c21ebc234408b93aa002434389d303c2276c3fd808b16be15a400486871b1233e4600806f078a3d645b8408b817e300403780090d0e1a240f087fb1faa276c06689e701162792066cc01019a058450387af0225033650987af0199058660089db1faa01bc045c5210c420fcc4a38b7b0ad237ac0454113941626fc4f289a908d227d2066ca1713ce26ac4e0846913ed02fe3fd8ebb003d02a64ed808d9372268c4ea898b1366274a040c7fb02da2d1a03cc037006a1c9a004c08100f22bcc3fd80090f9e04145ee833f060a3a6c5af86db0d6a07847b2834f1faa02a475d85070a6a14f44e880cd19020232054cfd51dde0d3c7b2806f003e3004424883f12fe29c406682811a1a274c4ed863709963aaa040c0790db61fec0048b5f1eca3a6c7ea81e10de61f3c5ee80a900de3bbc00f8c01109225fc579833f069e020415a80cc810301e436d87fb00122d7c7b28e9b1faa078437987cf17ba02a40378eef18021de44548af3067e0c1404040a98a0e14e428587910a7a00646bf800b035102067ea89d5131605c44dc4009801201e4579810b0de6301c49d81e10db62cfc27480a9051a02fc1a7808b180201bc0f080811dde0582054c1e100f21b6c3798b3f1276301c60080090e9e1cfc579810b020213a42b486f10d6a1fec05482bd1b2a0b4c3c8828f007236bc0c840a99dde32cc600806f0ad2044c0da808b0152242441f886d19f230646868f6711fe29c4412821f0c6e41bc7fc41b59dde176c6598c0100de254413f837706020e041b282070f3600ec005851d08b212b41f482ff16f5044e7ea82fd06020d440f281b513b9) (ReplayFast.packedGroup 6 0x3004037851f16e2144c28a804900c20e7c0eb8405022a0f240a2887511a101266598e6f05ee01bc04a808d0f6e25ac55780491746286a046c8dd14d60c92024ccb312e2025c0304019803a0124341806900021b9443386e10db200644ef853d00e20b742838ea10f3639bc7738cb3101e38440468a11145e14940bb408d8ad21ad43bf8bd112d62abc41b4019803a012403480010dca219c37186e10db21ad400c810f0b4a14d40478507048e015c08484bb017e39bc770808d0136138404f40198032147400e804900021b8436c8ee7014e28b450f84571411029e36c86e1000200740248ee7011a32cc73780190a3a01a435a80b1014e25ac55786d9106d02c651283e7140d029e617877f1396115c4df4019803a012400c868300d2000443386e10db21ad463d864501620b64708879b014e078c7378ee719660e441c4808d18521dfc41b897d12da257a058c9d90db21b8400080691dae007402486b51cde2784659809f106e1da44be896d185e275a04fc04d106e25fc4be890112da3ff404f8529137e1cac4fa409f93121cac4c7408d9476289c508899f00a714a422b40498d060a0a00ec6b50db200043708e6f003a01247b189e1050a277c03789d713aa15d40464049803a027c370800110ce1b8c36c86b500923d8c029406b80de270c6a2834d1381014e38a810f1cde1f6c4be896d030a0402024c6e113c201a481786e10db23b9c024801d000239bc35a80530fba25f44c0896d129e27646178a2504ce281a029c0011965007637080011cde1b6405880f900a63b9c00e406192ea247c2f989d880a71b6437080690162027c029835101f2202c43381551fde1b9437186d9065230a41cc8d0505222c0c1268f870d65014e02980f901620d4404f806900021b9443386e30dc21b6435a8061065201ac0aa8d1505220934405832f1b021e64064406b80d6033200ec2f70039033617b8e6f003b277c00e814a80d70ca43f28ee702aa0cbc68a87990522093401c8d811d6101861a889d5037e01840668155065e34541628799052200e426982ed0c3e16ec2b4816900de39bc4f08837163601aa066c06f1cde3b9c0664061837e01bc7378305086e0414072839b058a1e640a88ee705ee17d44f0806113d105460b0861f093a1862072c04904c60a4401c803509a603942f08a5881cb01bc7738b4315162782029c6d901f2012400d80b100de0d4404f806900021b9443386e30dc21ad44ef815105b6014c0c781bf04120e5c1318305021203947738a8b1f1106fe0378e6f0fca202c066c2f70bea03344f5418f85b60ca43c3832e80a7027c16d886702a203e400d80b106a21b840008e6f00d21b9437186d9082216bc17b8cb3180233e40c7832900a60e4c61c8291049a101a0c7cee700de27547c48dd5106d03e63408351013e01a437086d91fde219c371832918520bf468280cf01f102c614286d90dc6219c04f810f00021b8435a80b0821f202c2d285350193055466c40b1809239bc77380b11476289c5768a11145e16fc1538b628163277c4ec83e713a5027e36c86e100d2000435a89df13c226e473789d10e16027c4d1409b938623b44f4408f8b4a1352029c10f00a602c2035cbd30f6d01a6034806b02361b8c00088670dc21b6435a809b0192275c2e689df0e163b84737883712fa26044b6894f13a2023c08041339dc239bc4ef870b0fb625f44c0896d129e0404336808f031e27e452a89f6820326dc4d58a551359032603a85a50a6a083c7d2409b80d21b8c03580dd0dc2367c0e489e100021b647708e6f0dca219c35a809b05fa0bec0808a3d019e1a9c20f8fa5001a01bc17b8c011da619143db83b312e227641f48901037d026e03580690dc61b846cf81c913c21b6477080011cde219c35a83511e26075410086a706d604cc064800d03ba3e9403a809a83bb1b844f080010db23b8473786b50c8a19041d983fd0506026a0eac06906a21b8c03586e11b3e278436c8ee1000239bc43386b50602040420f809a8393080c0cc8c291e8e03ea09dcee119663a2a034c06b02361b8c06e8d9f0dc2000473786e510ce1b6435a828705a6212c037905b1c260af4322813b00ae01a451e87e51016003418082fd05ee1a9c01f83b319660fe40fe897112fe1edc19241c58aea27520a5c9af136a26ac4d4814b1231061600e89de829726bc2df89ac821701bc73782d31dc20d3c4f0810b13aa15d451289ad0cda28944d689e913f21c2c167410b8e2a2912035c6e1000239bc43386d90d6a01ac2b484e902160f6c15e864505a61e44770834f18f6277c4f0806f011b1c2c522406b80021b9443386e30dc21b6435a806b042e366c32283ed20b6046c046837305a204ec4058ed30fca278417b8cb3180239bc41b8dd513a904ee1ce813b072d026e0378f3f05ee2c72046ce6f1dc2278404d85bb1966052c257808d13bd052e30d87890c2d026e037883712fa25b44e78dd313a101ae08d86e10002219c36c86b505ae0b4c6ca87910f1e1e2c770806b0936277c4f0808d095e056430a861f03d6327c0a585e0811b1c2c18d897d130225b44a789d50e62295433689ac80d71b8436c8ee1069e000473786b513c2277c79f897d12da27641f38df913a60a0c4ea400190ce001c035800109ae22bc03a86450a0e1e4415f407b86a20e5a035c6d913be)) (q (ReplayFast.packedGroup 6 0xa0430a80af029a054c658844300760eb413886fb07c907a60e380ab0a7e1a1c40381e31a72133c004801f086e16dc0128153064e18740f486d903d63ab4145872683d300941938e6f07ca1cbc0f4800b193e00e46368f13051107a62dd806f1802178401a8c651d5a1c140f341c78bd6201c267853f0d0e1e6c0f18677015e187425385bb0c3e02ac0378d390012007c64b8e6f180217840058035026e04c46828ead0e0a1c9c0f381c70dba25420f3c34f01aa100a055c1e30a7e1a1c403879b099e079c28480ab0ced079e403868703c614fc3cd84cf079a0f5c0f38443015602bc1728ea10c3a07a40f5c039006a17820f4cead0516115454f87270e7e088435841e78a1e00e42548eac83c7133c40386870a7e077600b8158838f133c403827105121d8a0a0c1c709d605041c141d79dc2007c08a41c7850a27520a0c4eb00de277c7a189dd13c21f9c2ba8bab12d62abc6be404593b21fb402789d70b7e01144788aaf16dd01163f686331e863bcc26d85bf0ad61f644be89050aa6154421a84390fda13ac037814117fe33940228012838b168c3fe87d704ca09ac23f8630802b01bc4eb89d516a6147c5b8890b0a8a00541da84af0859070646288ff15662dc20bbc57502ee34c2091c1231552376a0b9c17313b906a64108bd083031ff410a417f93be2e444ee40d981b20ddc2b08a730ac9036606c8a7882df0eec5be8c1a822b01bc08a811f93a2268c4ee83851b7611da08ac1c513ad04064938e5f13b903fe1848977104e277c3fa82b706e103362ba87f5111100ce4bc8d7c802303347798ca713b627743bd8011006614d46a88017134619a438980ff13a6133c221867707d20ed45bc40ff931600cc29a8d51134619a400b877b0e2614a407f8e33126a0ed444b88d31bce275a019c8090066199c33489d3134614e4183403393b2188c01989a31aa2057429c87050746274a019c9d900661fa40f1403393b200cc4e9898b0fd20402019c53916960b4c3f489b903c62494792401193b62774311877b019a262c7798ca713a2047c00889a3006627643fb811513a614e40f1892512da18d43db83b50ad2141208ac9d903c604064ec86230ef624944b68635091a1edc06d83b90b0a0464272871316a100ce4d1801713a21fac4e886230ef61c4c0b78f1101fe24bc4998925127a26046e486350d3602446158d4d02fe090c01940ff8e262d9c5c783e90886274a008c011058a047c4e880cd131627744ed872909d63bcc65381bd05aa26e408a89d901fe275c3f58713020225f46be4115862e188c3bd87f702862f24395897112e625dc49388a3061a250441386350382060463b827706f2226444d823d111a204408a83a116ae08fa008c11f13a2276c4ee8ef3194e1fac008868902562764056897d12da37bc39589b88257201c29a879a802327443f589a31de6277400889d1025626e44e989dd07e637bc1f5401193a21ec43438539052e1e6c09588070e2626e44ec8011122d047e4ed81e1038e198c4e889db0ef627747798ca70f62075c29c82970f36201c38989d901b63c4448b81f1139e25f42b7896d13ae1cac0d4811f1371075e0eb89da838f276c0e381d78cce274a0e3c9db03c20b544dc89d1194e1fac543896b155e1e2c0e385bb0b9a036c25889d6819b3bcc65389db13ba075c0ee8bcf019a078633489a283bb1a1c5e789d10fd6077440389d903c203344d1812b137237bc0f1c97d0159078616e82d703c5077629e826f0f36268c16b866903c1075e4e989db13ba188c33381dd100e075a0f1c9a303c304ac4dc41dd93ba276c31189d30cce07744e8853d1de6329c1378093134626e43f5812a83bb04f40ebc9d90e260e8a0eac687099e14fc3b1879b1c9605620e9c65d049219620e4c07711a506fe46d89810ba6122a0dbc4bf0bed06d62ba83f0831f1d6c635872683132aa448b41858baa378a0bbc16511fd05a64ea8a5513ad05862e8835b0fb90556072891a82a309cc0a187ed12a6255448f88270bee25942f2831506c1052e34085f8828b14a41f984e111aa23fc28b85cb010a103209ec5351aa22f3c00d80b682771ff42d185351cc904be3fe8b72817716fc2b584db0cca1fb41dd897f11ea030c27b40a38a7a02ec16e804f036a166422f83a51bda2934051834500ee08ac20b81e3002a137a095c1d30e55048e1ad8c0c822b1e0c31286370c6a0604097410f90ce12da040c621010104163ce846682031e0c14940f98f460832001c7f9000503ce3ce825a81df2f3c09e40e58efa04aa067c12301e50336010844681931c7c0db40a78fde31ba04fc77f0639026e3d1832c812b19940c4408d8bb2315a035c77f0f3d019e730804e801b033c006406180ce0032028c051001901264c989950f42267a00cc9ad0aea26aa000c00110ce038c37186e10db21ad4034801d0032012403089e10d0601ac4ef8411137239bc38589d10e5625ac5578d7d13ad01ae737806b07f626e44e8872b12e223d41ca406b9cde30044ea806b1016027a035d04700d60d44600806f013e0b640aa8397060a0ca412b8971120201347fe406b80d602344c880ef1329023602f84bd13ad018636c86e11ec50126773804905ee01bc73789e10f6e25ac557813a80930bdc037863306de39bc4f087b713aa32cc4ec8975123e25c448088f505ee) (q (ReplayFast.packedGroup 6 0xbc5eb82c900c6033427780c7005a084c484402f82ce063455280eb06ae1fac4ef806b19d200bc45f802d0e222abc063854b0fbd03863bf82af05660b1c0b389df107a248407041139aa21a2416c828d0a7a14e41d3410b8a9a2422083c057056605ec01e40ff9f3a0c02078ce890b3608b2022c045007903b668b85df0ab9038643c818c81ab034474b8d0a81a341ac3e5408988961b9c2ce8f5c8107163c204404d845e0842022c193033a00ac0528dbc807301343ec403183621c6c1ac8db880331b440d482e6802f14fc12a40038006050400f8019002e1a04169899b003a192432381a107b20f3c1b980890055005e340801680330064340801f0062005e00080168063000c03780308033007c00c4031807200c44f081d7144900e64f08ee1022a286a018c9e11dc215d408f89de8033000c4f089df009a00640018ee11de632444be896d006200e435c81688073288c2ba8a18806301bc1c287b68033007434086490c8e06840cc803907b200ac1e78f130032367c00682fc803300c400180188073007c2e28f788033273c00f8ee1177e27844e889df00de00e400c870b198d00e6139870b04c100c60018681028200c400e801f0c92191c1ec83cf01ba00d46088d6700721712018c00302821a0400e801f002f1924323896307b20f3c01a40038d02034400f80ff1e863bcc06a80e11ad218cc200806f180232cc0228ed301e2005c0018a1f135e28544cb89c514fa35f423185730aee25fc04188f5114624040ab80310af5000e1be80f11802286c4fb8a19135627044c98a1316de09cc0a181230ae2260c4c28151123e209c2fb8d0100060c546564045803e035434080d101fe1004076810713aa277c2b58a23008a270a083c10713bd03b606a868101a2007c07f89df080203b4083c9d5145601144e240ff882e1b844b1864703da1ac2076c545003e035465980e11ad21a040378c9112fe260c47a8901123e27545ff851f076a17c407688c4802727544c1891f12fe240447a8bff0a3e30241cf896f0026339200bccb31802005c07f8a1f142a265c4e28d7d14d62dda07fc7d914d63b4c03787d912fe260c480891f0be617c428984af07d2109c1da84f70665038607080d5003e034434087ff187e0f44195804703e6049c37b8ac706a215a40838f43180232cc3f1832f12fe0b6c21240e181aa034403788f9139d035634087fd12ae00ca068c68100ca03440fa804e81a31a041af829f0686034415d83db0f161f3a068c68106be0a7c1a180d503b61a0403280af039a034206ac2d30ffe06ec15e40d19e86273c6b48bbf069e1ea44ef8ed301a227644c08983130a253c48f882713aa274406a856b000609cc4d640d599660c82057c4170dc2304432385c507b20f3c01c8d67006901ce16b801f066201cc587873480b308ec3c186d10da620e441e889d04f20c5c02c8cef103102261b38fca80871334021407f87e6229456d893303a60512034c66f15ae1c5a021c5a1048900d635686b1094a1152019c0ab0a7e00d4264806900660bbc135809b0b9e1f2c3e689cf069e277c60285a90b461ea44dc815b044a01bc60080d514c2010c4bf87050fde1f8c2e689f8806702ac0198089003d00ce05589df0e16275c0558ee1006a12bc03f8a03136e09cc336803280ff39bc29f879b00fe26e40578c0105ae02ac7708d7d202227544c58523089902be055808880ff02ac03f8089850a404203fcee11afa27444be896d062e053a019c0330e6d01a605580690a7e34e401a84c900fe4044044818114c63bcc37e89b9044e0d4c043847b13b604044bf409b822e007a044c9cf0f5226e44ef815b01c229342748153034e18640378c010b76079a03fc0ab050a00740378141137205b40af89ce80d31ad401a84c90a7e1e6c05580690f663f248088285003a007c37f810b0266089c119881280d313a400b80350986132429f879b058a02ac3d9806908520ffc1d8807f083600741b483d280ff002c27485690d6a11240d2802b0582089c6d283530b463b8437c896706aa273c4f0811301fe026a034c4e90992022403f85b300d203841f2813906fd0226274800b079e0f3422481a51b4a0b0203fc07f038a076c59c407f8986132403f8285003a007c04485b680ff1be41bf875308aa259a01ac53f03ba02ac0ac803500fe0004808407f82821be201ac53f0f3600d430a861f00fe078a01ac53f0f3634e405589df02b213a460285930b52344c1b4822702b603ec01c8035038e1784057861c82b705cc4e741598a7e1e6c055815b0346185430e856900fe10b421583ad038e128425481591a72277c0f885a30b9e2ce20f8cee103fa27820d1c15b0a7e1e6c0d180171b2a02bc30f80ab13be16ec0f882ef0b26168c65b89cf00de30042e789b903cf010c0f387ef1a6d07c60558ee10ad2277c29f89e103e2128c14581fd8d5626e43bf811e83e3278477085690b763a2c3ce897d137225b43bf901f0f76047c1828d9903d3319401d41a38a7e078a0adc53f0f3602ac0f4842d002e365405789df0c3e18742b485a70b4211cc2dd8ee100de3e2c4f0802902b6047c4dc83171b46044c0d18c7883d3009c29f879b08fa3b0c30a8245015e078e65881c78a7e36ba055c687100e133c0e380ab005211fc19340ab838e02ac0f1853f0d0e201c3cd84cf03d2) (ReplayFast.packedGroup 6 0x1a1c28f852313b2262c4038021179e00ca03dc0171372015c4e98687003e02dc4ea89d70aea3004037879d00f625f46ea896d01ca148c55289d9131610444e8407b93ae17346be8c2b0e0a277421f8001017a0ed435589d917fe10bc0b8401780ae274c343801f016e275c2e689d50aea01bc3ce801713a22ed44e7808500f6276c050811b01ba02ac4c589d902aa2e12042c51f0a4627644c588071a7101ee310801713a2007c02b89d3016e27544eb8575180201bc3ce801912fa033c0b289d905aa02aa00cc79d162617342ba8d7d0fba30ac1258161103e23a400c83f1118a070447f83bf0845006631085cd0aea1e7432983f5003210f40ef85510da623244ba843a802f015c4e98687003e02dc4eb85cd13aa15d4600806f0f3a0dbc5e7801705a6262c4ec8ed1162601ec4ed8621019e05940bb87dd0496246c042813f0be622ec04b8971020901ee5e788090d0e005c76882d30f3a02840ec8dd506e600ac3ee8fcb020601ea05bc06f0f621f9c7ad87e90172277c4ec89b90d0e005a02bc01f13ae17344ea8575180201bc3ce87b107e614844a387c5016e07044ed88ff1202015c1da83c112da24144bf855301ce02fc3f38f5b01aa277c4dc867b1f96191c3768372817f17343ce84570f761edc61580be81ab275400f87b11ebe3d6c3f489d90172274c1f98c2d011e276c2a183b681731fa44ec87b11eb63d7c5e78687099e023c1f4807c816f0fcc29083f081671ec47ad8039122e020c4ec403793461ec4382828513a619bc01b89d901b6245c1d1852512fe1dcc23a40378a6a1f5c2838d5d07ba09040288a3d03ee065c6518ee2803b0a2c2f086188037150c00d80b7100e0024382803700f2053406a80b90f1e007430e86190e7a033473780b3066e191c4b185c50d6103362c7801e816700244ed89d30e0a350449989811eb600e200ec543003602dc0a685bb0bb204dc09a81311cde02cc120834f0fc625fc49889d3019a007415240cd9a82276a05cc14d100e150c05c80cd0f3503560a688070a860b5c69c80b9019b1d0c09a861c81931ea441b40c78e3a32ba05fc21d128902f64038001087e1d6426385c50d55026e00f85350ffa026a058c0a51f61023e4c589d513ae017c29185cd0369003617e800d0055022e29b8ea100e212e203bc7fd035d01ae06b8e948093034c06c40418c8e19241ee8193033a023c015402f81aa2f92016c6fb0dde3fd2002cadb12da0c3c3bf8299005e001429a802d00820abc02b85070ad23d7c5d34041800a0124017802d0f62404429a880b058a1e6c1428683003602dc04e402d805a2744002802f0a6a2b6c187877f05320a8c6a8813d013a2a8c157817b00ae2f7c29a867b09322a52002c9d9008225b43f48e050d6a01ac33d800502f61922002c04100d625b43bf87a3061e1fa43dd85691c0a1ad40178adb05322f5c1598057050a0a8c285850707ba14f405f867b10121344146800480d7276c4b687e90efe0c3c170887f13ae25b43f48e05194e1dfc3d1830f0f7615a435a8041005e2b6c14c82e102fa01ac15980570a16141c03b853907c2137c0648f7b004e00a40768e711a2e12ac6f28205025901ae017802d02f6061c031c9d10226268a020c96d00c601044ef406392da1dfc3d1830f0f623b9c3dd85691c0a11b435a802f09d62b6c14c8063145228b41428657000a2824341864902f60acc02b80f50a0e09b428e845680c725b43bf87a3061e1ec477387bb0ad2381435a802f15b60a64170887f13b60a1400286830162041c28583dd07aa018c0228649190e177407b406392da1ec477383851c0900be00f802e809300b44e840418fce1b1a017c9d7005e27544b6830f0f421f9c4ef830f12da1e843f284db0aea276c4b6830f0f461dfc3df86b515b62acc33d86470c920ed40bd84f717ae1474162879a805f1e8c3bf82990c423004484402d915a25b43d1877f05321fac1ab8aa50e1a00b401786330082012400f86210216284a024c2990efe25b45528a87115a0d5c016802f0c661fac0208adb06161c34075846d15be0dbc15182e100c61524024826d0bc6022a024c7eb06ae22b43bf896d150e00bc3198ca700c60a6407c870d017a2a942b485650d6a103c0f2802d15b61a242dd86330fd60dbc187877f05320a8c35690651ae21c147478931130a1764413806b0a0e25ec02b80ef009101ae29c853d1a820482031c2990efe25b45528a870d6a22b41ab840f03ca00b40178633194e15a456d830f0d5a1ac438e85c50a0a142c29e8057009334cc157404186de2b6c4b6830f053213ac5f181470f42007c56d896d061e1ec406f8a1f00420122017c02d0e5225b455288ad06ae1c340758a8708da1dfc14c87eb15be2b6c187802f055e20f44a186d5008213bc489404192da2a1c01687290efe0a6445683570fd62b7c552846d0e1a03ac56d802f107a250c36a8aa3081e1a5443c8167031a06f4011891512da2a9445683570e1a03ac543846d0fd61e8c3bf8299000a24242f1854d0b1500be712896d154a2a1c35a802d005e0b242b4877f05322b6c187898b004227544ed89d90a7a17b44eb81070a0d00be16487b109d638944c58021205500b64b68aa5115a0d5c38680eb150e11b4207877f05321fac56f8adb0f460c3c0708041107a20e441a8879112a213c43289df1242)))) (q (q (ReplayFast.packedGroup 6 0x26e47b7807500e600ac4c581950a4e05e40d681b90cc206f41fb8063028633340db401b802e001c4ef80010022003435489db0e0a003c4ec891712fe24c46a089d30a7225f44b6877b0fd21e743d885690ab21eec1828301139e0db4002880d1695003600c800113b61dec00b800713be004400789d90fd2036c35686ab0896114c006802b1a52088c11281fb139e006c01082c10ad217d40ae80f28037273c4ec87e91ede01844dc85f5000a05744608312801b005c00389df0002004400c86ab08a61ab400589db0c421dec00789d90fd21e74071859b0036273c00686d10da620d400e816302ea2d74010807513723f542fa8849037a419403140218a16141c29c84de803b166c0128205014a17742b0401b839e080c1618fdf01610066005800113b61dec00b800713be004400789d90fd2036c35a8c630b3603b4351800d139e034c0a4400d8002276c3bd800f13b21fa406d800713be005c64589d102ba0a1c2fa400b802e001c4ef800100221c740068431209e422422886dd0b3615942ae8a3d01a6091c2858c9f0a72002c6bf400d802e001c4ef800100221c7424289db0c421dec00789d90fd2036c3ce89d7068e15bc0068ca10d56038c35a8e091c5225ac55788c715d6092c2a982e90096047465d400d801e27644eb856f068e005c00389df0002004438e848513b61dec3f480db0f3a10bc22784450aa2077c48288c90da225f44ba8aeb0f760d446968305139e016c063800c8003003c06d89d9000e277c00b879d050a274c292801b13ba000400c84310e3a275c1a386ab1bce15bc2178dfd11fd006600d89dd0002001c4ef843f002e0a144e9867b001e27645a28021003a046c00c888500ea166c14383270f12141a010c52513ae25846f38705031100764dc877f002e001c4ef801b13ba10fc1ea8001066e19ec00789d90fd200740788e890bea258c0d5822f01fe273a00ec9b90efe005c00389df0036277421f83d507ba000419b800f13b21fa4076801d0bea258c4e786ad1b2e3a3c1948e59006d0076022819d03260b0c2ad802b1fbe3ec200dc00f13b2005c14289d30a4a0fcc00389df0cf61fa406d879d0c521c4c05683a312fe25f44c1866f120224c44b6893d123e268c2de83a90cc212d408d89d7137203c40028c5d013e20f4011889511d205ac3508461085e1214076400f800e277c00b879d0a6a201c01889b90efe003c00d82850df6000401689d30b4a27744c5819107e614a4283862913ae0d1c08481030b9a1d3430f8b7b03d6131c0f48fd48037003c018800713be201c00b85350022318c36f85a518f6141c038810902061d3430f8281098e1cf46bf82750bc204b400581eb18ca0812007c00713be201c00b801b001e052c267802103aa00443ac871d00a9003e00d80311372001c4ef8807002e274c1f9800f0c8e192402083b507ba0f544b189a30cde00cc4ee8713171e24bc49a800511b6273c00e87590eb612bc114840b011614a44c5401d8c8e0f741ea80330c92201c29a8079006a39dc25c85071d9e040c00e4035845e08a41aa82fb06c6063a019c0350d5a0334747806b03560232007c9d30036001c4ef8807002e0044019800f08ca08d4015400f93b6199c00b800713be00441f98031137214d42f1879d0e0a3a3c31e892f126600144c089cf010602cc4eb83471c06354400740338a6a009c01285a518f6141c1f084df021203f4081800b02fa28fc73682fd003a04dc30c401b806226e400389df0bc6005c3d886630d1219ec34381c91346276c00889d313ae0d1c2e6800f027a3d6c4e88c4f139e006c02d8ff50065006e00d8e8e8067137402d8e770fad003e2e683f30c42268c0c3877f0f3a02744c5800f0a5201fc034808116f6138c02e83c307720a744918883023201640e84031800e277c40380170a6a1e7424d820b131600644ed80110c42318c01886630d0e07244e989d7068e14a42e68de716a223fc3828905194213742178aa70fad00c600389df002e14d424d80190022318c4ed88070416262c2f1879d0f6204ac12a82d51eb627440ea804303c2268c4e9802b00620fcc29482350e0a3a3c31e8111126a24cc0df40198cf61bec25b4007802e1ec439487e720220a144e983e713b214d400389b90236126c04984b91316068402989d7019a0b9446983e3007a357408782550466089c7b78b0501f63d1c17d4007802e1ec43949011050a274c1f389d90a6a1c2c3f3879d054600644eb80cd05ca234c1f18d5d07ba001c3ed87d90b7615842208051147a03f41a781f7035604941a940078f621ca48088017050a274c1f389d90032275c46983dd05ca033433583f312fe25f4498800502fe273c003803d009a365a00cc0170f621ca4808828513a60f9c4ec85350cd60fcc3f3879d0a92173427083bb00a625fc4be898b12622414002808b02fe273c01486e51f7a07ec21780350aa215a46ae40178f3a1ec4037801f13aa275c2ba85cd00ae274c05b80172022277c001868107761c2c08d897d013226e4072831713b20fec4e84017803e015c4e980b713ae17344ea8575180201bc3ce8017137201ec4ed862100662c4c02f89d9019e13043ee824b003222ec0c28ba51039017e4ea80330d0e007c05b89d700de201c26780211316023c02f83e9097a01f435a81d4804300845e780aa8067) (ReplayFast.packedGroup 5 0x1f3c2d489d8800b00044f08065137200244ef870b000a1f9404387ed079602d419589d906a2275c689836904ca1e9c2e689db033e3bbc4ea87e31dbe25fc4e983fb0201001600089e100ca26e400489df000a1d943b4806f0f06276c142816d13a6276406d8fe0800b00044f0800913be00142b48007030211ac06889d914c61e2404489d709120eec4ea897f0a0a24041eb800b8b7a274a003c00113c200142b4804713a201944dc800913be1c2c779804f13ba275c1a380390c5225fc4248931053a0a6c52889d3000e067c008818316b1001e14f86810052066a002c00113c201944dc82e10012277c003800b13ae0d1c00287a70b9a0eec4bf897d126224f400689dd14a233b421c89d3053a0a6c40c8815112221f40078c3f05ea27444ec80110c660a14009401193ba277c1dd89810e16276c0fc816f03de30940d9400f93be1c2c35a8ac70122067c54b8c32801b00044f0800700160d1c4eb85cd0012277c1dd8983123e01944dc82e10d2206045268d5313b21aac61f8f7900562dfc4e8849f13a603144ea85ab07ae120a005c009009e125c5268efa800f00044f0800913be10bc002801f009e112c0e1802a800b275c1a387a70b9a03041dd40018f3a005c00389df001e276406d87e90002276c008877b0c42002c00289d7068e15bc006842f0b8a1544486890511922404424897d12ea16f457589170f76274c17187050a72273c02d8c7b0755003600789d9000a275c2b78347001600044ed86210ef6005c00389df00221fa406d879d001a273c00c81fb040200ec088801b194200ac382845b122e02644bf897d109225b44828c2f0aa61b4c02580e91d65006e0058017000e277c0008011001a273c00c82010076080c0fd800f13b200144eb856f13b61dec3f4879d0196006c3dd830505fa00fc4e88317137201d46ad401b801e276400289d70ade0d1c3f4801712e225ac4808aaf118e16f459789d3021a042429c850680331ac43598c63025202a4747400d801e276400289d70ade00044ed877b002e001c4ef80110fd2036c5da89d1003217d4006828718c61ac200cc15d1aa20b64146871f0a720d2a006c5f5151a0a1c1698ca105761c141c34005801600044ed877b002e001c4ef8011001e27643f4879d0f6200640068705122e25fc4be893112da35044e98539000a03b435885691d121eec0fd836d139e20241838b4b05a617d2002c0170002003400389df00223a3c354801b1cb2001478589ce800b005c000801b0042001c4ef8011001a1aa422989db0e0a003c4ec891712fe24c46a089d30b2e260c48f897d12da1c7c310877b0fd2036c00283110ce6)) (q (ReplayFast.packedGroup 4 0x26e47ea835c8007275c2e68005139e00044f0800913be1c2c064897f120224c400189d90ffa002c4e983f30cd635043e2817f13b62d044ea400b800627644eb85cd068e001400089e10016076c14286811faa01bc0578ced13b9002e00089e10012275c2e68005139e03244be834713b6188400589b90f06336a005c00113c200244ef89d713b605bc0cf800313b2173400289cf019226144138981129e25fc4988927068e1c2c03b81c5025e277403789d513a230546768237014e030c150818a800700044f0800913ae173400289cf019225f4482897f12020d1c4ef85e30b7a34ac4e9800313b6003c4dc800700de275428f80ba800f00044f08009000e14e41a08631180e2b4a003c53900d9000e4eb800113c200242e68005139e03244bf89010b7a274c2f18983123e23d41a382850d02000c4ea811b0025001600089e10012277c0028027004a001c00689d90022275c1dd897f1202002c003800113c200244ef80050022275c1dd8983123e25fc47a80651372038c0138025001a27641a3800f050a1a0400189d50027122400a400f93be276c0cf800e80230cd424b8048801f1e0c310870b0f4e0eec4bf8981124e24c442481cb129e02540c1829d1a32294a006c00905ea06040b686fc800f00044f08005066a00244ef87e50fda) (q (ReplayFast.packedGroup 2 0x244ef870b000a273c001801f00ce013c04d8599005e35a460b87870f12261422f8ded104e0ebc00581f5000e25ec7bd400b939e019c60a8d69001226e418980a32075000e00289cf0f5200044f0800913be1c2c4eb83470006021c3f689d9027630ec4ab89d513ba3bbc4ed819f0472274c1fd812f1346) (ReplayFast.packedGroup 0 0x113c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1456598 : (runProg 6 (evenMask 217) (s1456598,get4 s1456598 0) p1456598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  intro h27 h60 h91 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u43 := (R (R (R Z4067 u27 27) u91 91) u107 107)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have u63 := (R (R (R Z4076 u27 27) u91 91) u127 127)
  have good : Claims4 f s1456598 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3304,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1045,Z4098,Z1045,Z1045⟩,Z1799,Z2466⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,Z1194,(R u70 Z1951 70),(R u124 Z2687 124)⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),Z2158,Z2804⟩,⟨⟨Z854,Z3884,Z854,Z854⟩,Z1618,Z2342,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3333,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1086 70),Z4133,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1843,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z553,Z3564,Z553,Z553⟩,(R u57 Z1235 57),(R u71 Z1997 71),Z2726⟩,⟨⟨(R u7 Z703 7),Z3763,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1502,(R u43 Z2225 43),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z889,Z4032,Z889,Z889⟩,(R u1 Z1647 1),Z2366,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),Z1879,Z2580⟩,⟨⟨Z596,Z3615,Z596,Z596⟩,(R (R Z1320 u89 89) u122 122),(R Z2035 u8 8),Z2760⟩,⟨⟨Z755,Z3806,Z755,Z755⟩,Z1525,Z2267,Z2890⟩,⟨⟨Z953,Z4052,Z953,Z953⟩,Z1704,(R u43 Z2387 43),Z3184⟩⟩,⟨⟨⟨Z440,Z3437,Z440,Z440⟩,Z1158,(R u6 Z1915 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,(R u57 (R u43 Z2076 43) 57),Z2784⟩,⟨⟨(R Z791 u72 72),Z3841,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1555 u27 27),(R (R Z2325 u105 105) u125 125),Z2910⟩,⟨⟨Z1002,(R (R Z4075 u27 27) u91 91),Z1002,Z1002⟩,(R Z1742 u66 66),(R (R Z2434 u107 107) u127 127),(R u63 (R Z3236 u59 59) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u124 Z3308 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1055 u69 69),Z4105,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1811,Z2471⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3512,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1202,(R u7 Z1965 7),(R u124 Z2691 124)⟩,⟨⟨(R u70 Z676 70),Z3733,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1485,(R (R Z2167 u105 105) u122 122),(R u63 Z2808 63)⟩,⟨⟨Z863,Z4016,Z863,Z863⟩,Z1622,Z2348,(R u124 (R u123 Z3084 123) 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4140,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z566,Z3570,Z566,Z566⟩,Z1275,(R u71 Z2003 71),Z2742⟩,⟨⟨(R u71 Z720 71),Z3780,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,(R u43 Z2232 43),Z2859⟩,⟨⟨(R Z896 u66 66),Z4036,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1659 1),Z2371,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3388,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),Z1884,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z607,Z3623,Z607,Z607⟩,Z1387,Z2048,Z2765⟩,⟨⟨Z768,Z3826,Z768,Z768⟩,Z1530,Z2276,Z2897⟩,⟨⟨Z966,Z4058,Z966,Z966⟩,(R Z1716 u2 2),(R u63 Z2392 63),Z3204⟩⟩,⟨⟨⟨Z453,Z3445,Z453,Z453⟩,Z1170,(R u6 Z1923 6),(R u51 Z2651 51)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,(R u57 Z2083 57),Z2788⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1583 u91 91) u127 127),Z2329,(R u57 Z2917 57)⟩,⟨⟨Z1013,Z4081,Z1013,Z1013⟩,Z1746,Z2440,(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3317,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1825,Z2479⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3521,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R Z1212 u72 72),(R u7 Z1973 7),Z2700⟩,⟨⟨Z686,Z3743,Z686,Z686⟩,Z1490,(R u43 Z2188 43),(R u63 Z2815 63)⟩,⟨⟨Z873,Z4020,Z873,Z873⟩,Z1628,Z2357,(R u124 (R u123 Z3088 123) 124)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3357,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4148,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1857,(R u57 Z2506 57)⟩,⟨⟨Z574,Z3595,Z574,Z574⟩,Z1293,Z2016,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3787,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2241,Z2880⟩,⟨⟨(R u51 Z905 51),Z4041,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1679 65),Z2377,Z3158⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z1892,(R u51 Z2595 51)⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,Z1413,(R Z2059 u72 72),Z2770⟩,⟨⟨Z777,Z3830,Z777,Z777⟩,Z1534,Z2297,Z2902⟩,⟨⟨Z977,(R (R Z4064 u27 27) u91 91),Z977,Z977⟩,Z1724,(R u63 Z2398 63),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z460,Z3470,Z460,Z460⟩,Z1178,(R u70 Z1938 70),Z2659⟩,⟨⟨(R u6 Z648 6),Z3707,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1453,Z2130,Z2793⟩,⟨⟨(R u1 Z811 1),Z3876,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1609,Z2333,(R u57 Z2925 57)⟩,⟨⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1752 51),Z2456,(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3321,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1073 6),Z4118,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1838,Z2484⟩,⟨⟨Z540,Z3545,Z540,Z540⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2713⟩,⟨⟨(R u7 Z695 7),Z3758,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1496,(R (R u43 Z2195 43) u59 59),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z880,Z4025,Z880,Z880⟩,Z1637,Z2361,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4160,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2564⟩,⟨⟨Z578,Z3606,Z578,Z578⟩,Z1312,Z2025,Z2755⟩,⟨⟨Z735,Z3799,Z735,Z735⟩,Z1519,(R u124 Z2263 124),Z2886⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R (R Z4048 u27 27) u91 91),(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,Z1696,Z2381,Z3180⟩⟩,⟨⟨⟨Z424,Z3427,Z424,Z424⟩,(R u71 Z1152 71),(R Z1903 u69 69),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z622,Z3656,Z622,Z622⟩,(R u124 Z1419 124),(R u57 (R u43 Z2067 43) 57),Z2780⟩,⟨⟨(R Z786 u72 72),Z3835,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u63 Z1543 63),Z2311,Z2906⟩,⟨⟨Z998,(R (R Z4069 u27 27) u91 91),Z998,Z998⟩,Z1731,Z2412,(R u63 (R Z3232 u59 59) 63)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3495,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1187 u8 8),(R u70 Z1946 70),(R Z2673 u60 60)⟩,⟨⟨Z656,Z3713,Z656,Z656⟩,Z1468,Z2140,Z2800⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3880,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1613,Z2337,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z1037,Z4093,Z1037,Z1037⟩,Z1773,Z2461,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3305,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1048,Z4100,Z1048,Z1048⟩,Z1800,Z2468⟩,⟨⟨(R u43 Z478 43),Z3508,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1196,Z1952,(R u124 Z2688 124)⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2161,Z2805⟩,⟨⟨Z856,Z3885,Z856,Z856⟩,Z1619,Z2343,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3335,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,(R u57 Z2493 57)⟩,⟨⟨Z555,Z3566,Z555,Z555⟩,Z1269,(R u71 Z1999 71),Z2729⟩,⟨⟨(R u7 Z706 7),Z3775,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1507,(R u43 Z2227 43),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R Z892 u66 66),(R (R Z4033 u27 27) u91 91),(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1650 1),Z2367,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3384,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),Z1880,Z2583⟩,⟨⟨Z599,Z3616,Z599,Z599⟩,(R Z1321 u122 122),Z2042,Z2761⟩,⟨⟨Z758,Z3816,Z758,Z758⟩,Z1526,(R u124 Z2268 124),Z2891⟩,⟨⟨Z962,Z4054,Z962,Z962⟩,Z1705,(R u63 (R u43 Z2388 43) 63),Z3198⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3439,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1163,(R u6 Z1918 6),Z2647⟩,⟨⟨Z633,Z3665,Z633,Z633⟩,Z1429,(R u57 (R u43 Z2078 43) 57),Z2785⟩,⟨⟨Z792,Z3854,Z792,Z792⟩,Z1562,(R Z2326 u125 125),Z2911⟩,⟨⟨Z1003,Z4077,Z1003,Z1003⟩,(R Z1743 u66 66),Z2435,(R u63 (R Z3237 u59 59) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u124 Z3309 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1056 u69 69),Z4106,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1820,Z2472⟩,⟨⟨Z501,Z3515,Z501,Z501⟩,Z1204,(R u7 Z1967 7),Z2692⟩,⟨⟨(R u70 Z677 70),Z3735,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,(R (R Z2168 u105 105) u122 122),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R Z866 u2 2),(R (R Z4017 u27 27) u91 91),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1624,Z2351,(R u124 (R u123 Z3085 123) 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3351,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1097 70),Z4142,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z567,Z3589,Z567,Z567⟩,Z1290,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3782,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2234,Z2860⟩,⟨⟨(R Z897 u66 66),Z4037,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1661,Z2372,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3390,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1130 7),Z1886,(R Z2590 u113 113)⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,Z1389,Z2049,Z2766⟩,⟨⟨Z769,Z3827,Z769,Z769⟩,Z1531,Z2280,Z2898⟩,⟨⟨Z969,Z4059,Z969,Z969⟩,Z1720,(R u43 Z2393 43),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z454,Z3446,Z454,Z454⟩,Z1172,(R u6 Z1924 6),(R u51 Z2653 51)⟩,⟨⟨(R u6 Z642 6),Z3689,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1450,Z2117,Z2790⟩,⟨⟨(R u1 Z804 1),Z3873,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1585 u91 91) u127 127),Z2330,(R u57 Z2918 57)⟩,⟨⟨Z1019,Z4082,Z1019,Z1019⟩,(R u43 Z1748 43),Z2444,(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3318,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1067 6),Z4114,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1828,Z2481⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3522,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R Z1213 u72 72),(R u7 Z1974 7),Z2706⟩,⟨⟨(R u7 Z688 7),Z3746,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,(R (R u43 Z2191 43) u59 59),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z875,Z4021,Z875,Z875⟩,Z1634,Z2358,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3359,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1103 70),Z4149,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1858,Z2541⟩,⟨⟨Z575,Z3596,Z575,Z575⟩,Z1294,Z2019,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3789,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2260,Z2881⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4043,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R Z1687 u105 105) u113 113),Z2378,Z3172⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1895,(R u51 Z2600 51)⟩,⟨⟨Z616,Z3652,Z616,Z616⟩,(R u124 Z1414 124),(R Z2060 u72 72),Z2771⟩,⟨⟨Z778,Z3831,Z778,Z778⟩,Z1536,Z2299,Z2903⟩,⟨⟨Z981,(R (R Z4065 u27 27) u91 91),Z981,Z981⟩,Z1725,(R u63 (R u43 Z2399 43) 63),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z463,Z3472,Z463,Z463⟩,Z1181,(R u70 Z1940 70),Z2660⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,Z2132,Z2794⟩,⟨⟨(R u65 Z821 65),Z3877,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1610,Z2334,(R u57 Z2926 57)⟩,⟨⟨Z1032,Z4088,Z1032,Z1032⟩,(R u51 (R u43 Z1754 43) 51),Z2458,Z3278⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3323,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1074 6),Z4119,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,Z2485⟩,⟨⟨Z550,Z3546,Z550,Z550⟩,(R u57 Z1225 57),(R u71 Z1988 71),Z2721⟩,⟨⟨(R u7 Z697 7),Z3759,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1497,(R (R u43 Z2196 43) u59 59),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z882,Z4027,Z882,Z882⟩,Z1638,Z2362,(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3376,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1116 7),Z4163,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2565⟩,⟨⟨Z579,Z3610,Z579,Z579⟩,(R (R Z1317 u89 89) u122 122),Z2028,Z2756⟩,⟨⟨Z739,Z3801,Z739,Z739⟩,Z1520,Z2264,Z2887⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4049,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,Z1698,Z2382,Z3181⟩⟩,⟨⟨⟨Z431,Z3432,Z431,Z431⟩,(R u71 Z1153 71),Z1905,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z625,Z3658,Z625,Z625⟩,(R u124 Z1420 124),(R u57 Z2070 57),Z2781⟩,⟨⟨(R Z787 u72 72),Z3837,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u63 Z1544 63),Z2317,Z2907⟩,⟨⟨Z999,(R (R Z4070 u27 27) u91 91),Z999,Z999⟩,Z1733,(R (R Z2429 u107 107) u127 127),(R u63 (R Z3233 u59 59) 63)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3498,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1190,(R u70 Z1947 70),(R u124 Z2684 124)⟩,⟨⟨(R u70 Z661 70),Z3715,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),Z2141,Z2801⟩,⟨⟨Z845,Z3881,Z845,Z845⟩,Z1614,Z2339,(R u57 Z2951 57)⟩,⟨⟨Z1039,Z4094,Z1039,Z1039⟩,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2463,(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3306,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1051 u69 69),Z4102,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1801,Z2469⟩,⟨⟨(R u43 Z481 43),Z3509,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1198,Z1958,Z2689⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R (R Z2164 u105 105) u122 122),Z2806⟩,⟨⟨Z858,Z3886,Z858,Z858⟩,Z1620,Z2345,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3337,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4136,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,(R u57 Z2496 57)⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,Z1271,(R u71 Z2000 71),Z2730⟩,⟨⟨(R u71 Z714 71),Z3776,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,(R u43 Z2228 43),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z894 u66 66),Z4034,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1655 1),Z2368,(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),Z1881,Z2586⟩,⟨⟨(R Z601 u5 5),Z3619,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2043,Z2762⟩,⟨⟨(R Z760 u8 8),Z3817,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1528,(R u124 Z2269 124),Z2892⟩,⟨⟨Z964,Z4055,Z964,Z964⟩,Z1707,(R u43 Z2389 43),Z3199⟩⟩,⟨⟨⟨Z450,Z3441,Z450,Z450⟩,Z1164,(R u6 Z1920 6),(R u51 Z2648 51)⟩,⟨⟨(R u6 Z635 6),Z3666,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,(R u57 (R u43 Z2080 43) 57),Z2786⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,(R (R Z2327 u105 105) u125 125),(R u57 Z2915 57)⟩,⟨⟨Z1004,Z4078,Z1004,Z1004⟩,(R Z1744 u66 66),Z2436,Z3264⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3310,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1057,Z4108,Z1057,Z1057⟩,Z1823,Z2475⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3517,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1207,(R u7 Z1968 7),(R u124 Z2693 124)⟩,⟨⟨(R u70 Z679 70),Z3737,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,(R Z2169 u122 122),(R u51 Z2813 51)⟩,⟨⟨(R Z868 u2 2),Z4018,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1625,Z2353,(R u124 (R u123 Z3086 123) 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4143,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z569,Z3591,Z569,Z569⟩,Z1291,Z2005,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3784,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2236,Z2861⟩,⟨⟨Z898,Z4039,Z898,Z898⟩,(R u65 Z1670 65),Z2374,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3412,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),Z1889,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,Z1392,Z2051,Z2767⟩,⟨⟨Z772,Z3828,Z772,Z772⟩,Z1532,Z2283,Z2899⟩,⟨⟨Z973,Z4061,Z973,Z973⟩,Z1721,(R u63 (R u43 Z2394 43) 63),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z457,Z3456,Z457,Z457⟩,Z1174,(R u6 Z1925 6),(R u51 Z2654 51)⟩,⟨⟨(R u6 Z644 6),Z3690,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1451,Z2121,Z2791⟩,⟨⟨(R u1 Z806 1),Z3874,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1586 u91 91) u127 127),Z2331,(R u57 Z2923 57)⟩,⟨⟨Z1022,Z4083,Z1022,Z1022⟩,(R u51 Z1749 51),Z2446,(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨(R u6 Z1069 6),Z4115,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,Z2482⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,(R Z1214 u72 72),(R u7 Z1976 7),Z2707⟩,⟨⟨(R u7 Z691 7),Z3749,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1492,(R (R u43 Z2193 43) u59 59),(R u63 Z2820 63)⟩,⟨⟨Z876,Z4023,Z876,Z876⟩,Z1635,Z2359,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,Z1860,Z2562⟩,⟨⟨Z576,Z3602,Z576,Z576⟩,Z1295,Z2022,Z2753⟩,⟨⟨(R u71 Z730 71),Z3791,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R u124 Z2261 124),Z2883⟩,⟨⟨Z925,Z4044,Z925,Z925⟩,Z1693,Z2379,Z3178⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3424,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),(R Z1900 u69 69),(R u51 Z2606 51)⟩,⟨⟨Z618,Z3653,Z618,Z618⟩,(R u124 Z1416 124),(R Z2061 u72 72),Z2776⟩,⟨⟨Z781,Z3832,Z781,Z781⟩,Z1537,Z2304,Z2904⟩,⟨⟨Z989,(R (R Z4066 u27 27) u91 91),Z989,Z989⟩,Z1727,(R u63 (R u43 Z2401 43) 63),(R u63 Z3219 63)⟩⟩,⟨⟨⟨Z466,Z3475,Z466,Z466⟩,(R Z1184 u8 8),(R u70 Z1941 70),Z2663⟩,⟨⟨(R u6 Z651 6),Z3710,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,Z2135,Z2796⟩,⟨⟨(R u65 Z824 65),Z3878,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1611,Z2335,(R u57 Z2927 57)⟩,⟨⟨Z1034,Z4090,Z1034,Z1034⟩,(R u51 (R u43 Z1760 43) 51),Z2459,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1841,Z2486⟩,⟨⟨Z551,Z3550,Z551,Z551⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2722⟩,⟨⟨(R u7 Z700 7),Z3760,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2223,Z2835⟩,⟨⟨Z884,Z4028,Z884,Z884⟩,Z1639,Z2363,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨Z368,Z3378,Z368,Z368⟩,(R u7 Z1118 7),(R Z1875 u5 5),Z2567⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,(R (R Z1318 u89 89) u122 122),(R Z2033 u8 8),Z2757⟩,⟨⟨Z749,Z3803,Z749,Z749⟩,Z1522,(R u124 Z2265 124),Z2888⟩,⟨⟨Z951,Z4050,Z951,Z951⟩,Z1699,(R u43 Z2383 43),Z3182⟩⟩,⟨⟨⟨Z433,Z3433,Z433,Z433⟩,(R u71 Z1155 71),(R u6 Z1909 6),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3660,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u124 Z1421 124),(R u57 Z2072 57),Z2782⟩,⟨⟨(R Z789 u72 72),Z3839,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u63 Z1549 63),(R (R Z2323 u105 105) u125 125),Z2908⟩,⟨⟨Z1000,(R (R Z4072 u27 27) u91 91),Z1000,Z1000⟩,Z1736,(R (R Z2431 u107 107) u127 127),(R u63 (R Z3234 u59 59) 63)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3500,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1191,(R u70 Z1949 70),Z2685⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),Z2142,Z2802⟩,⟨⟨Z847,Z3882,Z847,Z847⟩,Z1616,Z2340,(R u57 Z2952 57)⟩,⟨⟨Z1041,Z4095,Z1041,Z1041⟩,(R (R (R Z1797 u67 67) u107 107) u115 115),Z2464,(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u124 Z3307 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1053 u69 69),Z4104,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1804,Z2470⟩,⟨⟨(R u43 Z487 43),Z3510,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1200,(R u7 Z1962 7),(R u124 Z2690 124)⟩,⟨⟨(R u70 Z674 70),Z3724,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,(R (R Z2166 u105 105) u122 122),(R u51 Z2807 51)⟩,⟨⟨Z860,Z4015,Z860,Z860⟩,Z1621,Z2346,(R u124 (R u123 Z3083 123) 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1848,(R u57 Z2497 57)⟩,⟨⟨Z561,Z3569,Z561,Z561⟩,Z1274,(R u71 Z2002 71),Z2736⟩,⟨⟨(R u71 Z717 71),Z3778,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,(R u43 Z2230 43),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z895 u66 66),Z4035,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1656 1),Z2369,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3386,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1386,Z2045,Z2764⟩,⟨⟨(R Z763 u8 8),Z3823,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1529,(R Z2271 u107 107),Z2896⟩,⟨⟨Z965,Z4056,Z965,Z965⟩,Z1710,(R u63 Z2390 63),Z3200⟩⟩,⟨⟨⟨Z451,Z3443,Z451,Z451⟩,Z1168,(R u6 Z1921 6),(R u51 Z2650 51)⟩,⟨⟨(R u6 Z638 6),Z3668,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R u57 Z2081 57),Z2787⟩,⟨⟨(R u1 Z798 1),Z3866,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2328 u105 105) u125 125),(R u57 Z2916 57)⟩,⟨⟨Z1009,Z4079,Z1009,Z1009⟩,(R Z1745 u66 66),Z2437,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3314 u127 127),Z161,Z161⟩,⟨(R u6 Z1060 6),Z4109,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1824,Z2476⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3519,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R Z1210 u72 72),(R u7 Z1971 7),(R Z2696 u115 115)⟩,⟨⟨Z682,Z3739,Z682,Z682⟩,Z1488,(R u43 Z2181 43),(R u63 Z2814 63)⟩,⟨⟨Z872,Z4019,Z872,Z872⟩,Z1627,Z2356,(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,(R u57 Z2505 57)⟩,⟨⟨Z570,Z3593,Z570,Z570⟩,Z1292,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3786,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2238,Z2863⟩,⟨⟨(R u51 Z902 51),Z4040,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1673 65),Z2376,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z1890,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,Z1412,Z2054,Z2768⟩,⟨⟨Z775,Z3829,Z775,Z775⟩,Z1533,Z2287,Z2901⟩,⟨⟨Z976,(R (R Z4063 u27 27) u91 91),Z976,Z976⟩,Z1722,(R u63 Z2396 63),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z459,Z3469,Z459,Z459⟩,Z1176,(R u70 Z1935 70),(R u51 Z2657 51)⟩,⟨⟨(R u6 Z647 6),Z3696,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1452,Z2124,Z2792⟩,⟨⟨(R u1 Z809 1),Z3875,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1587,Z2332,(R u57 Z2924 57)⟩,⟨⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u43 Z1751 43),Z2450,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3320,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1071 6),Z4116,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2483⟩,⟨⟨Z528,Z3534,Z528,Z528⟩,(R Z1215 u72 72),(R u7 Z1977 7),Z2712⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1494,(R (R u43 Z2194 43) u59 59),(R u63 Z2821 63)⟩,⟨⟨Z878,Z4024,Z878,Z878⟩,Z1636,Z2360,(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4158,Z1110,Z1110⟩,Z1866,Z2563⟩,⟨⟨Z577,Z3603,Z577,Z577⟩,Z1307,Z2023,Z2754⟩,⟨⟨(R u71 Z732 71),Z3792,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2262,Z2884⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z4046,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,Z1695,Z2380,Z3179⟩⟩,⟨⟨⟨Z421,Z3425,Z421,Z421⟩,(R u71 Z1150 71),(R Z1901 u69 69),(R u51 Z2607 51)⟩,⟨⟨Z619,Z3654,Z619,Z619⟩,(R u124 Z1417 124),(R Z2063 u72 72),Z2778⟩,⟨⟨Z784,Z3833,Z784,Z784⟩,(R u63 Z1538 63),Z2306,Z2905⟩,⟨⟨Z994,(R (R Z4068 u27 27) u91 91),Z994,Z994⟩,Z1730,Z2410,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3491,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1186 u8 8),(R u70 Z1944 70),Z2666⟩,⟨⟨(R u6 Z653 6),Z3712,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,Z2138,Z2797⟩,⟨⟨(R u65 Z830 65),Z3879,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1612,Z2336,(R u57 Z2928 57)⟩,⟨⟨Z1035,Z4091,Z1035,Z1035⟩,(R u51 (R u43 Z1763 43) 51),Z2460,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1079,Z4132,Z1079,Z1079⟩,Z1842,Z2487⟩,⟨⟨Z552,Z3563,Z552,Z552⟩,(R u57 Z1234 57),(R u71 Z1994 71),Z2725⟩,⟨⟨(R u7 Z701 7),Z3762,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,(R u43 Z2224 43),Z2836⟩,⟨⟨Z886,Z4030,Z886,Z886⟩,(R u1 Z1644 1),Z2365,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R Z1876 u5 5),Z2579⟩,⟨⟨Z590,Z3614,Z590,Z590⟩,(R (R Z1319 u89 89) u122 122),(R Z2034 u8 8),Z2758⟩,⟨⟨Z752,Z3805,Z752,Z752⟩,Z1523,(R u124 Z2266 124),Z2889⟩,⟨⟨Z952,Z4051,Z952,Z952⟩,Z1701,(R u63 Z2385 63),Z3183⟩⟩,⟨⟨⟨Z437,Z3434,Z437,Z437⟩,(R u71 Z1156 71),(R u6 Z1912 6),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1422 u91 91),(R u57 Z2074 57),Z2783⟩,⟨⟨(R Z790 u72 72),Z3840,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u63 Z1550 63),(R Z2324 u105 105),Z2909⟩,⟨⟨Z1001,(R (R Z4073 u27 27) u91 91),Z1001,Z1001⟩,(R Z1741 u66 66),(R (R Z2433 u107 107) u127 127),(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3501,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1193,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2154,Z2803⟩,⟨⟨Z849,Z3883,Z849,Z849⟩,Z1617,Z2341,(R u57 Z2953 57)⟩,⟨⟨Z1043,Z4097,Z1043,Z1043⟩,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2465,(R u124 Z3303 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1456598 ok1456598)
