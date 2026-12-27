import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2307655 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (lf 114912455598217) (lf 132506789159081)) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 84628054252200188107194376) (lf 14630838362) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105565532782744) (lf 1794139) (lf 140203773386943)) (node (node (lf 106113677910169) (lf 11274715176) (lf 106113677910169) (lf 106113677910169)) (lf 106115288670369) (lf 8265145767599913156766) (lf 3473689))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 837765199746654370) (lf 1015892) (lf 837765199746654370) (lf 837765199746654370)) (lf 129206509478091) (lf 109412288176132714901618730)) (node (node (lf 3422740499) (lf 11275378728) (lf 3422740499) (lf 3422740499)) (lf 11363464596172608782356) (lf 6107586627) (lf 8892402629997261095088)) (node (node (lf 120407194837147) (lf 10201735192) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 122060489179290) (lf 8389599297)) (node (node (lf 11208532131) (lf 12482723892) (lf 11208532131) (lf 11208532131)) (lf 13624713411) (lf 1013430876934635680) (lf 3227943))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 139652607492186) (lf 15906349229) (lf 15906349229)) (lf 6241755205) (lf 132507057873069)) (node (node (lf 83417800140907063963435012) (lf 15704342533) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642742935) (lf 103367511432038939215052822) (lf 8121147447)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 69823216705567) (lf 123709890977997) (lf 3293443)) (node (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (lf 56630151028807) (lf 108203214782563847118798918) (lf 3522869))) (node (node (node (lf 1417373) (lf 3473779) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 16107110512) (lf 11745452199) (lf 11745452199)) (lf 6375989319) (lf 69826438291535)) (node (node (lf 84023517546408279781031942) (lf 11275395112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136281) (lf 66526426882121) (lf 8523833451)) (node (node (lf 4228112407) (lf 17046839422) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 123710025195735) (lf 3293453)) (node (node (lf 8486322024707295297670) (lf 131953878499386) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7896134315035445444742) (lf 62129454243881) (lf 3457347)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 128656283091016) (lf 58827831894059) (lf 58827831894059)) (lf 8560262138234951729288) (lf 61030211084331)) (node (node (lf 139273) (lf 3408255) (lf 139273) (lf 139273)) (lf 3959857203) (lf 132505178579145) (lf 1974385)) (node (node (lf 7969822190145161576596) (lf 15436144742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550665754) (lf 51133398212635) (lf 140203706269886)) (node (node (lf 123705863938201) (lf 109962437656616) (lf 123705863938201) (lf 123705863938201)) (lf 869299194305052832) (lf 6510338141) (lf 3244315))) (node (node (node (lf 1220741) (lf 3277151) (lf 1220741) (lf 1220741)) (node (lf 7315234859) (lf 126458199326806) (lf 7315234859) (lf 7315234859)) (lf 129206509461699) (lf 130857723322570)) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 12544200349672429731908) (lf 974947)) (node (node (lf 102815008776339) (lf 1187892) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 53332555816989) (lf 8121098337)) (node (node (lf 1351717) (lf 15033172020) (lf 1351717) (lf 1351717)) (lf 46734143692867) (lf 7181459523) (lf 3457321))) (node (node (node (lf 110512261243017) (lf 3441003) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228259887) (lf 15033368672) (lf 4228259887) (lf 4228259887)) (lf 14832738507) (lf 16175177901)) (node (node (lf 85772108734596) (lf 983045) (lf 85772108734596) (lf 85772108734596)) (lf 855785096552431766) (lf 122060287959238) (lf 7986798679)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 106115691405495) (lf 1826911) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 131953610063926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98530627489893313900199942) (lf 108203214782563297027211302) (lf 3473719))) (node (node (node (lf 253969) (lf 3375481) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 17046683768) (lf 16040452263) (lf 16040452263)) (lf 14027448519) (lf 140203907735787)) (node (node (lf 118208171548823) (lf 12214919222) (lf 118208171548823) (lf 118208171548823)) (lf 31339638497305) (lf 53332287332377) (lf 8255266875)) (node (node (lf 12819112095) (lf 105563317338136) (lf 12819112095) (lf 12819112095)) (lf 7084410014100092207262) (lf 123710025162959) (lf 3244303)) (node (node (lf 31338833174537) (lf 109964048269376) (lf 31338833174537) (lf 31338833174537)) (lf 1646665) (lf 66528037642313) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 58829174317131) (lf 61030076801099)) (node (node (lf 1187977) (lf 1105925) (lf 1187977) (lf 1187977)) (lf 3691405347) (lf 8855378520966094717072) (lf 7584194665)) (node (node (lf 32437539397651) (lf 16107233392) (lf 32437539397651) (lf 32437539397651)) (lf 104466222637226) (lf 104576584825608357357961242) (lf 8523849841)) (node (node (lf 8264866511433774596240) (lf 123156577386536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4765294659) (lf 123709890961617) (lf 3244321))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 14362312790) (lf 11611234469) (lf 11611234469)) (lf 1053955576194228418) (lf 130857655943338)) (node (node (lf 1220629) (lf 1089620) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 12544200349672429617172) (lf 1007667)) (node (node (lf 837756402579759250) (lf 12483436602) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916332482716) (lf 68725718605901) (lf 14167666970339759226944)) (node (node (lf 95119098552483) (lf 983092) (lf 95119098552483) (lf 95119098552483)) (lf 13490495683) (lf 1941669) (lf 3457327))) (node (node (node (lf 237585) (lf 3309933) (lf 237585) (lf 237585)) (node (lf 4228243495) (lf 131956831289446) (lf 4228243495) (lf 4228243495)) (lf 15906513101) (lf 69826572574823)) (node (node (lf 47830433718291) (lf 17046683653) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813353) (lf 122060220711062) (lf 8121147449)) (node (node (lf 14832607389) (lf 15704662122) (lf 14832607389) (lf 14832607389)) (lf 106115691372719) (lf 52232909938767) (lf 3383707)) (node (node (lf 100617059377319) (lf 105565599039546) (lf 100617059377319) (lf 100617059377319)) (lf 127007083520195) (lf 130857454854310) (lf 3391803))) (node (node (node (lf 9961593105864873607174) (lf 3506553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494649641645491191824) (lf 14966972619) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 12886007872) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023577) (lf 66526963769417) (lf 8389369917)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 4362592317) (lf 140202833862815) (lf 3490067)) (node (node (lf 89464347826477860678565896) (lf 123158187999296) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 57730333745221) (lf 15638257865) (lf 3375433)))) (node (node (node (node (lf 1597603) (lf 3539287) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 15435874388) (lf 102816082649251) (lf 102816082649251)) (lf 12175256455500821782594) (lf 109412288176133265261609002)) (node (node (lf 1204243) (lf 1187845) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 5704933395) (lf 132507192074417)) (node (node (lf 10404224882845128286226) (lf 1106044) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466155389082) (lf 122060556427466) (lf 8523817057)) (node (node (lf 3422871587) (lf 11275272232) (lf 3422871587) (lf 3422871587)) (lf 5033746499) (lf 8302034753247350751392) (lf 3227941))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 6241755211) (lf 68726792478765)) (node (node (lf 29139004497941) (lf 15033171973) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123407757334) (lf 52232641372183) (lf 13651140118577370775602)) (node (node (lf 2214830107) (lf 13422960712) (lf 2214830107) (lf 2214830107)) (lf 34638576148527) (lf 68725718556749) (lf 3195139)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 1892455) (lf 3391797))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879702699) (lf 131957099724906) (lf 11879702699) (lf 11879702699)) (lf 1695823) (lf 61030076833871)) (node (node (lf 47832446984211) (lf 1105937) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 66526426882133) (lf 8523849851)) (node (node (lf 4228128799) (lf 1187960) (lf 4228128799) (lf 4228128799)) (lf 140200686117023) (lf 69825364418639) (lf 3178765)) (node (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (lf 118211393151171) (lf 130857387475110) (lf 3244351))) (node (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 16040845519) (lf 140203773485287)) (node (node (lf 1253401) (lf 1106004) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 119311441666201) (lf 8523735103)) (node (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (lf 106115691323553) (lf 140202699612367) (lf 3227927)) (node (node (lf 8560081976655523119240) (lf 12885884992) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3162443))))) (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 119860189937736) (lf 32438747504683) (lf 32438747504683)) (lf 128107668906181) (lf 1925227)) (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 7084346957107568115856) (lf 132505178595529) (lf 140203773452463)) (node (node (lf 119307280490633) (lf 15033171975) (lf 119307280490633) (lf 119307280490633)) (lf 1531963) (lf 67626341212251) (lf 17114710238)) (node (node (lf 123705863954585) (lf 100066832859176) (lf 123705863954585) (lf 123705863954585)) (lf 7121298999747529801888) (lf 9371954918370892693662) (lf 3490073))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 1053937981860438178) (lf 17046683732) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 3422773267) (lf 1089588) (lf 3422773267) (lf 3422773267)) (lf 11363446580124630417428) (lf 6107586579) (lf 1085498367919390896)) (node (node (lf 102814874558611) (lf 11274616849) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 1810525) (lf 8389533793)) (node (node (lf 11476967587) (lf 12885426228) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 7181492323) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3309929) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 15906726093)) (node (node (lf 86321931657363) (lf 15704563818) (lf 86321931657363) (lf 86321931657363)) (lf 104465954168998) (lf 103367511432038389123694614) (lf 8523800679)) (node (node (lf 12684861595) (lf 14630469649) (lf 12684861595) (lf 12684861595)) (lf 69823216672815) (lf 123709890977949) (lf 3326211)) (node (node (lf 30239724199971) (lf 123157516910646) (lf 30239724199971) (lf 30239724199971)) (lf 56630687899719) (lf 108203214782563847118798886) (lf 3359031))) (node (node (node (lf 1679517) (lf 3506547) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 16107143280) (lf 12819226795) (lf 12819226795)) (lf 7449731143) (lf 69826438291503)) (node (node (lf 100615582834835) (lf 425991) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542185) (lf 48934106505241) (lf 8523833435)) (node (node (lf 6375596055) (lf 92369177608216) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 123710025195727) (lf 3326221)) (node (node (lf 1384489) (lf 12483231802) (lf 1384489) (lf 1384489)) (lf 8486430125394151096454) (lf 66527500755017) (lf 3490115)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 131954818023496) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443769480) (lf 59930565173323)) (node (node (lf 270353) (lf 3441023) (lf 270353) (lf 270353)) (lf 3557187619) (lf 132506252353741) (lf 7584211053)) (node (node (lf 7969822190145161576584) (lf 15704342535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178115550791936065562) (lf 52232909905995) (lf 140203706269886)) (node (node (lf 123708011454621) (lf 11274977320) (lf 123708011454621) (lf 123708011454621)) (lf 869299194036617376) (lf 106389051217826615441096736) (lf 3277083))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 4094009381) (lf 128657222615126) (lf 4094009381) (lf 4094009381)) (lf 129207314800843) (lf 130857723322538)) (node (node (lf 10403094675) (lf 12885991488) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 12544200349672429731860) (lf 974931)) (node (node (lf 120407194820755) (lf 12214255633) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810909) (lf 51133398294605) (lf 8121098305)) (node (node (lf 29139809902627) (lf 15435874356) (lf 29139809902627) (lf 29139809902627)) (lf 46734412128323) (lf 7181459491) (lf 3195179))) (node (node (node (lf 6198790635083801870468) (lf 3457387) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449485359) (lf 15033401440) (lf 7449485359) (lf 7449485359)) (lf 15906480331) (lf 1080994218401956012)) (node (node (lf 1237015) (lf 1089656) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 122060287959190) (lf 7986798647)) (node (node (lf 14832378013) (lf 15435874321) (lf 14832378013) (lf 14832378013)) (lf 106115691405487) (lf 53332690034775) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 12214796342) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3506487))) (node (node (node (lf 385041) (lf 3408249) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 17046683772) (lf 16040583343) (lf 16040583343)) (lf 14966989007) (lf 132507192090831)) (node (node (lf 118209782161559) (lf 12482723847) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119913) (lf 66526426865737) (lf 8255135803)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 9371810785588483047582) (lf 140202833862871) (lf 3260687)) (node (node (lf 57727112224777) (lf 12885590080) (lf 57727112224777) (lf 57727112224777)) (lf 44535120453701) (lf 66527500509225) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 14362001492) (lf 129204361732267) (lf 129204361732267)) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 1319057) (lf 1089543) (lf 1319057) (lf 1319057)) (lf 3691405331) (lf 5839167571) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 983047) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637210) (lf 104576584816600607743361050) (lf 8523849825)) (node (node (lf 2617548835) (lf 126455112319016) (lf 2617548835) (lf 2617548835)) (lf 5033730115) (lf 123709890961569) (lf 3277089))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 12684992683) (lf 139652339056726) (lf 12684992683) (lf 12684992683)) (lf 1053962173398212802) (lf 1941613)) (node (node (lf 29138736029715) (lf 14362386518) (lf 29138736029715) (lf 29138736029715)) (lf 93696104730989123407855654) (lf 1761367) (lf 811091)) (node (node (lf 981871590655615122) (lf 12885426193) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 68725718605853) (lf 14167666968140198969408)) (node (node (lf 11342749859) (lf 1015860) (lf 11342749859) (lf 11342749859)) (lf 13758931139) (lf 15906414757) (lf 3309873))) (node (node (node (lf 368657) (lf 3342701) (lf 368657) (lf 368657)) (node (lf 7449468967) (lf 15436021862) (lf 7449468967) (lf 7449468967)) (lf 14832738501) (lf 62129856897103)) (node (node (lf 30238650343447) (lf 17046741118) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813337) (lf 1777753) (lf 8121032793)) (node (node (lf 1302559) (lf 16107044881) (lf 1302559) (lf 1302559)) (lf 106115691372703) (lf 69825364451415) (lf 3178761)) (node (node (lf 127005338443943) (lf 109963645616186) (lf 127005338443943) (lf 127005338443943)) (lf 118211393167559) (lf 1071984270166769830) (lf 3440955))) (node (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 16040714443) (lf 132507192058031)) (node (node (lf 6715326495144419672198) (lf 13422362631) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279021593) (lf 66526426767385) (lf 14020088513050138345532)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 106115691421873) (lf 122610245099727) (lf 3178773)) (node (node (lf 128105521160359) (lf 126456722931776) (lf 128105521160359) (lf 128105521160359)) (lf 57729259970569) (lf 15638257833) (lf 3408201)))) (node (node (node (node (lf 873787397950718084) (lf 3359067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361715875) (lf 15704342612) (lf 129204361715875) (lf 129204361715875)) (lf 12175328513094859710530) (lf 109411845445267746617638954)) (node (node (lf 1543675923) (lf 1089553) (lf 1543675923) (lf 1543675923)) (lf 33538661834789) (lf 6107619411) (lf 132507191877809)) (node (node (lf 10404368998033204142098) (lf 17046683655) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 999920078253801626) (lf 8523817025)) (node (node (lf 3422904355) (lf 11275305000) (lf 3422904355) (lf 3422904355)) (lf 6644359235) (lf 1013431976714764448) (lf 3260709))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 15906250925) (lf 131956025983066) (lf 15906250925) (lf 15906250925)) (lf 7315497035) (lf 13429734148749316948012)) (node (node (lf 46731190542357) (lf 15033475168) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730988573316399126) (lf 103367511432038939215151174) (lf 8523817079)) (node (node (lf 1946378261) (lf 688145) (lf 1946378261) (lf 1946378261)) (lf 34638576148511) (lf 68725718556701) (lf 3219847)) (node (node (lf 56627600613411) (lf 109963377180726) (lf 56627600613411) (lf 56627600613411)) (lf 47833655337027) (lf 57731273482311) (lf 3424565))) (node (node (node (lf 1286289) (lf 3359091) (lf 1286289) (lf 1286289)) (node (lf 11879702695) (lf 15704457322) (lf 11879702695) (lf 11879702695)) (lf 6376005711) (lf 61030076833839)) (node (node (lf 47832447049751) (lf 10200743943) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 48934106603545) (lf 8389615723)) (node (node (lf 6375612447) (lf 1015825) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 69825364418591) (lf 3195149)) (node (node (lf 127005875364007) (lf 123157785346106) (lf 127005875364007) (lf 127005875364007)) (lf 127007486173379) (lf 1908841) (lf 3277119))) (node (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 1712209) (lf 131407411994799)) (node (node (lf 84628054252200188107210772) (lf 14362001415) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288604825) (lf 123709622395033) (lf 8523604031)) (node (node (lf 87045020344130017658339344) (lf 10201530392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557171377) (lf 140202699612319) (lf 3277079)) (node (node (lf 8560118005452542083208) (lf 12885917760) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912455614661) (lf 16175145161) (lf 3244363))))) (node (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 58827026571307) (lf 123158724870216) (lf 58827026571307) (lf 58827026571307)) (lf 8560262142083443769540) (lf 61030211084387)) (node (node (lf 927837191354318982) (lf 3359103) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 132506252353743) (lf 8855513644349823500462)) (node (node (lf 6789122479188201341064) (lf 15033491552) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064487979) (lf 52233044189211) (lf 17114710206)) (node (node (lf 123708011454623) (lf 102265856147496) (lf 123708011454623) (lf 123708011454623)) (lf 869299194305118384) (lf 9371950412022486253726) (lf 3522841))) (node (node (node (lf 565253) (lf 3277149) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 5570256915) (lf 12214255621) (lf 5570256915) (lf 5570256915)) (lf 11363464594523139899412) (lf 51132995624981) (lf 1085498367650955440)) (node (node (lf 120407060603027) (lf 11275477032) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 53332555817045) (lf 8389533761)) (node (node (lf 11476983971) (lf 688180) (lf 11476983971) (lf 11476983971)) (lf 111063963566275) (lf 6913024067) (lf 3375401))) (node (node (node (lf 79791760533807327459983364) (lf 3359083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (lf 14027432139) (lf 15906726061)) (node (node (lf 83572884127876) (lf 16107044869) (lf 83572884127876) (lf 83572884127876)) (lf 104465954168982) (lf 122610110881943) (lf 8523800663)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 69823216672799) (lf 121510666272924) (lf 3350935)) (node (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (lf 56630687883331) (lf 108203214755541699262988326) (lf 3408183))) (node (node (node (lf 1679533) (lf 3539315) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 139654083887216) (lf 16040452267) (lf 16040452267)) (lf 7449862223) (lf 110621361578709332299202606)) (node (node (lf 118207768879251) (lf 1105972) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542169) (lf 66526426882073) (lf 8523833403)) (node (node (lf 6375858207) (lf 10200973336) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 140202833862875) (lf 3162383)) (node (node (lf 31338833174565) (lf 12483264570) (lf 31338833174565) (lf 31338833174565)) (lf 8486466154191170060422) (lf 66527500754985) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833058) (lf 13422755912) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 401425) (lf 3211649) (lf 401425) (lf 401425)) (lf 3557187603) (lf 132506252353737) (lf 7584211025)) (node (node (lf 7969822190145161560200) (lf 15704580202) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124557991190806554) (lf 50033349713947) (lf 140203706269886)) (node (node (lf 123708011454617) (lf 117659019165736) (lf 123708011454617) (lf 123708011454617)) (lf 869298094524989600) (lf 123710025212113) (lf 3178785))) (node (node (node (lf 1613957) (lf 3342687) (lf 1613957) (lf 1613957)) (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 10403111059) (lf 13422862408) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 12544182333624451366932) (lf 974899)) (node (node (lf 120409073901723) (lf 12215001142) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 68725718605909) (lf 8120967233)) (node (node (lf 29140078370853) (lf 15704342580) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 1941737) (lf 3244331))) (node (node (node (lf 7379382255801213173892) (lf 3178861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 1957999)) (node (node (lf 17044108140563) (lf 1015813) (lf 17044108140563) (lf 17044108140563)) (lf 1515577) (lf 118761685827734) (lf 7986667575)) (node (node (lf 12684861589) (lf 15436226662) (lf 12684861589) (lf 12684861589)) (lf 106115691405471) (lf 69825498701911) (lf 3514795)) (node (node (lf 100616656707747) (lf 12214829110) (lf 100616656707747) (lf 100616656707747)) (lf 113812943986883) (lf 131407143297191) (lf 3522871))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 16040730831) (lf 132507192090799)) (node (node (lf 118208171532435) (lf 12483354682) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119897) (lf 48933972287513) (lf 8389501021)) (node (node (lf 12819095707) (lf 10201235480) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 123710025162911) (lf 3293455)) (node (node (lf 89464347826474012186542088) (lf 117660629778496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 40136939708425) (lf 13282196226605860044872) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 14630469716) (lf 102815948431523) (lf 102815948431523)) (lf 58829979639883) (lf 58830516477995)) (node (node (lf 1450129) (lf 1106053) (lf 1450129) (lf 1450129)) (lf 3959840803) (lf 6107603027) (lf 132507192107185)) (node (node (lf 50031738740763) (lf 1106040) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844155546) (lf 104576584825607806998102042) (lf 8523849793)) (node (node (lf 2885984291) (lf 128654135607336) (lf 2885984291) (lf 2885984291)) (lf 5570601027) (lf 123709890896033) (lf 3522851))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 15906218155) (lf 123159932829786) (lf 15906218155) (lf 15906218155)) (lf 1679437) (lf 68727060930667)) (node (node (lf 46730922074131) (lf 14630469637) (lf 46730922074131) (lf 46730922074131)) (lf 93696104730989123407855638) (lf 48934106488855) (lf 811059)) (node (node (lf 981886983952629915) (lf 12886089792) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356244535) (lf 68725987057749) (lf 3162371)) (node (node (lf 11611218085) (lf 17046683700) (lf 11611218085) (lf 11611218085)) (lf 13758963909) (lf 1613989) (lf 3309875))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (node (lf 7449600047) (lf 15436054630) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 62129856897071)) (node (node (lf 47830836387863) (lf 139271) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136309) (lf 53332287348821) (lf 8121032761)) (node (node (lf 2214846491) (lf 16107315312) (lf 2214846491) (lf 2214846491)) (lf 140200686117047) (lf 52232909938719) (lf 3227913)) (node (node (lf 127005875314855) (lf 12482936890) (lf 127005875314855) (lf 127005875314855)) (lf 127007486189767) (lf 127558852591782) (lf 3506491))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 106114751783081) (lf 14966972615) (lf 140203907735759)) (node (node (lf 7895918115861830975622) (lf 13422878792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 123709622509769) (lf 2089087)) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (lf 106115691421857) (lf 140202699612375) (lf 3277077)) (node (node (lf 6789194545579406164104) (lf 128655746220096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485877828) (lf 132506789404873) (lf 3424585)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 16107044948) (lf 129205167055019) (lf 129205167055019)) (lf 113813212455107) (lf 109412288176133265261412394)) (node (node (lf 1812111379) (lf 1187973) (lf 1812111379) (lf 1812111379)) (lf 33538661834773) (lf 5839151171) (lf 1085498367919587536)) (node (node (lf 87421711769747) (lf 17046757502) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 122060556427418) (lf 8389599345)) (node (node (lf 6644129827) (lf 139649252048936) (lf 6644129827) (lf 6644129827)) (lf 97322144410151951708749891) (lf 1013431976714698912) (lf 3309861))) (node (node (node (lf 1368199) (lf 3506535) (lf 1368199) (lf 1368199)) (node (lf 12684992677) (lf 14630715482) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 16175177963)) (node (node (lf 46732801155093) (lf 15435874309) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091751) (lf 103367511432038939215151126) (lf 8121147495)) (node (node (lf 6241361941) (lf 1187924) (lf 6241361941) (lf 6241361941)) (lf 69823216705591) (lf 105180088500219139439820828) (lf 3227907)) (node (node (lf 30239724216359) (lf 12214501430) (lf 30239724216359) (lf 30239724216359)) (lf 56629748359235) (lf 57731273252903) (lf 3473717))) (node (node (node (lf 1417361) (lf 3391859) (lf 1417361) (lf 1417361)) (node (lf 12819243183) (lf 15704490090) (lf 12819243183) (lf 12819243183)) (lf 5302214727) (lf 69826438324303)) (node (node (lf 84022336846697872777953286) (lf 10201653272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772715033) (lf 53332287348809) (lf 8389615707)) (node (node (lf 2080595991) (lf 1187964) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 105784551419033653416149022) (lf 3244301)) (node (node (lf 6715398561535624495238) (lf 126456320278586) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023044291) (lf 66528037642343) (lf 3350935))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 132503030833321) (lf 101553901350691461298487312) (lf 140203773485263)) (node (node (lf 84628054252196339615170568) (lf 14362402902) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105565532897432) (lf 119311374549144) (lf 69826438225983)) (node (node (lf 87046201075363972919820304) (lf 10201563160) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557171361) (lf 140202699579599) (lf 3375385)) (node (node (lf 8560118009301034123400) (lf 139650862661696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119311039013063) (lf 16175145129) (lf 3293515))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 126457259802696) (lf 58827831877675) (lf 58827831877675)) (lf 8560226109437932765320) (lf 61030211084363)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 123709085556937) (lf 9372022478413690945710)) (node (node (lf 7969714099905612644488) (lf 15435874311) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550665770) (lf 51133398278171) (lf 17114579134)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 869299194305118368) (lf 1843297) (lf 3162395))) (node (node (node (lf 1122437) (lf 3342685) (lf 1122437) (lf 1122437)) (node (lf 3020251173) (lf 123159664394326) (lf 3020251173) (lf 3020251173)) (lf 120410416439491) (lf 131407411765419)) (node (node (lf 82814444134824463330082835) (lf 12214902838) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608667668) (lf 51133264076821) (lf 1085497268139327664)) (node (node (lf 120409073885339) (lf 426001) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311925) (lf 68725987057755) (lf 8389402689)) (node (node (lf 93469629776035) (lf 14630469684) (lf 93469629776035) (lf 93469629776035)) (lf 1613893) (lf 6913024035) (lf 3408169))) (node (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (lf 13758980293) (lf 16175177933)) (node (node (lf 85771907383428) (lf 16107217008) (lf 85771907383428) (lf 85771907383428)) (lf 101167352037526) (lf 122609976533143) (lf 8523800631)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 96114251527134608856825886) (lf 123160135041180) (lf 3416479)) (node (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 108203214782563847118569510) (lf 3424567))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226791) (lf 1015928) (lf 12819226791) (lf 12819226791)) (lf 14027448523) (lf 132507192090855)) (node (node (lf 100615985504407) (lf 12214255623) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023605) (lf 66526963769429) (lf 8255266907)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 123710025195679) (lf 3211535)) (node (node (lf 57727112241189) (lf 139650460008506) (lf 57727112241189) (lf 57727112241189)) (lf 8486466157489704943750) (lf 57731273269289) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 10994736874783114616866) (lf 13422788680) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1663051) (lf 59930564976683)) (node (node (lf 663569) (lf 3277185) (lf 663569) (lf 663569)) (lf 3959873587) (lf 8265082710607389065360) (lf 7584210993)) (node (node (lf 1269787) (lf 16107044871) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 104576584825608357357961290) (lf 8523849849)) (node (node (lf 7084274890716363292816) (lf 119858042454056) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1597507) (lf 123710025113761) (lf 3211553))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 11879686315) (lf 14362280022) (lf 11879686315) (lf 11879686315)) (lf 981897982156300482) (lf 129758144315562)) (node (node (lf 84672462880915) (lf 688133) (lf 84672462880915) (lf 84672462880915)) (lf 30239992635415) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 120409073868947) (lf 12482723857) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 51133398294557) (lf 7584096321)) (node (node (lf 10773096719422698307588) (lf 16107044916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11953832472922519257092) (lf 1908901) (lf 3309867))) (node (node (node (lf 7379454313395251101828) (lf 3244397) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228243499) (lf 128658296356966) (lf 4228243499) (lf 4228243499)) (lf 14832771277) (lf 62129856929895)) (node (node (lf 30238247673875) (lf 1089660) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 999917878962077846) (lf 8121147481)) (node (node (lf 14832345237) (lf 15704342545) (lf 14832345237) (lf 14832345237)) (lf 140200686117051) (lf 53332690001951) (lf 3547567)) (node (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (lf 118210990497987) (lf 130857454854342) (lf 3359035))) (node (node (node (lf 385055) (lf 3473785) (lf 385055) (lf 385055)) (lf 1450033) (lf 13893198023) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 12885426183) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 66526426865689) (lf 8389500989)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 140202833862863) (lf 3326223)) (node (node (lf 89464347826477860678582280) (lf 119859653066816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 57729259986953) (lf 16175145191) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 15033172052) (lf 129205167038635) (lf 129205167038635)) (lf 58829979607107) (lf 109412288176133265261609034)) (node (node (lf 1712273) (lf 139269) (lf 1712273) (lf 1712273)) (lf 3959840787) (lf 5704933443) (lf 132507192074449)) (node (node (lf 50031738707987) (lf 1015815) (lf 50031738707987) (lf 50031738707987)) (lf 103366643761306) (lf 121510733373595) (lf 8523817073)) (node (node (lf 2886000675) (lf 131952670539816) (lf 2886000675) (lf 2886000675)) (lf 6644342851) (lf 1013431976714764496) (lf 3178789))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (node (lf 11879686309) (lf 126458467762266) (lf 11879686309) (lf 11879686309)) (lf 5167996997) (lf 68726792478797)) (node (node (lf 46732801122323) (lf 14630821978) (lf 46732801122323) (lf 46732801122323)) (lf 93696104703966975552176150) (lf 47834326425623) (lf 679987)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 53332555767837) (lf 3187075)) (node (node (lf 774711505958748292) (lf 102266795671606) (lf 774711505958748292) (lf 774711505958748292)) (lf 918844288368394372) (lf 129757942939812) (lf 3375413))) (node (node (node (lf 630813) (lf 3309935) (lf 630813) (lf 630813)) (node (lf 91277957943850287122169894) (lf 139653412798566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8707854109071898132676) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 1187847) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 48934106603593) (lf 13872496543862660726840)) (node (node (lf 2214846487) (lf 983057) (lf 2214846487) (lf 2214846487)) (lf 140200686117039) (lf 69825364451407) (lf 3326217)) (node (node (lf 127005338427555) (lf 117660227125306) (lf 127005338427555) (lf 127005338427555)) (lf 127008023060679) (lf 1071984270166769830) (lf 3522875))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 132503030849705) (lf 16040714439) (lf 140203907735727)) (node (node (lf 7896026205551422750854) (lf 688135) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 123709622509721) (lf 8523735135)) (node (node (lf 8191210140627843104918) (lf 128653061865496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691389105) (lf 122610245099679) (lf 3162391)) (node (node (lf 8560118009301034123428) (lf 131954281152576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 99135754527523827993837576) (lf 132506789404841) (lf 3457353)))) (node (node (node (node (lf 73733) (lf 3440987) (lf 73733) (lf 73733)) (node (lf 129205167022243) (lf 983124) (lf 129205167022243) (lf 129205167022243)) (lf 120410416455883) (lf 109412288167125515646877738)) (node (node (lf 1812127763) (lf 10201636888) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782372) (lf 5839151123) (lf 1085498367919587504)) (node (node (lf 102815008792731) (lf 10200743953) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 120960977551514) (lf 8389599329)) (node (node (lf 87650737709102135901454371) (lf 12214255668) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13356277955) (lf 1013431976446263456) (lf 3162407))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 15906218149) (lf 14630748250) (lf 15906218149) (lf 15906218149)) (lf 6241787981) (lf 132507057873101)) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (lf 101717107859607) (lf 103367511405016791359471638) (lf 8121147479)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 69823216705583) (lf 105181121531399715726917660) (lf 3260675)) (node (node (lf 56628003282983) (lf 117659958689846) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 56631493189671) (lf 3506485))) (node (node (node (lf 1679505) (lf 3424627) (lf 1679505) (lf 1679505)) (node (lf 16040468655) (lf 139653681234026) (lf 16040468655) (lf 16040468655)) (lf 6375989323) (lf 69826438324271)) (node (node (lf 84023517438318590189256710) (lf 11274616839) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136297) (lf 66526963769431) (lf 8389615675)) (node (node (lf 6375596059) (lf 17046683665) (lf 6375596059) (lf 6375596059)) (lf 140200551866551) (lf 105785658228184424664121374) (lf 3260685)) (node (node (lf 8486285992611741450374) (lf 128655343566906) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023109831) (lf 62129454243913) (lf 3547567))) (node (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 123709085573325) (lf 140203773485231)) (node (node (lf 84628054252200188107210760) (lf 14630469639) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717040758936) (lf 123159866572952) (lf 115457101795695841518534718)) (node (node (lf 123705863954589) (lf 139648178307096) (lf 123705863954589) (lf 123705863954589)) (lf 106115557105825) (lf 140202699579551) (lf 3408153)) (node (node (lf 8560118009301034107016) (lf 13422461000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668906183) (lf 15638012073) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p2307655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e6e38e895c97330a1c4944b97897617045cacaa310292b561dc84ba9017202c56a82a0972717ec35342b18562171a5c8c2b5155e0aca3b4c76900e1017e1e184be80b7016c02f8544971f0d7c382405d80ea017438283190cd20b2c0d28222971b19bc334894d0b4625425c5c64f1713168c2e04b87850e0a7a5c2c64d0e092e0e05e82a2970307042e14adf83821ae42e18adf10b92dfe44587c790da1f1a41cc86d10712df607582f702151d2627780bd0e921b5a5bdc70f12b12de640b88330f952dde408887d10b92dd65b8895900be016c5b985650a892dce4b0870f12b92dc602f805b0a8d20d604a8093059a0b8441a4b1d963a2da25b6c6cd16d92dbe58d886896db035c25e475190061b3406b8751101e12f25b5c49309512da624984aa96cf07642ea4b65886214825b1c6570b8129fe53f86f296c30f0c2e24b5f8cae170a5aec33505692d6e24b849915152d663e188870ef92d5e374828f0d710fb625f83ed01f91ce643b87388eb71d6c0384b55850e0ad25a9c6210c3210ec20c4b51812a024c17382d5106a24d25a7c0b905411ea605e87a8969b1af436b47598eb201625a5c5490b392d261a78388968f17bc4a64b4586aa2d0e0ea8b389683124c548c0bd09551cde39b8a9090f70f0c25d4835924a24b23a4c8710e9a12aa18fc097012a0c7c2ed85e90bc625544a686a50cde1d1e3878960863f254436d831f09a62564494883510f621fc3a3874910d6201c5a086ab0d7e12ac4a080bd09ee24825a0c09501261b5c16682e705aa1c3c49a892d12c224961aa838a906b02540498721126a1bcc387831b064a25841c4834f12610c7e4a88097012a18cc31a89550d4e134c4a88097012a01dc03a89590bde16b42fe894d12521a8c49286bd0b46193434382eb0e0e1b5c434886b0ea21d1c41a87b90b8617040e083c3125a25041aa835f09ee24d44988921063e0a2459fc0bd05412cf6103820b0a22143c0898117082e104c54547f990ea1fe2585c48b16152cee17a81d503f9075e33981d70ba12ce617a82c296470f7c5914b3788a60eda59ac3dd166a173c26886730ce203c40424b3580320f742e785d50ce60772599c6730d492cc61748845808604021fec4cb07fa13420b3c16702e20e22285c6f310f21d44422885b0c2e142c35c470b86ae19dc3854b2f8cea120c3524b2d85f606340854b2b89f6167a594c3d50b9d2c9e13481fc964b075416347f790b21fda591c6710b9d2c861eb84cc963f2014435481390da204a58eca9909752c6e443880e96331dac42a87da962f0f0c2e04b158eee21d43c6476f905a1d1603887450edd2c4e1928308962320d444387f0961f0e7c1f14b0d8c8e019a585c6470d4d29fe53f880696130d241624b0783aa1742582c57d16071a043814b0187ae173a133c26701092bfe2ab865d0dfd2bf643e87b895f713d42654af98ac2132a57bc87115eb20cc3c14af38ad61c1a578c6570b911e1e43a878695df0a041c54aed8cea121435147a9892612b23a5c74b0f512bae35c87b7110e216a574c2f505912b9e337870495cb0f742684ae390fa21ea570ca890f6d2b7e3a388368f8315dc268474f8e9e1f0256ec28103f92b6e33787028e9b1d344054ad985462b5e4058ad590661efa402c87d10092b4e1dc84d0910b221c4424ad1957a21a2567c57509a12b361e085c095971fdc42c886e959312142ce47a190ce1e823e7c7510f9d175e33785d6958f0f1c25d84650b812b161eb85d48fdb219c3f64ac38d92126c2a883c709752b0627a856b0b3d2ac655887b8957f0a24192829e957b221c41a4abb872610dc20c83af0ff221d43f24ab588ee2ad255cc21f0c612ade4438844956b09ac04247678ece291436d8a4a95670d8c1b08084956321f44354aaf81b6036454b4aad92e602f44d44aab8566170c554c7c91547216441d4a97838a071c541ca83000d1d9e5258767152e087410f82171292241445d86d90dba293451a842d0856109400d808500ce2a8c097836302a20c4a553c31302ea1472551c767152e087410f8949120a22ec36c86dd149a28d42168aa1003604bc28e4a9f81ae0ad254ec1c105652a6654c880e8ecf2a7c54e8a97043a085c4a489051176292c36e8a35025a049c550876700ce146422a8628953b2a8c2908a9c95472a5c10e8a9d1292241454f8aa18af615e40424a998ea2200a54bc90512922a645268aa10ece18c454b8a4b0dba28d4215808506c20c62550ca99149a2a5c1b18318952f252448288bb1542050c54e812d152e112e31586310482112c0334aa19292241454e812d06222a84318842b1496021436c8aa2952f292c36c8a96954b099c0d34aa386c22932550c16d1292241413580850cfa2a7e54c8a4c953b28d454dc6dd14952a6636c8a4a952f29343b3c67f0cfa02123adc7670e77016439d875a952b193c2e14a938e6e02dc548c735000d2a3e216862e951b02fc545c00700b21cd443a87589513221c3e14a8787ae1322542c6c90b812a0e038873910ee1d9a540c76700e129fe3a4887e94fb0e843144a7b81d6133253cc1d50ba929de17389b894eb28642ee8a1c89bf137c51384f11401137e26f84e1140929ce4dd84e1137d29c653789b905ce267a537c2d505b6268a536ca6d14de284c26f8a1694df139c26c8a2694db287c51784d51491) (q (ReplayFast.packedGroup 6 0x6a03ec07d003500ee01d801a80b31f7402c40078fba001a3abc7dd0ead01c641580708e8320ac3a047fd90561ff23afc8550ebd1d0e42a87428e7f215439f479b90aa1e6a39ec8670e79205e43388408f33219c3cc477990ce1de23aac8670ea91eae43b87aa8f3f21d43cf477790ea1dda3b8c86d0ee11f8e43e885c8fc321f440e47d190fa1f423b6c8870ed91f7e443881a833f1f7c0cf47d78fbe1f5a3c2c7df0f091d8e4198762814f20cc05347b59066208a3d8c833102d0e7642c839c84af216412b46b990ca1ae23cac8630d711dc642f86b88edb216c35c476b90c21ae21cec7e107391d8e3f1839c85331ed414c42578f62095a0cfc795033d029e3b880a680e31db4038475f8ed601c202cc76300b11d763ae80588e871d7c02c40078e86001a3a0c741000d1cfe39f80068e7b1cf40034b3d8d962e42285c6db0a152c663748b3c8ca3194458c4b378d922f1a59ac01316692b1e3648ac6955f00cc5574a97806a2a5a02ec35f00b91d261768748961f1b345db4af18b462bc255dc2f7176911f61668b5081bf00cc06f4271811a09c20bdc08b02f505f6045817c835f008c0d740e18066038206ec03301b9072e01a81ca839300d40e443c9806e0f221e5c03707950ebe01283ae808b009455d401f803e0112047c08f08f9011e00f8046818300840604ab5812e2eca248c03f161d00b60168b3687cf00fc1f343e1807e0f821f2c03f07c90f8e01f83e2809f00e4027448f812e123a062c097092100a601480c4818f00a40634285812a0a12141c0950505063e049818e809700e4025404d807201321dbc03f156903ce01d80f281eb00ec07a41dd807a077207bc03b01ed078601683b6819300a406441df807a07820dbc03d03bd00ae01581b6815700a40554ba5888e2e925f5c4e516d92fa6024810a97cf0f7c2ec4bd58b3a165c0c684fc828305041a78bd497b710ac3144bd988f211ac3524a758d3e11b43534141943e2f6450f814111f224f438286810d062f6a0a0c141143e29d45ec8a1f11f224f438286770cea2f6e38380850ae22f6c50b484b90b2212a5f2c3d709ea10125f1c26506212f76024810c979f06d40ff47bb90da1eea423c87d108d2f3609f8386979705bc1894141943e2f040a04b858936284a41dc63f0c82019a3b2c76500e1203e210862882832f2c4de8a1f0d8205044ff8a2317c2285c5798a1309c220ec16682fb12da1b5c4348887101e2f3a41dca1f028227fc5118be1142e2bcc50984e1179626f436088f9127a22c4510871d143a0a041c2838b063606344d2896d009a0b5436b80d717ba2e1443788690bee21644438a191076203c5e64be1943e2f6e38f8a2097a708d41114bcf979e126c50a8bd18aca1c1a5e7cb6d0a921c1a5e6c3c3178d2e262b8870695670f0c5c44aa18cd21c1212ac25504a60aca09ec13d05411d8602c882b0ec122be2a987c3893612ea3c1c14f0b311ce62938a1482b31a7c22886a48283078c5e589bd07d205041668a1f05f625b44d28bd9050e1b045c28ab309ca035c36b886f10d221c442c8887106620ec3e1880f0f060adc0ac82b48e6b1ce4003415981ae23e449d88af11ee24f438287070a922db4260849d093e126c50a8aa10d06286459383c7000e2a5c39a815910ea03fc3a98046956723e449e8a130e0a1c1c2b5857d142e2acc33b8bd08fcf219c3f347b98492091c1594191843a0c420a0ca1f02820a0450e871d144105065e589bd134a05044b682d30322035c2ff86cd070a0e2c18d817917ba287c36684e50dae2bdc5ed41419162050450b8049179626f44d282870bfe064436684b3143e2f3416a86d710d621f43dc8bcf05022f463948a1c979f0e145e981fe828301240a08bd0979b01244588a6d179e050627d818d021a2f341c340ab815605040634bdf834a0c425eec28703fe07f40d481b9053e2b8415b4bdb808201244b680d705c203fa5e6c0a91799064650988f9127a17fc50f819117b32f045114b278d9607142d385c283231c1438381910afa01245598275164d2f5e1da85b69633194c32a807116320d1a0c8c7050e0e11e42bf856b156609d41c2838b065e06425eaca231782287a5e9c31b03520a7a5e8c049031a13ec0854bcf943e284c2698a6d09ca25b40248b2c978f2f1c2e04bcb9796287a5e6c32f018d2f2e17a82c303a22c2447c893d1782288c382870708f205cc0424bc9893628525e3c6b3097d2f1624686a497870ec42034bc18e1e2882225c3190622050c22544b989720ada586c64916191fae43a87ea977f0a3c19e8308977b1afc36089be9777295c3628a28977307641654bb781ae138c25f4bb586a6039c1624bb388a2123a16bc2d7051e0cd4159485d90ba1ae2555c5a315552ec636581c115521702133c03d04cd2ebe33b83610e092eb613b86770d492eae1b3870697530a2414389b695670214559857f0e0d2e9e48a808496ef05c42684b578d9a2d5c5bb8b6c8ecb21d43b24ba5874210c25d1c6b916ee12ea3bdc07101ba1dac42a877a97430a2414f4b9f86be0b2a5cbc6c9172d2aa655482b297370a1c54f4b7386361bca403c86d100d0c7e18f89588feb21b43fa431f92820c7c5b947cd8fbe1f325b8c3b90196134218fc95d16e22e6c4aa8b75012e024c291893d0b3e1c0c27a8669063e24e25cec6790e05) (ReplayFast.packedGroup 6 0x2445d4cb9801a002c004885b06b21c1c006800b001215c445dc8bb0e3e217a65bc0bd191d32d61ac8706996732d433b8cb2996b021433a8cb3801a002c004801b001a002c004885f0e3a232a658c34f0e0d193e32785a315bd10fe21e843f16d531760c6859b0b3a13ec62e4caf843a18aa656c667182932ae1aa8ae698cf319c07e4a858786168c5424ca98d9a2a7a653c3c31761329626a849316da2a64274487b8d9221ea542c64f1509328e322864300cd32860e085a5056e036439e4b958d9212fc5ca85c496231b241e185e70086171458883f8993f0f141e38a82993b1f3435c4c498926136c6244c9b8926136c05e880b09590f9e1cf83e69933051418b4c97862608cc18c420d849a065c1064c9586be0c42649c6df0ece276a648c9490022003c42e40d38d962a243b682b50566169406780d3152d323e192852d191b0a8456b84aa991705ac0794251856a094415b4c89893a0eec25f44098bfe01242044a958b462a52643c011002600ea642c14d0661320e0a88330990313cc4ff4c7f83c216da63ec6670ba131ee27984e3145d31e61bd8b0a98ef122c2d04c75871216543534c7384fe0e22638c4950a2131be13f86a295632ac41504c6d89b22ffa635c195044e083a634c0bd01f9319e3c2881898cb25ec548cc41143d129e0c68a9081bb124c05b84a701b9318e2968a1e95230bdc5484c618e9a1e5262fc18d0b352cfe1728b3e98bb119c062476f8ede157262dc59b0b4211ac0624c598b561cf262bc78f02f931562b6856917ed0c7e0498097063e1672629cb7d13950fd61d683f496eb314c049809716ea16825bec18d09ee2df2053c495051202dc08b80a698a7024c04b859e98a300dc01984be848f1d4c00f41ed83e207b41238270989f168c3f14c4d8a2a143c08b81130a562a2a60dc2890646306a618c7af013e30c2171c2eb05c627e2625c4d91439312605e84ac950f13d45434c478b821acc25d424b8496094c0f740dd81ba12f20ddc5a70376170a622c5a90e79310e1dd8c3e81bf026c06f4249849207ba56ac49315a931061748b3e987f127425d4c3d892612ea1cdc39b079530ee1748b4f0fd61cea61cc46f086130d661a85188a5314a40898510986f010c1fb4c3582de147a0bdc17b0ebe1e4a619c0cb01f904f6144813c960317c4580413d864604f2618c20f061930be19e89cc985b06ac1514b4f85120c8c5a7492986820cfc540490d851e2432419c929001e004c00888328e7314d439c482582ba027c08d453d8a7a1d0c412481d80222072615c01110b530a605882a4984f09fc3534c258cae294a611cba10fd630860d58a8a983f127c04f84bc983b0bac5344c1b817e0a9260cc499016e12aa60bcaa30ed5118e23184ba982b17d45804c138bf61a7a608c49709321cd2070c09f01c1303e0d28220981b124c5194c0b93fa0cd44e74c0990162da2603c0eb164313e45904c0583b20f7c5fb4c03872e1f8a1d5c497075612a2600c4970b521dc25ffc49309792ff6249877097f70a2419180bf05412fe63728a6a97ef004c007803c97eb16945f9c5a715052fc633385ce97df0bac3f5c2890fd52fb60d581ad16b52b6605e8ad909d12f1e24b84990e6d2a46075810889d313a45484bb789461cf24a5c94b120e1d6a5dac0eb09952ece2d48b9189421f8a5afc1bf03762a0a5a8c1a90b6d2c5617b8af181d60b123f5c321035a0a7a3f2c7eb0fc925160e088a2923b128c2508115150524663e9881f16320c1a48ac5a312230f0c5cb490d867a0ad2484c469091d24161a0833f0eb5240608b8a8a8fbb2514009800f00221f7247ec3af000e1fa247cc7cd056523d614487e291e31f7c55b8b190c3123b60ab8113022e05ec58a80dc91d300dc22e83cb000e1fba3fdc73d0ff5239624d84bc85df239417782e7130123964c382eb1345238647082df05d6267a470c98105aa260a46ec28f0565236652485271479233e2be857f0025231e23584750815069e1328269034d230e10f883b0c5522fe41d8628916f17d42e748b38dbe1b6c4ef48b188ea11c41d248ad807e00ec26648a988ea0f9a453c6dd0db628e2451c5a30d862d7a450ca450a4e28e244fc64f0c2d227636f86d913cd226e0b980f4809f0244027489581de0b12449c6dd0dbe2762448c22f0c55221e01f803d0bb121f63f185c5096f12dc15b4875834621d243bc629046a18c243ac231005521b63618af08037231c00d4867916621d2432c8b110d9218e455886690c3229c432485f919e218a42ec8bb10c1216e465885e90b3234c42e48559186216a420c8ad10b120ce45188549057227c4204823917e20ca40ec8a11055206e45488228fbb22dc40e4085913a021201cc89b1035009e0138038805f224c017401d803a1f72027c027009d012e013804a809b009c026401f8112007a023c089008d007e018801e808f00c40234085912a0212009c013010900460088084801f003c042401b9222006a43ac8fd003521b647c801a90cf23c400d486591d2006a431c91900352186482801a90bf245400d485d923a006a42dc90d0035216647a801a90ab239400d484191ba006a419c909003520ae470801a904723b400d481d9202006a40dc8d9003501ee03d801a80f301e400d403f807e006a01ec03d003500e601c801a805f00bc00d47dd9122))) (q (q (ReplayFast.packedGroup 6 0xd945f64c0f8afa2fde33e870297db19fc3824bbf84d61a125d9c3d3099122ee45d8ca8973701140088013001e217a5ccc171076d2e3602481fe970f01240fe4b7b84d222625bac0f109952266022889896e701142bf88cf0022003c687803d00760b2a5b1c6eb16c5193e2f0864e969312545a448e985a623a24aec6c312b92d8e24a8c4c81bb02f406e464f8d96193a5afc037193d2d261448c8e968f008c5f64b29806a2d7a588c5e3169110763648c46876710741d94a85851232da0bdc4e31621022e045817a929722f44a544658d8a1192474c6cd1735002e362800a8a531bac2944399873223a24b0c6e7176525762d18b6292b3177c54249558ce634524a8c4d916d125363628ce692931afc63649418dca2efa49ec6790bb103860ae80e092730984607409188de024249ac1a31a0d24c60568c8a925b0e9c2024823808a004400780131045218e0228011001e004c43149219652221a478c0ad19e1221e022800f0026004444348d7933207545294267808a099a44cc01117ed20d63c2880c8ffb06a41d385b68e8f0a3c15b44b7867a237223ec32708330b3c5c343a181660a8a18fc3a103c10116022895c860b13e42064045808a252438f8958855702f416982a0853312dc5b641cd95ea04020cdc21f0c55026e0e682c2812f00540634095869e1c12049c287056d02461d183e2808b011449e40878936154c43d407787862cda022c95d008a2dec4b0407585aa20ca02ec539075a12a202dc5f30ba901164ae8959008a1c744aa404580b62d1c02d8045012a025c2d686a2808b01145ba84fb12720c7c1e1805b0bb6256435f849309a6025c04980910c9a2e345cb85c10a9220dc41e8aa30b3a20143d8886f0a4612fc5a684ab01960b34058810480b70c7c0228b7512b21afc27d89390926134c4ae8097012a024c35386a50c6619343378669171a25344a883c30bc61b6c5cb85c10a9220dc41e8aa30b3a2014571884719961ec4437852300b612a430c8617097e2d3425586f30a020eb41d4819b060a117c20c809b08fa0aac3fe8298808b257404a874709662dd44ac84fd0e3a1c3c4aa8961008a25342fa866f178901164ae89590e3a25543a38b75096613f42fd892112ba256438789610e4224d441a871d12aa2dd43a384b309fa0fa435f849309b6025c04a8093178a1a9c3268669171a18cc4a886db00ba1674291805b0a0201cc49680d700ea01143e2881110d612fc5a685bd17320ada022c805108e12a430b845f008901d636d8b6d16ae20444988ae316e62502039c3550e0d01764ae89590e3a25543878961012a2dd43a384b309fa1c8449a8bc50cd2254436d80970d4e18cc5c6864d0d7e124c49084db11ae024c043807500e6226403b85490aca347c38087dd07120c6c379887f10f2204c3ef88f116da12f46388931125a032c087805c905b1e1407e455f8e8a20b42af446581aa156c25e446388ca118a3a3c95912ba0c7c3a34d21885a146253cc5f314f107ce16581f30589347e03a807300ee14d429689490aca1f725a4c4e11221250604a809316910c7e4a0856b063d2a7e3f187c5153d30b61458c2c81ef043408580a901ed0f9e20583e708190ece32183b30c5211dc1d24d1d85021a7a25bc6cd0d6e12da552c21f0c5d188e311823f154a112a623cabd1636311a5a0c4db1681346e27189109a3311540a88066976f12845db4d17892a13ac6824d158bee344e0e985d09a230d5c38248f18dce23c2687c92d0022003c00988609a1b342c4fd871b14d5342e387872113f9342624685a090a70164429863a905724840088013001e20aa62ac287059e0aca61fc391187d00260048c54990f00246434ca38012328a602c00918092fde0048bf691870024461407b801201ea45fc009117d01e600480788077002401d407d801201f201ec009007922b600488ac807f002401f48878012221a586c0091619112e004844a9077002441d40678012019a683c231044134163f1886b0dad340e0a383889a0312342fa840699ff12fc23084bc99fb035425e815b01f52d2e25e8b4b01f52e7e004803d00760a1c1448861173e206a67dc35515d133e658f84ac99ef03c41624cf589b2219233dc67b195d33ce33c870499e305ac07a4cef8d261672676c5f7160d33ae1f184d099d306e406582ca99cf126c2a984bc99cb121434e4ce3892612fa670c71d0035337e28c84790c5133761aa8af299b702f46634cd985ee03ac5844cd781d613dc57c4cd586be1c32669c2f7031a0e0a668c0b301f9333e1aa8704832706640c9829e999b0a4c24c87e295170ea45454b4b82f22d2a665c6db189d332626d8b6c998f125429684aa98431d7447cc799035d22ae2b583bf89ee132a042c1c111f100360d68c20801715641df84ba80130024005800d010a22ac42d872110bd0fb624984db017a326c15087b70f7e2c6c57a83ec901702f426d880b16811d4624a84db1682154c3a84cc581fa2d6415b4cc38e1e217a660c65d0ec932fe04e8118996717f42db48d3821e0c4a042c00d0016002442f808511a60034005800915c31c3c42d48cb856a22ee57082a0810b32fc659835706b202142b788bb119532ce6598704997f32cc3814cb7892a32da65ec0db097932ee54482b6997304b465d8520996732e46594cbb8c4e0c6245dc00d0016) (ReplayFast.packedGroup 6 0xd9c6c1856f10cd216635e80090d821c0642c857d0afe1c043828365110d1c0642c857d0d061c045b94859960a01cc3838703149a0d941b3866f17ce003c42c46bd80121af46198a550e4201cc4f94d0d81d613dc2678af30e060d9c1db4c338d7a1afc51480090ad6301e521871f14a9301629284e895cb0bdc1644a4d86ca0d9c00948b19b0227ca42cc8630e56006a368c5f30ba11b3e07382c8860313bc275896a828f02f451140c996f61752055c0f106a60b2a014c1d505ea2d0c2f98b9880131aec35e8a570d7e28cc00480ab14ca1ca43958a4d13fa00a400a80ef060222c40648061028e0534367828507120d4c0078d870ad23642367c1db06a234da014c029018e03ac60384f7031a018c0a784cb0b4215a406240ab80121b4436786bb0d7a295c35f8a3314d6343438f8a4d015600a40638c0705ee06345be814d071a0a0402740ab815602c400a801701de0c04064806300c205340a788b110b20f5c2fa8d5691630bd4592485983c2288c4da802b0bde2c8c2db863d0862147c5208b4913ce20b61a48312860303bc60382f716fa2c9402741358f0a30cc16540098d761af452b8009133a1afc5198135060221640778b2505ea3432180c6bb0d7a295c35f8a330be606cc5b38b0707be069c0088d0d06a62d0a09ac6bb0d7a295c0ea86bf14660f7402d40098da21b3c35d89b50d7a295c35f8a330012032c07580f101de25fc09a81db03b222646028859144602f418083a508e6173c53585ef08071c7453243018d560e9c1d884ad14222034021882c826b1aec35f8a3300121af452b80f1026a29946c68d32826b1aec38e8a6a8013078c35d86bd14ae1afc51981351aea100c4fe83010e5a0b1c52681db03b20024572885888071aec35e8a570d7e28cc20181d917720d4c1a8801107be365426844038d7604d46ba86bd14ae1afc519885907ba134426684030596076c6cf44038d7e1aec51986bd14ae0f741a983511b32004c2e788b10ad2100c27f4d758d761af452b8d0d05ee0b141638d751b1d176612e86a2826b078c35d86bd14ae1afc5198015015e1764603804f1b3627f43968a4d09ee335c26584cd020e05bc6c3818903b604d41ad8d369b370bdc6d082c68bb300540f186bb0d7a295c35f8a331b36368c69b816d06a2361c6c88d990bb1368e35d86bf14661af452b897f0da21b3c4da8da31afe04a409589e71482288c5428a6a9b47076c00a8d9e9b43076c162816d1afe367e0048d9d949a1c7c5354d9b93fa0c0439682c5058e29340b681db001235fa6ccc17508f209ac6cbc00f002621626cac5d91b2711e40ba826b0021364607784d09b1f076442c4d8d8ce219cc6434d8b8d4a1a7411d82829b1319bc3844d8787ba0f7c007803e97cf0764008868117cd36160a4818e90cf004c007801110cd360e4f6872d144d36063908a549aff076c60284d095ef2bdc07e4d7d8ba2076c4904d7b88d20f826bcc1db06ca0b0a6bbc3d3099d35d635d86bd14ae1afc51980eb07ba133426884f702ea293413384790b9e1ca42f78a649a73159c69c4d7385f606340844d7189261b145d14d6f84b60a12660c5eb0dad10fe32f8cc087eb10fc1fa4d6d8cae168c5884d6b8a5a144a6b4c6bd0d8227126b3cd6712d20b6c4b34d6785e20b844dc4d6581ce05da10dc21b0021358e34187049ac30cbc19680669abf0a1c6654d5d88261d6a6adc34905853566335866d001d355e24684f5099a102c072804a9a3329242928a3c808b011468c4009808a0022651c045194530160228c049187011446148bf808a22fa008c0450021003e022800e802701140094b0d808a2c32225c045089520ee022883a966b011459a404b808a012a026c04500990ede02283b680cf011403345d3808a22640078013002200fc2e94d558936152c43d405f89c2017a615c045002630aa5d3c0450af215ec5d348cf808a233c2bf857d001d233e022857f0afa0044467885a9aa71b2c55e8a891a7e1ad415b4d518b36167c22780c4903b0114009881c9733011416385d5173217426a7c70516f60b2a6a6c4730a422b3c28c8145191d352e6a5871d0e3e291a6a5ca490e4629826a4c71d0e4227da5e5c1751795077613481dc9a8f351c53586dd1481351e36c86e3147d351653186d914c9350e317862904ca088240dc0450022003c009881a9a8334345334d3f8382179c2e24d3d8a86147269dc0190852088a69cc045084a019c2a181210a392b162fc8ac49a6f03bc1654d358366069a647c16b191d34ce2f785d0970f18045c3499f85c2267a698c28117b134be0c6859e997f144c287815f197d32de4d88d29136a26cc390871d0e3e268c4d789a9196e0d641ab88330ade34b633a87029a5718043534cb79a5226d43838cb70e0934a64d88d278e1e26ca58fcb1f0dad03b607680789a4b201c5b54d2382e605d41624b3983a22ce2051c0a30231347e0e781fa9a2b076c2e84d078fc6222437f4cf182ea17442e7847504cd339e11e83108c4701142168425024e04bc033862300f532de23c85710cee20ca4d0c9a1051e267a64fc44908612d761678b5c991f02b40984c8b808a1c1c5cc8702990f01140078c868e731ce450b852d146931b607280c70219313607484ca9717305c5c54b3d808a087422544d5892613545d186b9078e0f143e68b3c988f)) (q (ReplayFast.packedGroup 6 0x188472188a303761bb431c820d077a306439e87ac99a71c3c5108a551336283c4be8af785d6010c6c180bd15ed329e3878dd898bf13dc62f4bb18c721d6a1ecc5fb0bfa176c2a0854300ce35041ec85af9a82085419983491c0e35b437b8d290b5e1c3c4708a5514ba266c50789cd1462168c1438ca68b5f294c4cc8a0d14b628bc4e585a307862ec210ac27f1ac238dc1c48cd3030a325c1888dc5042a08c471182ca87b315042a180670bf617f46f484c901220f642d782429bd315042a1806704fe358471f859309ee0d246f443d98a4204bc10a8211007e0f647204e4394a6257452d4e41802604b4290432793f20c9c4d84e239c4606da71fc5430b2631cc0334e3d931a28a451589bf038236ba71dc00914a61b2c4e54e398b2a0e2271bc27f1ac238d61c48385031a0bfa719cdaf0b8e0f0c5044e318b461712121c27f1ac2090a717cd610629388e1308e2284b30c4412c83849c5b09e41c44e2b85020bd41c14d6d9ada296c5298a0d143e28bc2d186571b8538a650f8e27892628ba278c9ff09e2285a6e1c3c309ae370a712c0d70125388e12d8242866f272c19b89f89c4313ac5024e1f892621ea235c46b08f21a8a61acc3519be37fc0094e1d9ba215946cc4e1b8cee37d25e8cbd11b31386610a80669c2f087c18c4e158aca165a709c669117d1cbe0ed82c28e471c8c3974e1189920ee44ae42d783820b5a6f9c0e7190d35266a48df29c1f158428c4e079b8229a452f8a57133a28444e78a330b460b7c2708df98786381c5a64c7b9bf231ec2728a009ab337044f38a6914be29ac52b899d1422373460689b505120bac665886b198102b6056803a9817302c4f3454d8a9a29a2606cc0d14452b863368d5900222b846b44283850618aa66fc42b19bd383601d803d15d1382e4da82e713f9377e2d28c22849f093c5178a1f09b625ea127cddf142613944b6420f86160c24127820e9bf71b7c6fd4e098cd21c225e6c1431799381e4378aa31a7d381638f8b9a9a0705346814e03851e272a700c0d916bd02a6054803a9bff18a4132862e9bfb0b5417689668f5328c451089b30f5225f2109c67f042618aa095c12b00f137ee192830a8437086c3154ba99462295443d8a0e93432ea44d04df992de13844b54df78ce637d2617cc2f13c937d613c86a28263003c0984bb1850e2ec26f9ca630e5627ea6f8c2170c5d2e960ba8ba493e315d46f683b70e051cb64f88a4b14ce1cb44fd4def946226cc4e688e912f927c64f889f90e4e29224f8c71f0e4227c26f6c575099137ae0b88c869bd30bfc1c64de7933a26d4620897e9bcb150c0334de39442124c5184de1943e28bc50684d7143e278c52d8a2f14a626c42498b6b0b460a246304ab18e1e279c52b897f136a284451180bd05da2ac46c1436d81020db26efc4ef09b225ba6eecb1f16d5376e6ed87259a92298439289f89bb727ec533872b14c5176613585d886db020c1b64ba5810205b45d2852095630a245584dd994ba273452a894513352ec61688bb09adb1c3c52e8a211462295450784931ad9375e0048db114d137565dd85631ad2004c0078ae195c22e6a6e9c4e109b227fa6e6cdcd144537462018a6b14ce1c5c531431f888e0c7a6e7c9e313620a241844dcd9422135c5194dcb81060da26e4c6570dfd2dfe52e89cd136628c452a897d0cae23a45bf86fe9b8f273c16a89b49b8b02b407a4a4794ba195c52a47238e4627dc3938a469b87124c5cb4a95801e006a53bc1c115290b3e53b89cb059e27e253bca6f14ed36fe0048dbf14d137060048a530d8629a2201c40314d21c463888a609b7f1b14517472f94c627ec3978a4a9b7b1f5c35c4dbb916627943748a5c9b730a3c249864e9b6f28242758a1a9b3b36744e786cb14ad100e38784029b63002436389ca9b4336846d84db5913a1b944f24db384d6098c3154db19b5229aa6cec6c30d8e271226fc4df141a28bc26e8a489777369c6ce8a6896c32eec5198a5716c22842589c289162536be2d185c29b3f00246cf8a2e9b5b28742498a2c9b57286c2d18a189b3f00243648a529777367c5dd8a329b531b643708a5c9b4f369c6d2cda514cd369e3878719149535065e58d40984b309452d4da58e2629226d1ca510786282a5ddc6c31775368636c86db14bd367e3648bba8a9b28bc2a68a488e471c9439189f09b37366c36686cb1451366e4df86c9138936666a58a6314ce1ca45254d978012272c3668a2e97eb11340f040d381a61db41a18bf49b2b2a5c15948bf80ce109445f4d8f82e205ac18c4d8d80c601941984d8786720cec5404d8380120bb42f186d69b0306fc32d85c29aeb15b42b48d698022365a5c5c5a31715355e13a8d1186a20e2a619c2810bee07f214cc8110f8a0a625f3c66b0cda321a141c6a30d3a096411785fd05052f2e6858bbd93f22cae38a8a68949b2b4436b4901891a2caa14bc2970ed9010602083f88d83132426583df01d2321a35dc56b0e11002636080090d76272442cc71d13991afe08989008d7b15ac38146bb8d82002435d89cf1ad219bc38186c100122ef435d89cf1ad219bc35e89b90afe15f46888d0e8d7b1b0400487211399002635f80090d7a21645264b738bde173a582c16f06322f2c1198222949b293434086830cde219c51683670e521c1c2b88a26949b1c14381836506aa) (ReplayFast.packedGroup 6 0xc945dd82891a820fdc24f815d145e0f0c3c6855d0f76204c41c827105d225ec0c681e50dee12ec2498a1e83cb0b341e180770b8e032c0f28c29020915764d889e3051216bc3e9888b1b9e0c1c08782010c56193434b866d0dfe30ac2a48353030a05dc2cf80e709f905764d889e3051228344cc856119ae05744bd87b70f7e010c174855d0f9e2bd450f8dcf017a043c07e8521019634a224fc9b113c6299c19289990c7a16bc19986fb0df2127c517878d0e360b34174897b031a0e2c1c3827904fe0cc461581430ace35923c6c4d7143d1c6e1e18289064a255c48988c9083a200c3db87f10542287c5fd80b71ae20fd46ef449f866626c4144899912ae244c464863d0b5e158466b815d12f61ef43df804305d21fdc5518af50376127c2e381b90aba0fe423d80ab059630ac5f38df4811f1d14400808e8abb13b450f449f87720f041de84c909a224a426980cb19a21cd21fbcdc113c62eec2c389b10512299c192899914a6244c4648db50b5e14044e581c1067a0b4446e87c50f921f1c57e87d11546222c55f82a11b9e0c1c0d5809d04022a3c315864d15c2171c37f815307860f041de855d0e7e20a2138c3c30fea1eec4038289064a255c48988c90542287c5fd84d709260fd405b8ddf0ee1057666b8c64816708546da80850c7a16bc30185fb0bfa1a246e085db177632dc38c871b0e1e233448b895b14aa27944cd8a0f05120bac6ac86d710d621bc4348afd0fa22a8c5448b1b0fd637540598a31078609c432686f90dee19843158ba90982310c10086b3093e0c342e2815d165109c61e18b1b083a06ec58b80770b8e1bec2ad85590b4a06fc0388c31165102ce17586d710d62bf43f58a0f14aa256c48b88cd0ac2335c4be8b4f0166193433086630c5209c4216809102a613446c88cd28167010c25982eb0dae21c457a8869110a21bc55187f712b6245c466850101661bfc1fb843d0ede0f0422dc45b07f110f60b18ca687ef09140df8b9b0b8e03c41dc87c081670bac36b886f154606ec4358afd169e010c3f5887115ea1fdc19f834104e20f041fb83f90b8210f42d28c3b0eba1cf43c780b302fa0402138c04305d61b5c4388af510de1d2c3a280710eca20043d9878d18be09c40be83bd03de2cc40598b289bab27346178a9c9ab313ac5104ceb864a0a241834cd3843600ea65cc2eb05e62592124c1bf0491329e0ad80fe98bf0bcc02186d710de1fdc047c3f707f210f40474ab18ab61bfa554c98505be26da042c5db042a17f42fd8bbb1b820214534899d142226d41758aa9156221ac36b84f309c225fc66b8a32956326d453589e7064a0a2457e8d5919ae379c5114aa994d626d44f38325142229a42ed8d4117762aa4703856118be25fc2798ab0810b02146538a6714ba266c50789b305d632e436b84f309c225f466b8a309973295432b8a0f10de2a8c4ae8ab3077228c42b08cd709a2132406584d319a52aa66e0852315522eec65c8a6913ce29ac50889b51446356419284eb19ae2ac265ccdbb194e233448b895b14aa299c4f28a5d1336283c4d98a210512195c2d182eb09d63304435886f10d220143f18aa3110a306424b849312ba36040dd873514620f044948a8119ae1bfc0b18cd2994f1c3c5298a5b133228344d889e3143e195c1928289194e1dfc41b8e4315660ee4517856119ae1324268897b09a6032c02180bd05d203f2653cafd19963104249897b19ae28ba554c5231b7637044d0808512be234448d8a5714d2279c5358a5f133a28444da89cf1b8e288c2d1832509d633044358ae315fa332c66686f317f6125c31b8c22810b268455488e1194e1c3c41f8a55133627346178084955326845298a5b133226c44e589e305a225140e0833d155108562d68214917f35844164235865a08d41884337866e29a227fc5791a590f6650783c314610d7633a870886b70d741ad8010842b37441ec85af167a08546b48ceb0b5e2cf46b4812d09fe32e428e8313192e054445f44ff869a350210ac21507b213fc675c567177513fe2d78b3d0022375210ac3d90bf617f46f285af167a30ac09684ff0a3a14842128bbb1a8235b41a6821489ff16bc59e8c2b025a148404884ff16ee33aa615c00f185537961ec8b3d0b5e17ec2fe8dc1177635043878cb714aa266c5078b9b05d604b41a6818502ee288406584eb1982334c43480e9163628c46e2c49300bd06466d981909adb15046f24d3d89ee34ba27fc5af167a2c4409685210122132426880e909fd2cf66d98b3c99cf339c0154d2981221342675cb3d162204b465c8d3d192e22fa59ec66d16792c460098c8719d516be215866b0c510f662fd85fd0bb60f642a485af14ae297c534899d0b462eec6a085630ac2159c6b48279181a295c5088a330786138443d8b11102a1ec432687f7154621c43518b61169a11ec0f483f895cb0d245724af7869638b22d7c5af07b215242fd85db1ad9244626b89108b5f0f642b08bba89e3195c5cb4427884e004a273c4f109ce38821eccbbb0bf617f42ed83d91a822bdc5ea848b0a3a049c2d7806695ef35041ec8da10bf617f46e083030bb6383c62f840f0122134426480cb09a632dc6948a57144629a44ce8a1115ee25fa694ccd31192244c5298a1f133228345338a5b12f6195c2d182e9008602f407e877f0f0220144238aa30c2e)))) (q (q (q (ReplayFast.packedGroup 6 0xbac61646d780121b5a630c56b1ae930a60418d3a808b09040224b8d85f62e3260bc3330e0d071e32d81c71b5d16be31e85ae94e729cc4da4bd1854225b43db4b5384162d4a496c3b9125922ee05e82d3117524d66ff89350c5d0b6614782d91b212efe33b881a96b736f44a04b4d86660c222a3c44f169a151a227c455089d2d360a8814b0719113e22786a6963f31842544aa9982e2c5a54acc2912f929ce5118a33101625fa526c011152927fe1748c9a81e7005c07949858a82107c28c45ad9baa2f4211bc237047a0e220aec9851bb602140ae8bd1136e37520aec15d010a19f42d649b786ae0d646758011001e004c670498582ba302c042485d8e121cb43858b5b19d60044007801310ba1c7c615442789b22c7c4a843f78e062efc38342ad94621c7c5134283939a1c7c4e1415d884e17ec14185db010a109c0ae8c811b72261438f8dbb07ee29144ed8a43144e0ab44e149859b7627945188a5514ba2c444e6899b0b460b7c43e8b4c87ef0214141842702ba1c841fb89f30e1604c433a8cb510450fde1418721010a109c6408db902ba00242ed83f7145636dc4e3899513ea0b7c0e08131169a19344378aa31c650fde0428283084e32046dc815d0012176c2d189ff13ae261455489d307ee37e44db49ff85061c840428427190236e40ae8dbb0bb627fc4f682ad137127fe2c380850506109c6408db902ba1a240048dbb0bb604c432688e1134227fc5008e3d142613ac52649ff855a29cc4de892b11ce26ec4c1849313fd04c63858b5b026127fe1e185a300121dac3b68ccb17461fdc5518869102236042e286d7158e017c0f48163011d0ab62d18009051e27fc24984d90ed61db46658aa310d2204436b82df055a26224ffc98b13fe0b7c43e84e11699320664087211ac9383e4f28e0d8e3e276a6dcc5fd084d359603982210e0e13fc1b388629717122c2a08bd4855b0f0c156805e884f0a0c6dd80850bb636646ed8d6500e6368c6fa8e071716109c38e8a31144227346dc899a884f002451689c9084e28744cb84d905be1b5a703c9e10e3a27926faca590e3a29725c5cda30bb617fc5c54ded9ab22d6a6d1ca510e3a29525c5c0090b46368c38e8a31144227345078493051e0f0c5c54da3801228b44e48b65143a36b46d184d9102220dc43584bf1bcb0ab45a642839b76296c1418de49bd30b444d842838bfa2664042815d145e294c2d18a1f092602140ae8a2f1b3e294c4f185fb141a0f0c27f828313960a3c60b8d3e9bcb299c52d8a5313c636ec04287251b32298403989cb1c760a3c50f8d65145e3794249864f133135966b287029bcb28bc1478a530bb6287c2498b8b078617fc5064bbf9a522efa6efc0d705ba0ada3fdcc190ff5232e06c80b7119537561ab835918552ff66cf8bfd145d35365288dad14b235344d74dcb88e610c26dac0811b95364619a8ca89acb34a45df8af29ab3020403f868497b719f45ed4d399ada34e428c4d4d8b4625b2694c4771a9916b621585ad0c51227e2d1889e884f28b452c89c9084e265a5b2cdad16ca2722675c35706b22e6a66bc9e5144228c44e68493051e1db2614ca2114622d044d9448f98ca1c1216bca531c760b5a141c2210e0e0d9c615422186ca1c1a10dc6690c7a30a4247862b04360a0c6378e1b0441109e2d1887c826304c45ea85190916121421341319ada150c2a0864904fe2bb40984cd38dbe33aa156c2ad0b8933463748b6485af0b5c4e54c6586ce0d9427f8c2a92db1ba44b64b65851e1f8a43ec869151221bc551886b00120b7c0e0828f10f92d8632687089623288426c8a3082bb15d40ae8b10855f1714157876c82bb2d840ae84ff0e0e19dc6f543698102020c33a83690e1104c6098801316c9109e2138430962315d45b084ff0e0e19dc6328b10990313fc6404ca786ca1c12648c4d314da37b42ba8c8b0995320638187070cee0d9c5cd4c658aea05c40b6852102ba34a262fc5650a8630d60c5859c98630bec1c5448f981615e42474c2980c601947094c0b8cd21c0a5f3c42d18692d862ba870296b70d642bd870896ab039401d47578eae1fa24d5c261034a077a47ac6e511e9209e4f982e7135514fe02c88270a7d2b8616a8b54951f0b9c4b24297978e0a5c39b49a586821bfa131c263062525b6144876c912b004c64848399ac20d2c1c4409b85ea026c44a8e0c9053276c14489a8903b12c425480bf16b520062d787f5802219b410d47f185aa26a23e4c2fb0f8f06341c647c1884a2a923c6c425029e019a38dc661078e17022aec00f103912ee0c68900893f123427a859687ff15245ea4301860232044b643f793a613ac4ea42b18e2a27e2138c2a1042b02f450f40e381c600ea0f2c5a50b8102160428dd082bb13441ff84ca80ef13841e182b100ed02ce4d282d51379021610a808514d6279c36f85fb142217f44ce8a6914ae246c468895f1b82176c4da8bbb05120c9417580b3144613ac36b886b100a2bf41508bfb1bce02dc66b8c0d0fc601746ef40b3933a26d417589e7064a0a245088a57123623444af804f139e070451184eb0dae21ac4378869100a2bf45518a8917de2afc1508bfb1bce024c46e81ab0162032c605818d020e13dc5198c0d16c2328402e875c810b08546da80850c7a17ec2fe804f1b82176c0598a5314ce266450689b113c6) (ReplayFast.packedGroup 6 0x294c4f1808b0ace158c2b28c2b010a086c06e85a314b63874247c2790c7a19b434f40dd8aca29a43728085051228bc5298d9f17fa212443f856514d2159c2b18c2b0a92299c70e8325092623d44088d57141a0a24372876d0f6e222441b82451226255c4648279091a2f14353864d0cda18cc37f8a5b0de6186419e83410a7214ec103820b0ec21d7448287a30ef20f1c38d80dd0b920a940f381c88437015c04585651a81022e52980570116168c52d872d091e15ec5d38d990cfe09e431e8c130435022e5368a4913c6287c02b8d910116123e6d38a6881172e9c122836f051228bc2498a531226367c2a48a67064a1b7c29a8bfd0f2a2e8c70e883110fe1d343d883c70cee1bcc29b8b4117fe123c31989cb1c36036c23d808b0b151a4655a869e8d170d5c5f645df968225fa2d6c97f16da273a109c00f0026084a20cc6770e091006007801300222102109c01110c904c631e8db2813f12741e28ba280af05746cf8a5313c60a2442e84190262168c52d8a67064a015c6e880731396084c04f84010c86317428c44019ba22f6c2d64213945e287c249897b049e0aac06b82d30f6e2a2458d8125812616fc25f409f8a8635b4651821317b6355461540578b46299c52d85a70b4a1abc5178a1f0926278c4898957119218f46058a6900ae1edc3df874d024a12ec50684d7013e017408785df0a3904963e78325145e25ec5a085230a3a043c478809f12822c4c50689cb06661234162859d07021a9a02bca5b0c7a278c5338325051228bc50f84931226255c4648401097628345c583c309ae1a2c02b8d210a3a078408785b70352306c15280b70e7a027c401805d0eba08940338d39024a200442d409f8f9e2c6c58986fb1aad015e26b8a5b0c7a16bc344850114ce0c9414484931226255c46485231ada1bcc112827f0d3e19b46158abb1396015c401805d0bbd015e3e78b1b128212fc04f873d109e1e6c02b863a8d17135c249887f10f2201c40987cf00ba355c2ef8a96880325ec05e8c4105420a944cc82cd03520a042db81ff0d4e100402645df8a4635b42558c19044a2a32098c41910ba28bc50f8a531b3e057453381311ba229844f1828909261b7c3f188110ed62a8c3b687b710f20c942c3891312ae140437a807313960aac4bd818d0d16166c26984fb141a355c2ef8d9a8d17148c6b686f30d161a445548b81141a26645a8c27b036a2e32399cdd50e0d04c650f8d9f13c60a2451784930dbe1f8c40886b90fae1db43db8803064a106442e8a5302ba04c431e8c0b14d21ccc446897b097628346ab8a978df614740878b12911b02f462487fd05491cce6058a690c7a16bc50f89e30512124c3f188110ed62a8c3b6880312ae23242918d6d168209fc4bd869f097619343368a0d18560f0c26b800b02a617245b58c1915760ea454b89ca8263217420c8a1f1b3e278c1448a2f09261b7c3f188110ee2212435c87d70eda1edc4018a531226255c4648a5b026229a432b8733111a25ec0c684bb0b3616745068b8b09a612141e18d57001612fc37d855b1626334c087809f0416082428d876908620e3c39e488d864a1b7c14480bd1682310415286ed0a7214ec30c822704163082399c85d0832287c6cf8a2f02ba148c2a18d6d16822c3413f897b14ea1a7c0c684bb0d0e378413583a7071208f42db413190ba10643448a1f1b3e278c1448a2f09261b7c3b58aa30eda1edc401832506de161c529891311921bd463289cb055625ec5a884bb0a4628346f081310786135c1d4864d0e66172460c888d038a1cd25a8c18d18ca272c5178b510b3a2834098846d0d360f0c6ea838b1a7e0bec4cc4dc590961daa6dec4fb0306166a20cca530832168c52d8d411b73302c6ed4b5d876a019a3cdc7890f5a2094107441993c628bc6cf8a1f0512299c36f84930d721f5c3e6876d0f6e27e418e8a530a0235046ed8c6513960b3c16b833508322d7462a81c519a62c4c11381af0f362fec3c5882498cb31943834d9b8fc620441e184bf02c61dac5518ac715521714129855e96a3123427d8e1490bb294c5a88d990b46296c2d78bbb0cd221725a8ca6d143e278c6cf815d1b222d443448d9896a328bc5a88a608a6f02fc29b84aa96a32924144849314ce2eec36f83250a6a1c2c3b68b1f00e6200c43c87b7074e272c5a086f312f618cc6cd8b51157d366e16682d113320a0453a8c2b1baa06041c54d95817e12aa6c8ca4913f21c9e3938a6696ff36a45bf4ca18b4e328203bc5e300ed22ee14388ba960b0024582462582ea189253bc5e114ed33060048cc09acb12546b24d838d920ad406d80d91b29034e36580d289ab1b3426a49198dce24625bfcd9b16fd32863668ca095531b24554487d8bca21f2465c6cd1195086e2d7821a80ef1b3403b4d178012345a1fac4d707e9109e004842684b30d2c12c4b0589b23772312c07f1609188e31286229aa707046a949b7936e352238dc6c50e352ace3648ab297031b2c5c04d818d923712121c065048529de3658a76998313ac6604d758b46360258bc6c9162d35ae2798d829acb1b746b54d3f8d9634fa02fc00900bd2d761438b5c8e9300243a44ae180122b826abc4d71c3d35562b88cb49a770a246fd4b138dbe2c4a602c4951809343617a8d56894f13dc2534c818ad6343226ec4dd1aa92436363890c985b)) (q (ReplayFast.packedGroup 6 0x38fc50e84d901ba159403989c900121b5c2f28e05132e120462f806704f606d45c689790dab035c15b85bd097d187610982d909fe1c92109c22101ba15941098af31c8a3082109c2d90442037410983611aaa097e39089f48427088406e861d10921a0c06e856504be0574110861d10aa0b646dd80090e061c1c109864d0d0a0ccc24984d90daa355440d88990022208c687828f1bf2332c3e2886b13c20b3416f88b293c332a436b882b0bc612ec20046d586660024458886313a226e42d18169051e1f8c3e2883710d627dc36a8d67156627824fbcca90dae25a42f189e1920227a2459cadd0ab9215606e856500e62eac431484990ce35544f6425f81ba159412f4213842635544f5472b959e13dc424472381ba159465887248d07187416c871d01ba159434184ff196227da341c0dd0aca187411088131962218a30ec72105b115ee31b86390eb915e61af870686c3004c007801110a90b6e50d84d914550b6611080dd0aca0b6457987031c8a30841db847313e234a4567852109ee0d7c49842d994ba0d8452a85791b760b6427f80dd0aca168c588800914c6376c2ee8073139a335c4348e330dad0b662bc89e51b7608841b080dd0aca297452a85a3144228c42498b1100122e6c5d589cd19ae0a3c43487e30f8a15ec16c8d5513f50b6616d82d90dae25f42f181831202283a2bdcded1bb515e61108813173613fc06e85651962376a1b0c0dd0aca378412fc7030e0e19bc4db422181ba1594110825f14c219dc381425f81ba1594344857b1bb5088606e8565044215e42c48d9f06c20574341871d0e421c8c12f86770e161c244fa89d1137227ac4f6825d0b460a3c26c84930d4a332c2468811106e21ac4f485e3078637946c0425f81ba15942bc86830e3a1c8c1b088b302ba08842c48d9f010627846fa89c9143a28b46d689b7051e35342d184d90e121db412f82690f6e2784147861d135e0b5414f86d7055606a42f28e0512f2387c4cb472394a21c2c458468381ba15942bc836102ba08842c48d9f0d06295453186770e161c246dd89cd162229744fd825d0b460b6c352848d141e178c66b88690dad1a0e1b080dd0aca08842bc85891b3e020c344872b1bea27ec6d189b71b76273458885a30bba1c2466b825f10d21b5c16682e1071606344be458995e609ac381457b86ae1c1a2bcc6830e050d8606e856506c21c1a2bac287136103766fd80dd1b3215e460540dd81ba15d4381870704d639146108d2909fe0d3c39140dd9b321cb406e8bab1c9a13fc71040dd81ba32446fd85790af6057410d8c070506383c6cb82ad0e5a36645d38be10e3e124c52e89b30b460b544b6880310d21b5c2f285e31336283c1408b2f0d5e33ac668897d152a16245ab4cd1830230c25d3ca17149629144d48cd10926168c19282d512da21ac36b87b70bca281455f82ab132206a44b98281171915ee2bc8cb10e5915e62bc857b174d37ee3968d9908330d5c20c42ad855a28ba06ec72d1b3237ec6f08adb01ba15ec3574bab8af62eaa726c677194d392e1d183e09c931ec425f4e478c7a18aa42dc12d10b539160b8816d08de2b3a610c00f1841390e0e081ee9c832e340d081de9c7f0b544d74ce18026338262cc75d0b52316271bc75d0eb21cf471b80d904a138f639b873d0eb21e24103832102360c2a118c2310445334652185a319a11b460ea86d099c700dc0198ce311f538de3b2873701b233fa668ca2713b6270c2498cd09c670b544d94cbd836a019a2a7c54f197935366a6886899c3003c008868919c11dee019877a8e37124c43588690fc62c6c2d38c3d0e362522712c3850716358412081490661281652185e3140917a67028a070bd22942710c6af01b911be23785209c3f01240fc4dfd85f2012413b42fd80920f9a0d8c1b103f207ec13d82fc94e328c44be89b3139a0bb4712499f859e29c44d849659bfa267c4b24d59836a07da237c46f0746216a386cd5902da1c325f4c2fb17d1187653189af064a278230dc61b0c3938761d188a89c2b012c2034e1386ae19fc384409f8b4a027a702c5dd0bc6282a5e7c27b179d2e9e5d386af9c0a225211fc27d03fe08fc350461b8d5e186a700c93109a137ee6ee872c9a271a0c6894df9801e004c0134de18af22c0a6eec3571ac5366e1b18d389b231a041ed85ce9a7301fc3ab41d783ae0042117c22f0445348623a84790b9d1d5e3ab8318993f097c12d85d091d328cc4da89cf11d225fa2efca230bbe28ca632c2170c8218aa2e6c5cd0d41317660d8267076e174201ec03d007e1752610c01300222ad260dc5d516f6173a609c47308de173a5fcc5d108ee17525f6c31f0c5d2f6e234859e972b168c30c4b8b892633225c0c4850ac61a9413f83791ada1672139c27310712db610b8ca30c5d253e2d18aa885570a1c155475b9182242c4a7875a963b11543254ab5807e00ec2684a979366273414389b3139a25f4546c2d3170509de13b81d103f9098e131831690bb03c4643485b8a42327c28e4849926214820c8c23d032121062498b1c8eaf325c11141e58d920f140f24047808e1d5c1d748319412179c4ca48138af620061b187068f370a1c3b84779806e00cc01a8b948e37036c70045358dbe2fe210dc0571361037606e84ff174e375420c40dd8e0e13fc6ea408b906e34fa02bc057143e) (ReplayFast.packedGroup 6 0x130661580110026003c66144018086023a1ffc0130022003c42f80271ad21c3c615436180120b7c0e084b684931ad4145828d0e7a2ca43b486630b85091e1a482ca84271b9c627405b85be00244348a890382237419c833b051e2c6c561887d19421da201cc869151200240e082df10de2a8c2f285c30d6a0adc15981610b4a171c0dd8b1b0e9601dc06b80d916be1cdc1238248804f016c2ae8c2b190e004c0088899001e00e44318027059a0b7c53c8860804f30ac5cd871d04261abc02d855d0bca00e443188ad0dae21ac41980110026003c43280dd0fba22b44028cc701621f8429686dd092a016c2ae8c2b0bca00240138c87173e1d24665882b06c2063431e8669020e18a427d84f7081e10bc222844907fe143a03ac3a71a01016e00e8863007330ac3908b9a803b007444a8c2b00721c646b44039803a22540088013001e009c44c80dd0fba00e42ed865504260a040fe81f9059a0bec0d4883310562e7c4328525092a2b6201ccc87113233ec6878c2b115a00e403a86d6807f3384615403990d62bf400e889518560044009800f10ca1ca410982810bfa2aba00ec01d10ce00e42008c2b007e208c2f1805b04260a0445680130022003c01388990bfa07f416686d710d62bf4557886483f735ac05e8cf8807f016c10980110026003c01f88990bee1752092c86b0dad016e00e8867002600440078b3318c22ad201ccc2b0022004c007803f004e321c27a84cf18c200bc38b801a805f1234300840a803b30ac00488ad002600440078039004e00740178c87113213046b480dd19f61f74687849b0b6a006c4198b9f05aa07ec32a86d710d621bc4348afd0fc62a8c5448b1b00b6208c2d285a7024a175c0d484010dfa20ac06b8beb074212fc128855516bd1bf627d8b2c8cab30ac0088013001e00fc44c85db0bba175441141fb81ba1f740098011001e07ea092c4c11ad216d44198c2b190e226467d8d0f05aa22b4008800f0026006c2ee86d710d62e7c06e87dd0936002409287e303f71b7442f412598560b5445685dd0dae21a458d8a8910de2a8c24d8009002600440078039004e007401788990b4a175c20085ff03f60bec41580d70249175e56185dd0936002443d83c300be155432a45b58bfa0a042608d6901ba1f7424d8c87113233ec6878c2b0022004c007803f004e07f40fc82fb106620ac06b86fd080216d42eb88228dfb123420385b30d4d16d602f8b6f1ad513066158009115a004c008800f004e22642da840100b6208c5b285e307860a045c081fd059a0bd417d86d71066343c415886f10d2035c5518a8916362b8459b86fd09812e062fe8b6480b70044009800f007e226402d45b58022004c007803f004e22645b28281091a18040fc85b5080d2d960098011001e006c599c71718552c1e140860117892abe0098011001e009c44c81fd03f20b3417a82fb035220cc687882b050e2e0a53cc355059122b6008800f0026134c4568c2b0022003c0098cf510cd127624e85a90fc526be06584ca8cab036455785c70b8a19545f9444d93661c744d740e5889a114c2ce4041831a34bc086847b008100ee07480e503ae00ea348c985193e19cc34844c7898e05cc60d41dd83ba175242ecaa31c2100f653c83dd03aa17cc5fc86d11a6e00f45dc8d3510b9063e2cb859f0296063a57cc47708152b7620a86590c2d2b3e4a180dd12bd2936104830693ef289c2498a1693e3303406e858887c30f846bd808313ed16264f88589142527de3388d8a93e316245e449e193f614b44f54985993e2cca41ac835020122ce4e78a571b3a0704049489183520a9a1e0c3bd07822a0a42acd19143d1ce639c8a3f149614945104849976a0b1c162856d0ad2099a409c5691aed1cae2d4863a8e4b16ac3f1472387461a0e60984308c83371c53443b7960e29e41a983b68c3b0f445e145cd943e34642c484aa83a7012417d81d3050230cc5c68899036a012414082fb186617340c0806719a20e340b8814d020917360318489076a2c342e684068b070bec0248e4103f916062c080dd0b05021606e80848b1312542498a2483a7074c13a81fc8acb020c03f827503fa099c1c143a185da0a341d043f788da11e42cf4363892a2902110c4cb01d2308210dc333031a30c20aec9ed09b227aa06ec0dd0aca05745fb83f701ba15940ae8b9d04421c0c383867f18560d8c10d43f782ba03742b28bf701ba15940ae83f70b12057406e85651b71162660580dd0aca384c6aa821289ff1904448869e87ef03742b2868905b326dc383422181ba15945798589184205c40b68af9159e148427a80908427004c526415d8426057411084ff14c108861098de1010203742b2868904422bcc38183f713e211cc23b85790e5508860ae82131bc2086c344815d0e46299a109c15d044203742b28c2b04263914579421382ba08846158813043605741108c2b14ce03742b287031aaa19bc392415d81ba1594341821302ba34a4381415d8d0603742b282131bc2057430e82d910aa37d216cc61d04be0b6230ec68301ba15941098de102ba212442a861d05b21c7451648498c3a0b6439089ec8c3b1a0c06e8565042637840ae861d1092215633a8b810e11212606e85650c3a01cc34182131bc205744c282d91b76002438e8da31c0e36b44e485a316ca0a3c3e2881110d6))) (q (q (ReplayFast.packedGroup 6 0x24e240dc7210e1e274440d89e6977f27444f389dd1aaa2efc38287030ade0ffa5dfc675177d32860c6866290930bdc4244c9f9c1e278a54ec3d71539206e6ee881a993b05c407a4c91834200aa271cd7509c60f0c24d86c90fe6204425f8ac301aa023a26ec9d309ba275a2dfc6cb0d6a16fc15b4c7b831a0bdc1c5481b965a2c0c6aa881a98b718045d64beb93ca14d406e889297c30bd41c24ba9957620aa5a1c3b7168500767268ccf05ea0d540398675058a05cc00e4ba7965a1c1a3d1c7a303952b760af81651b9d2936147873d0e6a1da46c38a4c953b13d453c4a7189ee2ed241ac835095529663668e36936f1ba471e471b89b21c6a2ebc4e10bad0926356824890471b1441142af8d960aba465c6b51941173653685cc83f713bc0fd403f8b4600fa38bc00914e11c363708ba68e0305bc386409f8d92027a33cc2871195194615487008a07140c6cc46458cf21c5a321c28f17c1153e2d18adc85b31b2c54e41c78d9a153a097c1291a71048e36581c680f3048c03c411d823a01e2094c12900f103be07780788187030c03c40c7825e01e204cc09900f1005e00b80c68267005c0994015802a04ca07ac01501e909764f089ee80b7084c52c40418c7a299c0208dd11b32303c4db8af2808318f45318a6714aa17746198a3f194628c424d804112fa139402d8d491ba2140c0c589cd05c2035c36b886b10d2201458d8beb00be1524507825d09020b6212ec59d0a462a5202dc63d1b31010631e8d99146230cc51f8a5514ce18f43228ca30c863524588804100b613ec12e89cd0a07321c6e8425d9442298c52a85dd04ba31ec36b425d9462295450783c309361774004895b122e2334435886f10d220145518b1b0bae2ea42d283a9055e140c254405b81960dbc0c48a630bba00244ad8917119a316c4328a211336097408482cd05ee1b5c4e689b310d2036c0e0828700722a2415986510dd6016a12ec0cb10ca266c1f481890936298c2ee8009122e2334058814f029a26cc17586d7084e21ac434852b100a2bf458d84ad185a166c12e854905ee30fc4e680d911f9316e0c48a630bba32446b9814f18b5324650783c312b6245c466899b009e042c16682f70dae30ac4e64041946218f45318a670bba010427d8a21141e36043d888711ba21b5c63d89cd190f311c5994c7b85aa1132020cca3031218f46198a3f0c8a190c0208a671ba2298c2ee8c7b190e1a2c5964c879a5e166c2408045136e0e1a63dc009059a0bdc17d86d7139a26cc4cd8869050e070465d4041831228c424d8a6314ce177450783c300be20543d887f710e2374462d8045029e1b5c166804104ba0e3413a8b2c98cf155406d8948952f2a5c5104149829204fc5584c618a5a1d4262dc18b18b5317e4f7849513d5227610e826c8abb311c1b3855c8a6b14d444e89e4989f03746e84c3381ba18f46e848779c2e364c55c481389ea204a22acb6f0dad08ee22a8387070a052c11d80668e2f21dc38b4c31854612b461f800c98570b7c004886f10d200e45518a891636354c69f80db0d661ad4650846304aa1da2424c0eb10913086065809281170f0c24d86cb0b46084c0454c1594c61b746a280dd14752fe662e8bf91a420b046bf4c0d82ea317256bcad716812fd61ee85ce914f229c5fa8a5c98170c6c18a4bf78afa34b25fac6e7147d19fe33e867f001d2fce20a8d5c91370b14161889b002a06da5f0c33d19512f26040807f0d0d02be0578078978b0d641c44bc3828a0c4a5d5c9e7051226d21b1c36314452e9e19e8dc884b709a412d869e973f0d640074b9b9c9a2cca5c8c27906ae0e2a4c0c98116c908d622a804504692e06142870496ef35bc161498193020bb44b182ef11c20b345bb899d0e1e266a5bcc2791a212dde0c683550716266c38e899704f22cce0398d5516652d964c8871f133516860c684fb0b412cde2d387e3033217120eec1dd0b9d1f5618687d50a252cce2b7800e87f70fec5fa4b2d8ade2cb2142c4790b0109761c3838d04ba0a12596c571001d1f563da87d495df39243ca46cf85f21b3a56cc66b0cda003a55ac28f193a237254cc2f516112a362d18a44944f26a4513897316822a64664457f8afe003a11ac313046a05140334a8b850e2a3226dc4db18ce2ffa05ac49509da331c254805d017602d45454ab1843e0c5a44fc5a517210ffe1ac835707fd142631a889f0a121bca1bac3751b092abe5de8a6694ff0f7453cc4c90ad2133426384c8927b31ec517897b09c62832488c97909de287238bc6790e2e24f2180c30112f6287c2768a0c9133331c2968a7e910f05cc07b463f869a003a03ec17516ed01ee2fb828103ed01e603c807d00f6003a222c6670c7e1a84222862890fb37446a086670bee18f468e48679ac20d341c44865831a13ec5f4486393e228cc2ef8a990b592186511852d1481217e50f852d147920ce3398671001d20ae2ce859b091a13f2411c92915622a023eec3d5116d1eae3378c14805f13ec024802e8e33035c6548b7912991c5e49c86308dfb182c28746af806600d404988e68cc70bec57746558f561cd408b820e8b6b126c554455d801e15bc5fb44f1892a154c488403f8aa613c2009c367001d00466da870508f21c1a007c0110026003c42f801b8026003c008855d007e006a2aec4c11ad20ffc411866f110d) (ReplayFast.packedGroup 6 0x5d41338d32845b0c94144822d04be19a436f87d10e71097e12f8a5a8a2b22bc672422d8a0e1a2406e84430fc22bf457188050dbe0c943248b9b1afe296c51c88c1138e286c37982d5092a2fec1558abf12ee08b40c68853086e10ec254850f1b6e152448045078fa21b7c19282891a9618b42838515148a19a439cc62b04020c1c19987048a2b2bf419282890c5a292444a899105d62afc0d587eb001222e448180dd109e110c57186df0e721bcc31b87e50fc6125450b45078c5a22544c88afd14920bac55f81ab0fd6002445c890301ba213c6a584430fc21f4457186df064a0a24319863d161a1bcc45081370a6225843ae86bf0a0e0c2469d8ccb0fc60ccc60386151b12152428a48958c5a292400488b912060374427872d1a96110c3e88afd15c61b7c19282890bfa0a044d7833306b20d541ab8cd316260a0c44a8115022e0b5422c8a75157e18cc31e81950de622844b08a4c935f1cb46a5862d15fa292406e8ae30dbe0c9414489af054229cc31987390de529ce14085fd1a3a29d433b8895142e334455649af85aa007414148cf8bfa3472316cae3064a1b7c06e884f0a4e1bcc38f88c912261cb46a584430fa20a243168a5b0c6e233c22c89af0666334c5898209022604545d849af8cea1c1249cc93914a5233e6ea870715ce294c3828677119e28bc6cf89398936332a316cae3064a1b7c06e884f0a4e1bcc319871f0e5a352c3168aa09167125450f484f947a1c7c51a47e58fa2258430687e48a0f141c5db81951a7518b63e886691baa2fdc31647e58d7e0c2a316c7030e0a0ccc0ba8cd30b020804238862c8eb734846064443888624ea324cd5515b21a2c68045d98bee3472248c2eb05aa0bb4491892b123e0a041aa8c7a88872b8c36f83250512110c379863312ae002438787210e3e1c744af8acf1266251c4a984950922002424a87e312a62354036806b00d2015444b805100a620142fd85ef126e252c275889f0426169c60c863b0e7a213a248c06d00d601a402a805100a63554672894b1272084c3ad444392ae14b43878ace872b0e5460144378886110437943cb84f206343e3838b008a17621cbc3970a1e30f421b845d075e1f941e5427d81ba374463e8d6d135e037453488b314d61244324827d1a1629d435382f5199e16541c549af81ba2eec06e8543135e2c346e849af81ba288c6b688b314d612444d789e7136a2eac1928a731ba209fc53a8ccf133a29a45358bcb1ba209fc63d86a712fe379c24684ef15fa28444358d4c935f03746b688b3092229ac6e88bcb04fe0d241968c749167037404285ef1ba1124606e8403010a12445354547846e16da248c0dd1ba203744da80dd080629a452b85470a4614045678a73177635b413f8649144629d4353869f091a16342c8864d142213ac2f186d710d62014459899d036a16dc1d3849116d6132451948b390d22a2452b89cf11a2246c01c88b3135e28ca539c0dd1795100e06e8d4101ba100c4e78dd71ba203745348a2314d626d414385470a4636b463e8d6d174a09fc32486a7133a1a7c68c8ce50b2206d467c85b713ce00b41928a7f14e5100e06e89cf136a0a1c201899d14d2375c5118c4f1b5a2eec5d2c0dd14d6151c29188d1123614045678d6d044a09fc324869f0d4e33943338cf9091a297c6d089e714220c942758cc110d620145718afd18321bcc55f8bfb18b218dc5a3440381ba29ac20185f305f6037443e828118fa35b40c681b50c920e2c2db8ba51b7131f606e8bba8a8f03745348e0b136a30746278281059a31f46e382ed12fe2aec6da85471b730a046b68d591a3a29d45bd4db581ba2eec6b686491ba1307660e899c9b5b17bc0424c59900a12a43f1844318b136762fb80849b271e740d74d858e861d743c5873d072632fa397c72f1be60b126c0c23d029a019a6bfca390a5a286a6bbc487076a1032513ca27142d35be31986f29ad306144334d67987a20444028b6a9abb1c14678ccf10e05354e4018b1b1299354619282aa954f2a9c131851d0a3e11c40074aa7825a2a9a5bbc0090bca084c092423986aa0bdc0c68c7b070e08e45bb4d4d8bd60bcc36b4d459bba2e9a590c3c313d1032659084f907ae2c042f880e9099211e40644d3f89ca1b5a69ccb2d1002003a5edc56b09922f6c6a84d3784d637aa54fc703194e2cb2366c6cd153d34d650c8a8512e934b668a8cc2816b14b405a4d2b92e202f450a44b98d92070425c85c889c7010c41b84e295f32be434340d58936155406a84bc96eb15b45ba45c18b8a094c2e0457f8afa15fa694c2811a3312346954d11892a1d22682c009093613846824aeb8d960a1c57582aa9a1f2ebc680cb2d0e0533e60c2869b0916219a457c57119f11b1636288ae99f715dc2b9800e99d71a7c53a86869527010c41a46db95fa1b6c1928289093a2a4c1504ce5906633946754cf986b2362267ac5690ada33ae419801b04f21a7a392c2910e4900ee1ee83df0075338641986a099af13ec6844ccf86a20d4c0074cc984fe019a661cb2d0e1132ee33780949947328c0b58014994702b40b58132978b06145e24bbf9a5e386c5964b9997320b0a40dc9e313ca383c70387210e1e206c5df484989ee212263ec5f30109206e40d89e294f713dc53d46618cc22b3249cc6690e0a1c0c314847107fd13fe3338c7d09fe)) (q (ReplayFast.packedGroup 6 0x10dc08180a5143e14e42574103831a198c14082fb0bfa07dc5ec826702ea054c3c381ff0f8e08a408d814d020614042a2859a8223244c09b8111161a1cdc2db838f03c10b0627b8e28835b08543e8850914c206344cc86630666334c5898507035209c401184430dbe0c94144809d027602c40c6866305f60a042fe822917b2099c0fb406f8a0e2eec284870f1226015c10a802308861f843e88afd15c6201436f8325051206b40d582c1094e0b3417b82a11396250419e813b013a334c2608a0d0caa134c27b8a1f145e124c02e87430ec21d64006878b0f5e1b6c1ca8c6b0a6601bc296811a8cab078c1928ae30fc2110c28482150046015c3878507177606b457e8289094e0b3415080b10fa20bdc4e5894102760cf466984c1009e2834100809d14c20b040c688050dbe041c3458a5b0c7a287c32a8a3d10be1bcc3fd88528cab298431e8dad0c56195456c47fb892a017426b8a2f01d22b64315468b835606b44898ae30d161bcc2528a1e8d17244c31b860d143e2d1c3f1465583c6013c0838a0d03522b8c0748173145e166c29186f30c6616dc1d385330c6e2fb452d4533835606b44898023100a287c26b881c8983063453089130dbe123425d84fb0bf6311468485490a461bcc31986a704f209fc2608d6d0ada28f42c4850f163210ec42944a78a0e085402b85090e1e29845dd81e30582063422187d115fa2b8c40286df064a0a2425389cb12820b4415080b10276027460180cb121a1f2c3d88533091a12ec27d85fb188a34241e58173098114ce0f18c030196244c0118a0d009e043426984f7143e28bc2498c8900ba0032253c507042a015c284870f14c22eec0f182c1035606b40c689130046110c3f087d115c61b7c192828906062de42998a2f0d1636b42fd85ef147a013c52989390936154c3fd889f0caa116449484a716261bcc287843b0d7d1a2e19286df15c6015c284870f14c2141c5dd81e3042a06345bc85330582008c221828906061a2c02788a10ff706345bc8ccf098231ec1c380e704fe3214082468b831a13ec6228d09199e31ec1c3827f190514ce5be804f097617ec622856d09810b066df88491bad015e2838dd100ae369a138cdd71b820bd40ea807a80af2bf419282890e1e25ec548870f12f60b0402b8303133214cc4e582d304e114ce17a8bb084e31c3c4bd8afd064a0a2413844a79226085401184430fa21b7c19282890a6614c425383091a76089c48244a78a6214cc10a850708861b7c1448117094e16c62fe8998894f244c011800d0bde370444f8a5280af015c160c70f12f62bf419282890bfa2a444cc40578e1e121410a81a915fa2b8c36f832505120c0c4bd8a1f017a31046a882a11332272c166828103fe07dc353804d03aa18cc12e86f30582217c4098056842b141c57e832505122e84152868b174e085428382890dbe0c9457e8ba1054a02c43458ba714d2244c5dd8bcb00420b3422187e115c620140c685b11332300c16889cb094e2de40738dbf145e130422c8a1f09261f8c4508dad0bf617bc51e885f141a294c49c85530a1e1bcc26b85a50b4e10ec3fd841a91431b7c5178a1f09261f8c242891315c620145ec827f188a283426b805d11422f542918d6d0de628f431987e50d3a19ac52d48a1890a158c23c885f1141311624284bb0b4211e429188a19ade1a722d8c50717762f2c0c682890dbe0c9457e8ba1054a02c43458ba714d2008416684430fa20a042fe866317b20ccc6678cd3162636c409d809d04521304133826b03ee16c434f44a5804214e425288a10eb908a6100818d0cc6244c571880502a605d40b884bb1ae6283426984f7143e28bc24987e300ba0674114873d0b4a12745298a5b181b199c72342298f121d7408d82290a5a1bca601c105021213ec0274bd9831a2a0c3e34bb18502333c1c5825d030a34a4260804d04ed2e9e5dd8bcb059a0bac176870f1302371c4bf8281174b22cc0c687c7169b333c2fe8a83890a29d43528bd9008a33ba10ac21512f522ce1408c7a8d17141c6e845098a0e1a246e845078022376c008850701ba211c3e88ae30dbe0c9414488b3147a29845418a530036296c49c8509169a2bca00dc68b00352ab62b58e1315592a0e6a2862d0d023752459c507150622cc00dc62d1aaa19f400d4aad981e355400748b3802222cc6fa4a83802222cc3458df4935f0544236859c91670c94571871d0dbe22cc379801101ba28ec2968a1c9167002400883250e3a231448780dd14760a2422186df0c6e1f943f184951439228662287e28fcb1b7c2d586390fc91ce639c891284bb0e146c68e2482ff1c2c33a8cef030a006a008c6df00222284390850715c60c9431986f302fe0374316825c91432b8c19286df0c661bcc116c0dd10bd05fe29186750cee1a4c596800f0b3a05fc58640118a0e0374144822d002219bc33a8677001e228452989391166332c71d836715e522ce06e88b31479228600886750cee003c337822d01ba0a2439089af06b222824d7c0110a0e19dc5d349399b3e28f449c8a2e914327e44f98c5f0012332a44ac91311922a0a3f5ca3d0e4227ba39cc72111dd0046116850705120c0c35e8a9f002218b6382870306ae2cb2008cd9701ba18b439089ef13da126c665801113e518b66cb80dd147a28bc24d8ccb14a6004657387030022) (ReplayFast.packedGroup 6 0x32446d4031842a00dc48385f311ee00d447d88e3006e241c2b58a8711e6244c01988db05da00c2019c4f71a26014a018c91309d600dc4838009006200cc05e80fd0efa2a24357803d06ce2fe201ac8f712260214473811b0966244c00484d919c620643e68037120e00d401982b9035a0ccc5738d63121e2cb43948902810b06ac4818085006e07844834215920606ae0d5891283c30d546a241ad8966244c00484d919c620643e680350066305c15c41958e0a1c0c6d9857e828f0bdc1aa8af0806f244c01b80858e72245a01bc1951236078404288fb001206b401b8bf707fd00de04288fb012623ac0a3890b0b4600d401b86bb0c9a245c2e4883700ae238a107c57d06b9051e334814683c3243c38e8916828f303c1ff870482370b544714085828e23fc24d86c91226021408d8c50810b078448985dd121e021431e890b0b4608544714085922e07842f288df0bc623cc2ee890f03fe246c0a388ff010a1b2410788f6842b051c47f89170dba07fc48d849b0d9200d401b8811102a1f8c02b8aa3050e23ac2e488e70c9a2e3a107c4b309b2338c2968811100a238c3908b4100ae23bc46d88eb1a3a0a041a780890cea33445bd41ff832a244a0f0c913028e23fc24d88f709b21de42d1890b035a245c387871d0e72246c324890e835b240c0d5c71f122d06563878916828f245c48980dd0e1e246a042c913010a046e26c88f6810b238c2dc808511fe126c2ed86c9006a00c401b8c510236205417587f71546237c2e385fd0bfe243c479868d07f1046e36b8b6f18a104462fa898482072fac44986eb147d01be6e98a0109d6284a036c21f042e04a408f842300cd01ae3008d1c80d3306406c8d5280a715fc36040118022255a028c66f1ab90046035893b00a22b3c4af8069126e01bc4a984eb0206014c049892f00da0044491828112b6249c542891f031a0bec65087c917222a0c5cf41038022248c2fe811080d301a44a38103022301bc4a9410380a2257c008892300da0296300848d175a2cb45838d29050219d40078185178a01142ce40939a1e2ebc33a8d3881130a0417d8b8680f301e4033406d92661c844ad406b928e01a638f895a80a7256c029871f128d01562fe8b0a80a7249c173893300de254c248805112bd0046008895700a31c3c4ad401192b601a4035805300da014402a81031296255c2f2892705d6022436b81110022247a044c92712ae1c7c4a38721126602944a9895f00d201ac029806d00a20154081894b0bca21bc3a58089173624aa008c957124e0bac38f89470e4224cc052895312be01a4035805300da014402a81031296179400488d5112e046c17b892b03820a1c04487a70f4a004455e8a89125e024c159834f068e2bcc3ec893f119612d42e2411b89a6255c38f89470e4224cc0c680a512a6257c0f18b91165a12ec6978937009e1214270810b115a03a449f411192ae13bc49d408d817a13b4598408980d201ac029806d00a20154081894b011a02241688e42805708dc01541038206249c4ab82eb12b61c744a985ef1276046c435886f10d21d2c58d81950bd624dc0888147116d0446221892f00120ee41ea83d107ae24fc26c8c3d0a9206ac4a1854b022106ae42d846f03ae031a0cac71d12a6023404481ef037234cc0a3c66f0e1e257a08dc2eb0e3a254c08d8cc1126d046e2f7871f0223251c246870f0e42257c499866f115e261449041038206046c08886670c7a16dc5f88a7d07f61a7208dc1e310ea02946068952822317bc081c953014b255c037c71d12b5015e57e850700ae01bc60e80a517f6288a052c0a515fa0c94144850700ae01bc534899d042a06ac5f7800917761424532891b0046110c3f08ae3100a1b7c08181110eba2edc3f1811b0de614b4511411b8fca214a088c501086e14c4379843b14460d8c6f3850f0952152427584bb1421040e0528afd064a0a24283805700de2eec2848a65042a06a457186df148236b408181110de614e45114111886a09f431986370b6e297c24785af17ce003c51181e10ace12ec6f341038a0e015c57e8a6900de2674284832505123074150821517de002448d844315c61b7c08186f31446008c3b088510eb206ac5e380b70fc61cac0064103842a008c57e850700ae29a4037899d17de110c3a1878b0ec21ebc3ac850914ca29046d680a500122eec2c383250512307415081ab12361f4436f853d178e02dc3f1800d094a169452f820f14ae30cc08d815319c902962838bca80df141c052806f179502962838bba80df141c284805714ca0a04534806f059a0bb46e38ba512fd01be283805715fa0c9414482a1014a141c284805714ca17f4192821503522bf414482a102062844058828100de078c01184430fa220140c682fb19422f640fb833304ce334c0b88195044e04240d784d309ee1e7451189f100ba1d82081c2810c022e34052c14712fd01be283850900ae29943e88afd0dbe0c941448bcb17760a0403782a1169e04ec4bf821b061101be283850900ae29945e58281177629a43e882cd05da371c4bf88b30666333c5898bd90226367452040578a0e2f2c10a80230352142428384430fa22b8c40286df064a0a2418180570e1e29845dd818d00de2664140827105f6198c3e383331b1a334c5898195044e06b40d785fd0f2e1e745c681110ec2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af403888570cca178c1e185c500121db40cc81c91a9a2b2c20044918bc62aca211cd6316590e46288850f013a105c209800c838f1b9c44941c3961a31ba0cfc6eb119226c419286f310fe21e43b887cf0942128c1848cd3022a082c39d40c19b321cb40608a5b0c8a294c6ea867d0c7a18a4238813e81831cb46ea8d990d122fdc39980dd147a28bc24d872d06aa365c2a6834f13c61bac10a89cb1baa11641998a491192287c42a8a6d0fc61ae43ca877117462c7c40887b5096a0e4425e81c710a214a416880d901821dcc3ba843b0922108c0e1822b033d03063968355139628bc53680dd147a126c6cb854d069e08544f186eb0fc6204425e80d914921e543da85290e9a173419988c910aa1dc425a8b570dea0dbc44a80c1111e0c9439847338b46294c39985ef0eb522565368855143e28f4517849b0a9a1bac52488c90fc61e543b88b5710221d343da84b5097a1734428852901b2108c19080c091271dc425a480197ee2ebc007857f1001206650f8495042508b6379822d179500166bc8d91001d00060028001103121ce47c83d487430bb405e8b8307420a9c145849106520e3a2fac15701f9133627a84cc819313dc0c680c8899b0f5c2fa8b6714fe03bc266485f84f21a54661435986ae0d6400786750c59216e6948ca109f9214e13f886684a30a1c1284851882614ac2874849900a1acc6d584a909560e541d685bd0b56169c527484185021f2241fc83f09961f346104829935a02f44bb48239826392a2b4c00f090a15a469e481d802e2d5240cc365075d1fc63838d2317011eb604e813b02311e8e15a8b5901f91df625287ac8e1704a418941a1834206da366c143194516f605b80bf0e7d0a3e21d875c84bb141c3d1413f8e0e1c0c33a83fe824715242a68d4b055a1cb45dd8a6d0e3e037451a8c93027e1df456d854900e60a0c53687f10a921c2c3668c0700e60a0c06e8a350aa2155424d88b900121b5c4378aa3051e38242de825d148a0abc149829102461922147c00906660d3c25c828f1c1d204e1ac8cd08d9b301c2f286cd16ca0ffc007828119a11b3660385db140a1794597828116c912e64358869113e2a24367425d8a9201cc141870b0012362438485bd180e193433a87e3001e1f1441b81810cc62d9416f84b8827f126c38f8a9b001204fc14183551962362470485bd1c1e301c52289a9105225b4176832516ee1edc1508b6505020bd412e8a72827f04fc14389a885c3179401c86d6827f035c170870b001204fc2de833306b232a400787cb0f9a19d43d88873097e1b5c1dc85db0b76173c52145bd9b1238245468c06827f035c17080090d9a1f8c57783330f8a21ac6c482b70dae16f46034107820e04fc05741df83be26ac336862a8fd71fac51f41118bea19bc0888d8a8ff70cf416c47e58d4612142458d69001d1f6643a8ce68f5f12443ae47a58c7a17f431484670d391e86041807f0b011cce58187328c8b2e74679834f1baa11c423a86448393110c3d081c88f2f0f0c01f478b8412081c39c477d92e2152c4b94743837a1d0a3bdc08100fe0f8c00c81de86cb01643f4401386ca004a3bcc0cb12191dbe59188331a2a003a3b4ca5b135a0b544e34765818e147a3b0c3550e111d7e10a8e3b0ed91d7631c8637071d15365248a2f0a9a152c06e8a3c8eb323844cc8de913951d165aa84ca8cab1ad44348a8905be00e432a825508850abe4348b1b10de2a8c15784be8e871294221474189da1e2a39fc491071d004600888948e7b00444294031806200446c244e380620044271473b806200445264739802200c45f9473780620044615473580620044618472b802200c4411400d802200c400643c1806200441e040b58062004405a40398062004401c45d7802200c42eb4249802200c4124440180620044200471b802200c44db46df80221c6a36dc031002229622afc0310022157a2bdc0110af51b3e0088d828d8300443bd46bf806223f214bc031052d14fe008853e8d5f0044018876e811f0044018808e8d1b00440188d868d1700c400886be887f00c4008843e81a700c400880d289ab004401884d48cab00c44654651806200445b1464980222d7a2bec031182114f60088c3a8a6700440188c228a6300c400889288a13004401889048a0f00c43a040078062001a276c0310e7d13060188734896b00440188918894f00c4008891c894b00c439e449180621cda237c03100222a02221c03100221da221dc01100621d9221bc03100221d1221ac03100221d7a038c031002201c2211c0110e850fe6008876080b3004402c43d580221d721e5c0110e750e3e008875886bb004459442d18062004458c42b98786135c42042718bce2c5a11bc4fb1c2908a61638c9d0585086e3348c470aba330a10ace0313c507fe3008404810b063427c80851a1107860c080e9021100d65fb8034835b312c51641ab9462109c510411b8032350a064c56b0b3502162468d2f0796014e2b4856d001d00de0c68cd6806b1c2c00740338bee075467683b70d9e20ca018c03103fe246a018c8e30062237c01a88fb1226002401b890705d600cc32886ae806700c446f891305d600d447d88f7006e241c3e68873198223cc01989030ad62a1a019c03111be244c17588f70f9a21cc66088f30f8a201401a88fb01ba23fc01b8907180a) (ReplayFast.packedGroup 6 0x98c71141db83220d7c0bf82cb192a09840ed800f0d0202ba0edc35f02fe0b2c0c88bdf04f906461af817f059606440d28261061e1d5a0c8c17f03b606441af82cb0b962e3a0c8c17f04320d7c0ed81f306320b2c06e8701032206dc0418d4e83b708640bf81db04c72a646ed41db84320d7c18c817f0596098c0ed87011a9d076e1af817f0596098c5dc81db001e09f6276857884c70d7c06e8081010606440db86811a42335210cc17f04322004049835f0596098c10d82690f423352131c35f063203740c8816f0af1086e0db866f16e617bc66a84750c4a174a10cc093034f2a64396417f86be03740d3817f0621069e0d3835f01ba08641328b8e84331d5c11180611945069e1af80dd043608640d3421b9b1e06420d3c1a7165a15e20d3c57902e615fc1428b8e83230c442ae831882070a342d040718fb216da020c041114e03746d0404180e201e436e81030082351c33f8a670cd230540c88d550e521d9a0c8c0711a8e01043348dda812b2c4436b406d8c5601b4314404180e2351c38180711a8e040c020862b043a2cb43968071020602546a3404180e2351c03c86dd0082064431e86451b31064631e8dda815f330c6cc407181ba14d4038812d015e031c10f81910c62112c0cd8623085618fc1ad836a832301c406e8535015e031c096812704c630cc3e08cdf00ce003c0c881a6815f037429a83b300e301c410d86d9085a09f428f407181ba14d42d7862706260c5c5588217154e02bc35d8070815f05d40b885210f1a02ba35dc0dd0a6a189c35d8aa68c4f037429a85af1a8203746b0842517762ae42a087648b5f037429a85af0856189c18c863f1a811aee36c827c8b5f148406e85350b5e21dc3b28d6d177516be10b8317048218ba131c0dd0a6a098c1d980c684c7145c06e8535043e30cc317407181ba374406e853504c620ec0388caf001d098e29a8151028a098c038800e8437086c06e8535076704b4093842d18662db46ff80670766003a10dc21b01ba14d46a08bbb1ba235b4038863f192d086e06e85350a3e10945538d611a8101c66a38a6b0b5e36a2013c72d01ba01e437a8a6705521a244be89fb05e2161c04981030de2086c52a8a5d00e2123435d873318b619d401346bb86ce2e22107c6bb041e1dce33b800e8e7f012430080dd091a13ec596859f0b2e10340a584530a891cce54f89cc80e328c424d84e50b46002450783d90bc61b5c437886915462c6c24885c101aa01c2378c66f19d90b0e3f887070de20b0c134857e8e63015c40846f18e06329c2bf46eb8786126c5d146cd81ba01e234ac6190f16185a118c6cb1555068e0d182308ccb03142ce46498f0e0e3a2dfc80f00cd0a9e0108023054d168620b84130e7d16262df84be88330a342524079947e01e44274035806a10642bf4035996a00d22aec143002913b60b78d9a82cb19bc699416182c205944a444038aba1c1a0c7c48d09ea063a1d0c4f310890446246811082ff1b3418c40798fd605fc03c8a3a868f0bdc397417f947e19941a38695147a1c3c52086770cea2cb4007817f008a2f121a3c665147a13b45018d29131e28fc32483a10a4613b45018d29134e100c43588050b1228fc51e84ed1406123427d8bbf068d162650a8a3d091a25c40258d2b0e9213bc2588589074e13d42fd840c880728fc51e89a709da280c694898f05d6123438786d71482134c5df8a1509de25c21d0ca3d134e13b45018d29131e0bac24685a112e21bac1d086d709de28521d0c6f1146e1bac2768a03091a168451f8d29131e269c435805713b2100c4b889a71a560e82201ca3f080628f21d0ca3d142a13bc4388af510d22c6c4378aa310d62bf44d382eb0cca193400488b5144a16240f28427169614e429d80d1001a0e82378ca3f147a1bc433246eb89da280c51f8d29131e199451e86498bca1cc2276c665147a13b42f18a370cde1922276c4ed147d0156140805489db1bac51c8665147a13b4398ca370de319bc1a344ed89da199451e86f10dae1c3c2708a41144a15ac33a83ff0e0d1bc6332864d147a269c435886f00ae2a8c4ec8ab3144a100e38784028dd7199451e86690c91108624685fb0d390d1e3878a4080f30d1c51f406d843a085c036800f084230a403c4665947a18b4324ca410e1e28fa31fc34b0c7d0abe15786d68c8b37746aa862d0d02003a2e6c52308ad13b627689a68b5b014c53844ed909e28f4176897105aa2704175898f05ce27bc0c68a3d0e1e34345998a40886b0a043e34403900229021ebc0d90c910d8e2768792868f1c7451e425194460d1c1b189f104a10d8e20185f116020f5c2ea826919f61344498851c84a314044bf89b5139e28cc535855104a210d43e24251939e25fc51980d714d225946eb89b511d209441b14551902210d64028afd16821bc41554363939e25fc53480d709de375c2d68cff02ca1c7c2af43478be2288c4da836314d225fc2778965139e0a1c05e8a410b9a29ac6e888610e42331c5a48c8d13fa200c40689e706362eec58d8785091a0d1c1eb8be51646306c2ea83b1069a2f7c656812e868f26d4511897f017a29a427789651bae273c51988e910c6035c67e855104a20d1c21a87da8b9b1f144028cc714d50dde0e781b308c60ddc0fc44bd86a20e22231c1b30be6347a0ccc6670d4101c60048b1b08c6)) (q (ReplayFast.packedGroup 6 0x287c4e58a691bae299c10c81c5042a18cc1ef8493145e150c031827d0a3a10b42a08067074609fc26884c902ce13dc2c880f31b9631ba031c493145e150c4e5843100c6062c2a0859b00f213dc1d18e008863278c19e843113610f7e50f89e3067a0f7a2f9c6551331175e169897a87bf124c517854314ce278c4d88d8d00ae1f141ef8151086209f41d1847d8992134427b80cb12f60b4c15a43a3874630e2218c9e3021e323c58984cb0fa613dc3dd8d5112f50f7e2a180790a3a050c6478afb09a20e8c04883df08610cd62d585ae85af125460087710b561834305868b0fa9044e3e9888b0225071610c899f1362278c4fc8a1f14b6299c6a081c50b6a38ea0e2c6cd092a015c3e28639063a272c19a88c918aa06e40b28a5305ae168c0e2896d04c61edc05f85d708f9044e1848307022a044c3048209071e1bfc2ab843a8baf06bc3cc857a8bab294c1e18a67161e20446af89b08a6f0ccc71a4515908217f414088cf009a33ac13481f886cb17bc28a413f827e0862147ca49143e149424a8a53119228bc2a68bfd1b3e29b42eb809f103e1db41478c7110060fa425583af02760d9226fca8513610a3e2a68a0d145e137c375425982260454147413f84b2369c53485d514b61cb43668a1f092a292453385270c6e26c452985a30dce232409f80350a9228bc6cf8a6d0bae2e8c04f876d0786200c1d785370fce15ea2ebcd9f14da2c7a2eacda714d2299c2da85c0889309f428e84490d05006600c85d716690ede542897a84331704533407b8502086403d40ed8be617541ee8ac5007603b402681b303f107562f98dbf1bae0edc0ea876f01e22ba234ac5fd19d61a7c1358be2886f10dc00887ff16a51a4602b89b08cff07046ef46738e4e2922334c28713c605fc4e546618d9a2eea12cc2590aea272a32ac5db0bde1952274c4e9143d09664d8828913c605fc5dd422f86920c446ad8259070a2f7c1174655928a294a313c12d0625175e2b386731a29159e2b38425001d1716174897a859f26c416782e30da2266214ac6e70fc20a5420b850e852b1f843f18c71052a1a2a2e0ca5b0c6a29822dac66f0bde3572211c4230e0d0a4e2d186591599028e3f086e70e4a084c14985a10145100e2018c47165916662d585a9100a1f845b48b6b074231c404e80248b0b21a42d28b1b157a175a206c48109f634ba170c0db05c10f3633a876085fb0bec1c6814d0211098e1448bd0839307645cc400393461cb44cf82ef05da25a42c2872d133e0bbc17e89f313460bb44b48ddb0c4e002416684b3000627a43008049005e13ec246840d07ce11dc1e688a9047e0e9c13189fd0b320724259815d13d627846b341c989f601240e4840c8b3325a424684fb00921804206855303932d740c485410b31000e396899f05de0bf44f989a305da25a46ed862705c629bc00485e309c207246a086cd0262024c4fa804113f627442d1828900ae16d45778ba3106e19640b180028393124c4f540038b8a17040e480030d81189e1dc8a7b005e2c844f6458581d627b22bbc4930e690e46373839089c71b2427140a38d6e028a1f2c3c307c915ce33587a480db066c03643a18dce0e822a2c06116d9140628085848a3314042a240158a020052099c501026510be280842e8867140421940798a3201e228ec51d00f104ae0958078818f031c03c45178a2e01e2090c12100f1049e0938078825b04b403c45678aee01e22b1c56700f115862b180788a87158403c45418a8601e2216c54100f110ae2158078884b15cc03c441f883e01e20eec42d00f100c62128078803300641ee81dc80430084018439180420e42312c2890e35138e2f384e28a671ba439d42a7854e14ca311c6e70d2918763658ade85c31aa432a40a38d62028a16fc2df05c117e64fb8a2687cb138439b43e187c20f922f8c0830d210f5e06d83d68ba7126c3cb42b98d920ae20d5c1ab14cd173e0a88bc28b971b94395403f893600fa2dec71714cd0e8624a885085e70bcc1d045af804216f211bc23708091576361866080471b2c386400d804600320e9c5f903a5009601286be8a9f0d4459c4347999e0d1a25bc6c7096d14d62798d4c8477011411d45218ce21f7228fc6e70a9d146e2ff8b508a2717c430e43b78be60eda139c06504e5140e2818dda89db24445304469826221f2226c44d1361112e5028a4882bb05744fc44099162294a1fec82714a50fee5888a6685070a0c4e543b3980e294a1cfce0713c50dd66d18a5286d737d452d40b38166287a1afc39f07f50d6e0b48374862f26044cc430f8762102217ec2ef133e0bf41428d4885fb0b344cf82ef13460bb44b480e716490b1e098817e855f146c03c428590661b4213ec52100f103ae538805303a203aa131c6011bfa1cfa130c9b314ce0b9c4fd421b89a211a41fe83e281d703ac17c82c6843307e417d804c8147143c289815f01450286472849b0142307c3ca87b50a2107ce41185ce83b7180417e41a78c02012427d83e6832b13841e182ae826306543348aa1026234020cac6690e060654334863d0c5211c42c081750e09037606e8079145e126c2a6804114ce236428741958cd218f40ca41a38bca1d220c8c487080d05fe0c88c9506be05fc165826117be068c04981a70435068e0c88c9506be05fc1658bdf04c2088c0d18bd303b6) (ReplayFast.packedGroup 6 0x3cc4988ad310d908362fe85f2832f04b42b1851c83271b3453486e1031a06440c9800f0ac6189c2ce848b1ac1064e01b8a0d031a09e441c848b18ee2c2c6fb82c109ee176c529894f145d064624285610b39057e05186cd14d2272c06f834506860ccc4d880bb027e018c53385c114b62324319831b06561d7421d845902be063457b8627001d057e0af800f038a061417f838682bf1b3413c838505fe255434a40df8c6604fc03180bb0146299c2e08113139626c43668a69042a296c6eb8a1f0dde037a089c9b113961d6416985fd050225ec53a863f1941037e1438a670c6e18e43668a690dc22324319811305560a844bd80bf031a00dc3ae8a0d0eee04ec06f8493058228bc2a1859a81bf0a1c15082ab0eda1ae468388030f9a152415982b50b36064c0b186ed09a616bc06f83a916d504ee2d483348227299c3668a690dc20c0c46487bd0f6e212c4428a890dfe0acc15a8549019603cc3b685a314a617bc672812d030a0d340bb40f38d66126424b8079081e188410681970ef902ee05186cd155d028e0518a66816b2bdc00740a3943e12540318303139604fc52d88c90c66170431c852d01e629a46eb81131332057c05d875d0f0e096405a818b030a339452981c1014620dc451886d0bce0ee4506848d0d4e08dc13f8b5c816b296c4e580630606287c24a85c10c7214b40798a691bae044c4cc80bb11921d743c3825902be0854373813f0c6606446728153027620143f08725016a25ec1488a2f0aa6144428781190c163332148cce519ea0a9205aca1f11920a4405a8a0c827704fc2c380bb02be0dbc52d8637119218e41e5878f0b82272c0318303143e125429680f314d2375c08989990eba1e1c12c8633042a0644672815302fa1b9c3bf87a71022222409d8a0d053228bc67a82a512f602344d842d7825205da152c34d1a7a13dc245859b0b9e146214cc4950aa6135c37f800b068610ea09dc15f027e170452d89cb00c60c0c50f84950c7214b40798a691bae044c4cc80bb11921d743c382590c6608540c88ce502a616e42bd88170eaa18d437383e9091a1d642f686a704de0a444bd801f097607bc4d88549037a0a1c39c813b0a1d0a4650f852d139626c454e8751145d064652d89cb060612542968a691bae266412c88c914a606440e080a31ac220dc57b88a310da179c506875908421a1c23c83f70976134c27a897b145e154c14c4259919217bc32a8a53014620da05dc0f314d2057c10a85c1027e044c4cc8a1f0a5a296c31c84950dce018c4e58633026e096452985a3054a019c05d81910bb615d430e41918916296c52985a3133229a424a86e711921a9c34e82791792003c23c847701ca08dc50685e709e218744a28a2f052220dc69e8805016a25ea05dc48b1332287c0bc8185031a25ec02582dd01760b5c2fd83b508421a9c0c8827908ee003a152c137143e1254032827f0a320a940bc818d12f60b7405d82d7066f12345c942d792f6287c506830115250a9641c886719d61f94007869708d6167212cc1370b8204fc0af80630c6617bc672818504b2214c033425982be04fc2e085ef0c6633940c2811301e6375c50f852d14b6125437389cb091626c43ac8287065602fc64682a109a61edc2cf87df0eda152437e42158b8204fc52d88c90c66193461285ef19ca1a7c34e815304fe122c21f8067026e1d720afc0f31779044e0898a2f0b8217f40798063027e057c4aa8b23001e35040e2c5fd05020614585886682bf17042fe80f300c604fc3198d41050234a45858ceb1ac22bdc28a818b1979044e2e080f31bae29a450f8a5b0dce272c09f85530226057c52985a31362154c2968495050e1c543a88d0713f225ec0b3c3331941057e53485531bae287c29684950dce272c4d882870ea225ec09d850f0c16341c1998ca1066d04ee50f852d0c6e18e424a86e70c66207c40387bb18021dc42d585af0dde04ea089c0f31bae287c296849514b61b9c4e586050c0e143c4d8879b103d03ce2e08063012604fa04ecb411361018e50f89cb027e296c46486331b76278c10a81c50432299c03186cd06ca14b424a8a531c76168c40c876d0f2a20dc3db87b5013a03cc1408aed136237546a88ca112f503ce50f86cd092a26640e0861d0b92176c2f383b9141a123421082371c3619d41d38b2d001e2c7c25d81851582093a04ec6590cb6181c12c8d6480c7296c53386370c7208544f18dbb143e272c4648a691bae0cf4031852d05ae1bbc08940639bae29a45338219038a08544f18dbb139604fc52d863300c6057c2f78ce5013a16a42d5860d0c6618dc31c8a1f01e61f4c37786ed100e1eec09d85af136104ee2f78a1f095e0e9c2db89b103520a9204ec33d0d721f5c0798609013a341a079c33d0dde0c1a04ec77111161ae43eb876d1006158c31b8639143e2324304820b04121bbc376894101e62a1c5068167163e12ac1d4813b013a1eba0b3c4d3189a0c020afc06313c6272c534833d1bae296c53386370c7208640e282151b76287c09f85870c66294c61285a31996341c3b6876b0d721bbc37688371112200c3eb8941060e057c307820b041203cc25986af08c217244ae81c1133234a450689b102ce0ea41f885af0955059e257839d0b5d03ce2a48a1f119228bc2ac85cb079604ec25584d7049e12ec5064063827e))) (q (q (ReplayFast.packedGroup 6 0x2e40318633099a02ec667803d0bde2cd401685b70ede08f464880aa81bf018c01480b9027e18cc0b580df099a1dbc1a9818501e200f42ce8bb9166a122c0158c7e81bf05ac01480b9027e018c3198b9b01e6037c53882f5050205ee694804d04ee33aa079c35106e633aa06fc16b00c600a409f863301be1a7434f848504f20dec67b800e81bf18cc09f8063005226c44cc8b9b14d2309452d86e11b82294c0b5831b179203cc13c826918f61a9c06f897b091a278c05e82e9141a299c14482a10bce015c3db80f511121f3c56e89a481e700a405c8063027e18cc0078b15002a03ca0b5c029063602e409f80630bb617bc2fe85fb1332013c5068b7d12f6005418080431b76278c4d88289017a0ba462087bf15ea023407e817902ae167407a86970ec2370207ac999051231043de884b1546296c52985a3141a02b424a8499092e00d41498d7514d2309421b40f393c625ec52d8a530b46266418d83cd090a370461a859d06b60df41bf82c50d46323c23982af092a26c4056c0bd05d2098a014c0b9027e18cc014848501e618cc09f80b9005202040568063079a36fc5348a2f02a202ec5298c2501ea04d62428a750d3a0a0413f84771332019c21684530aa608dc50685e71b8503d624985db0bfa17ec4cc8a0d04e213c441b842d1ac2278c47a89b0817704fc24286330ce217bc34e40ad94b6168c52985ef19ca299a014c31b0172018c09f8a5b0c6600a435a85a30b5216ac52980bb0a4626c453385ef1686266451786330c7218dc67280ad157616bc4bd82e9181102ee2f78a6719ca06145d44029945e287c2498063199e02e401485791b12278c4d88d9f017500a601489b081e716745ea837f172500a66df8a69145e0c6c05c8063027e296c31980bb13c635845338055042a2664079897b049e005405e82e90a4610b42298b410aa62034014874f112216da079c48b068e06344808a530b3a28342f384f1085902ee517831b00c6333c05c813f14b618cc181828912da200c3db80bb12f6063417b8c7b16f209fc007833101ce2f340bb40bb911a31042d840b9827e1a24031858714b6299c05c85db0bde17f42fd8a531332283405d807f06a209e463d897b01e61b34163820f13c626c4517805709c503ce09f806314ce02e42ed85fb0bde294c05d835104f231ec180813f14ce02e42ed85fb0bde294c2fe8999017603cc2a1806306a209e463d897b0c6604d407a858d13620ba40b5413580c6299c05c85db0bf617bc52985fd133202ec079813f0a8628341a8827918f625ec02189b105d205ac2918a1f017a12542558135101905ae4d8897b002a278c07fca85143d03ce5348215141a296c2d1854901e628ba05dca5b0b4628342a4813f165a014c5348a2f042a03ca05cca67027e018c52d86330176294c0af8ccf0172193432b869f14d209e466140b980c618cc09f815f199e296c53380bb14a6168c31b86390082152446480ff001e09e463d86a70d3e25ec246858d0b1e19dc50689b1002a34345bc838914d237044f18999059a0c6c02b85e7106e22246d7827112ba0a4c37f8a2f077a0d04284854306ba02e4251826282bf121423c869c81ff296c52985a30a9215c42b68bc9145e233c2108999141a179c079cdc3143d02ee672875b19ea01fc2b1816f02e62ee44d88d23015a1d5c55d8a1f059a0edc4f140ad9576093a014c5db0bde17ec52989151419005609f80630c660d2400a80290c4e20b41888127015a019c13f82110fca003c23c847300f102b61a480290622189c24580f3001e158420f8078805305fc1a48d61091602b418c812d005223c42a180df00f203d420f800e8053122c16282cb06f60df407a80ff0b3900563198a6700c605fc5348215027e00540bf80bb005217f4140854f19d502ee6b0848b1362299c4bd899905d202ec06f80f500a616742cb817909a613d45068a1f008602f424a852d106903d613c82690d45037e6b0848b0692356c165837d18ee13142ce40bb9ac2122c0bf8a6912f6296c517849b0aa602ec13c8df71616294c2ed85fb0b46037a05dc9b112f626641748d61091605fc533815f0b3a05e40c2837d06fe02ec07a8b0882bf35841a480ff06f62c2444d8173026717bc67240ff89162c2c351846b0bde1a1a056cd6109160cb41a480f3044602b40d2822905960df407a81730b3903ce13c82650d4502b6196822300a606942ce837d1ab5005609f80630c660d244bd8a5b105a0c4400a827f04f2088c5ef822f05960e040b588f1001e014c564401593620d241c4818b030a005405640df9a362832056c349070a0bd44cc82cd071206140c58179017602b4351848b00ce084418a826d026606e415f858f0d3e11ec2f785fb14a628342d1817b043628ba056c08316f609941658315026602b205dc99914ce0d243f2800f0ce211b423c8a75036e165c2fd82cb09a62834065804301fe1dfc50f880519b5028e2168541199203ca031c0bb027e018c0518a670b821b3453482151396296c31989b1050e044c06f842d0a823584033827f01e6176c2f785fd14a626640e08537046103ce53a86a70c7e38e206fc9cb13620a1c05186cd14d202ec09f806314ce085452d86390b821b841818a1f119218cc06f833302be064c4bd82ab0f7a2a8c4258197041a339452985a315d6124c51785430a3a) (ReplayFast.packedGroup 6 0x78c37f80230c9a309432e865f033a02cc0d08cd30fa61dc460085ab0ba2198c0dc82670576054c0b8817500220efc06c8a2e8343197c103820b0c262d6c2968539071e1e1c3cf882503960aea0cec0c50c8205ac4cf8759018226c407982d3161a0a044bd81871b4e210402285fd0582166c17e80b3098e389a0c9c16b14ce26c4060899f0eb203cc169897b161a061c1668287018a19046eb86470c7a010414080f50ed2198c31f89e300ae22246d38841008a0c6c09b88c910fe21e440387cf1b9e334c103820b0412064c37f865d0c261dc425382c10b3602cc2a18e26832726c402b88891022267c07982d312f61d644208045006e283446485490dee166c05984d309ee0b0402e8a2f00160f2c2e5416b818a3742099c0e9022f13e45f440c5933e03046ea8759059a031414086471c4903164cf80c11baa03cc4d882d312f61d6416680c51b31045602485ff060903160c6838b047609d40078b2d1b7a167422880c4818318cc0798759133e116406081330d9a32dc16a828705a625ec0208a671b3215bc0c6840d141a05ac05984950a5a064c3848333069e278c19286f310fe21e440387cf06120c1c08b8115040206846978d3d09a628bc6cb8b69095201743b883a9033a16bc1018010834311fc23386310c95064e2b7867d08da2c742ce416b84f609043e4413f809217fc24084fb17ba231c3c141339ba203060798759133e0b3414085fd0c8e0304099813f136229241698bd912f504fe3ac899f050203cc166896505aa2f644d441338c82161c6d340f586660cf41c18d6113c503061668cb70cea0b5471286a5090a0302079c99f0eb20b344e5896501e6272414085fd01ea273c409810b0c8e38941ab800f02662f644e141338b0e0a0a085c2811a3a29d43b940f593961c3c4e640f390b2272a06fc13501ab10ac2b08078817713dc53f40b98216221c2cd40ad812e2072044c0890c020a0413485830ce2074a050c6010502020c2418ce10b0501962f085dd1331018e175831680a327340bf89e4807b18fc18940138432018c09f8015007a004c2b58d40807b287c00a8d4100ca01446cf8a2f14ce294c366852d0079027600084ae80cb04fc0318013802a299c1588a690e0e2a7c33a801280a300542f780511a8101862a98d56807b296c2d18a1f09261524031813f119218cc0bf8b2d14ce278c33b86390c6e108414a8a0d1022135c43d402d80ca018428c40298bde1dba00aca1f017204fc0318029005a299c01e859d0b36122c24284d31362333c1c4838704fe09e416682f700ce003c4bd80151056278c0788a85024205da01ec0290c6604fc0168a670172018c0c2818d12f600544f18133007a0d541a88ccf06f2370467584850bb617f42fd8597060213f406a89b0807b26c452d8a530b4606344bd818b02f2299c02b83250efe02742cb84d301422664174808d150a2834366803d1b8228bc24980ac814302ac42d409d831a25ec0c58179091a122c5068067011a09fc5f08998805b148c01480b9027e018c319804114ce027405d85ef06ca33946678a69030a38ac1c4838704fe0b3417b813512f626c40168a2f049e154c5a08a851006278c3ef88d318e100b60c285ef099a03c459a8bb9005a00ac2db409d94ce00a405c813f00c618cc0508a0d013a2e6c06f80f30d4e33ac2ca84bc81e737045348a0d14a6148c137828104fe266402781350bce2df44bd830101e5037e6e08a690a46176c2fe804f16fa25ec18080df04de09fc09a80f3936212544cc8a0d0086296c52985a314ce010405e82e901aa278c1a48cc7106a200c40481790eda1d2c1c381f1053603ca06fc5fd133228340278b7d12f6010c18085db14a6296c4d880bd05d203544f18349071205e42c9810110ba1e0206ac99905d202f4506804314ce010402b83250efe2cc42fa80f4813b296c52985a30a4628bc26b80df01aa176c2fe899902d6193434c8271106e201404e83490d22278a04ecc7b013a25ea0b5c76118de29a42e98135885a150403340df891612142ca8ccf1c560e244cc827f0d36179c03387610a82174c53440d594a628bc1e184d70926367c52d85a30a461a9c34e828104f219344cc85e704e220dc41e88050f622dac25f83a7019616dc0d080d5079a29a409a85d30a81035666782ca8143294c5338029017204fc0318a5b0c6612342fd8d29084212ec353897b009609e401e8a2f1b3e093c06f85930142333c34383870d9a15e416684df13c5028625d897b0c9a18cc694848d0b46299c31b86390082148c4648459079a11dc5348237026a0e9c09b854116d61d741e5855310061e1c4428b1b0fbe1bfc06a80a118e214c408c40df881611dc1f3403d8bf6123435382791a5212ec0258421173613d457c4029817204fc03186330052037c01e816b091a17ec27a86a706fe167a0b5c151015626645cd8a69184a3704529804114ce0c6c506804f0bce2df44bd8301008605ac19689e31362015c07a82e90efe22241a0843d0dfd05ae0a880ab009e2df4180897b14a6266450685e7173629a46128dc114ce148c18d8a5b00ce10b407989b1066202f46ad8cc70372200c55e8dae81e7125402185e711920b344d880bd198e323441a8803101a0a341458abd0f0a35d44ae80fd02ae0f02055ca7105ea17f46948055009a2f3c033403d827e)) (q (ReplayFast.packedGroup 6 0xbd413780a103a22dec0298bb2857f0a2433442bb80822262152c32b0a7602fc6464023824e20ec01142a3863603320d0c52303410a6e02084931ae224b458f42998a86132a14ac543150d09b6197826c850b0a0417a826f050904b60968197192e04d2148c2810bee2cea000c5eb000109d656b8b82819b18fc0078185070d029e17b808480030a2405e84ef092a1d2436b852f0a5621ac438880515fa258457a84ad17de0a8c29e800d0f1e029c00080cd02fa0232060ca5b14a630942d180c084df06141a9838a84cf17dc35c8ab50e9e099a136c63f071109ae2fb8803101a2a243a784b704cf2a2c0dc826684d3125436b874910d614bc2958afd15160aac115887284cf06a403d423195e61af4199864d046109962d5862484b30bb46344203840610ac2a242418a46147211eca1d09d6282a119c1570a7a315a054c2fb015108be14485530012201457e87d10fc223d424e81e117de0e842d5865107961a2c20a86150a620c32114c6110c261944190830684470b542a9833d050e00244358869100a1f443f08725093a22145448b1b03c20e8437f8c6704361b6c32e83210a65088660e82ed12fe063468685ac843f12545c2421b81b2253210cc04305e603f40be80d106c5085e223842e842b371430c4021892a201425584a918321f8437382150756008210ac6e7092a20143f08c19095612942d08789197d07d640281f518321d0202dc05b14a107d624a880503e907de0dc8d3283eb1f8425587ad18e1052614985a3092a0f0c0a48d571c6215541ae41e1892a14bc6ca4003859a000c1778b2501ce0a12075c9f905ca0b8c4bd80eb1331067600180eb05dd0666371855708ba143a0c0c54915a905462d7853f181105261d4841707761d8a099c4dd13b9044e14584188047008c0968ad88007000c1788a8e821b0b9c00140f78996322c26440f38e1e1b5c4d982ed12f90046464844300220d743f681bb0b92179c1e440c1943e12543738603002623243b587711a0e212c40f83410c32188c29782d0816712144618ab9043e0524197847119321672050c1f503ee18040264023824e03d446180c6802f005c0118660802f008c00b810d145e03dc060819d0eb2267c1668d29086a283418d804114ce02842918135047a08cc05984d701e62dac403887f0de6004c317831f196503ce1d38cb28143267c07b87590182233c086899f01ee0b343ac819d086a063401186cd1942299c4d880a11ac2278c02b888906da01041998641002e365c326826b0dfe003c2a4816d0a3902862168d8d032218fa011c10d14ce043405089e3133e1d640ce80c101ee008c0898bba8143043400b8a2f133e1d640ce80c101e626c407b8d970dba008c320855300ae222419e86ff0c9a233a011c281102617f40854017933e03dc01a80a10eb2267c07b80c1033a0b3401180171775032627b8ca1086a0a0456c866b1a6e15b41a681e1099e34f46c68d810ef61a5c0fb401789ee32840c680c9050217f4467848f17b22b6469b805303c2133c17e801707c503d60ee862881930a042fb80c917e2111448481988047190407b810d018206743ac899f059a008c6d280c98bee0a046508d1d17b220cc69b856d077d008e32087690dc2043407b899f002a375c25980f313620a1c0ce8a53184a168c06489e301ea015c1928da70e2622240c684f7004615242cd85230de6142c440887910961f3c30b861915ba045e22f82090d5d03d60868a66819319043ac899f01ee0a04060819d1b4e063465084f70c7e0d2c1fb87e481431d644cf80f7050203040ce82cd0c02022406486a101421224300851b00ce061c07a40f7821a06743ac899f059a054410a8a6901723662064c181026502e63668049031a13ec5ee80c9017203dc0a785190ae2121c69740c989f606345ee80c9029e045a10ac10d0e22299a08bc4f9009231b408b4203842e37c431f85171c5d05460868a0d14c203cc4d88287133e299c6e886cd1a9608543b48151069e083c3228af3106e38ec5298a2f0936084a0a8c2150ed206744cf810d14ce352c0c68dd1141a29844d88759059a278c02b883704320e1c1c58d8d04f609d403380af165a054410186648433043453389b100ae20dc10a8769033a267c6a58dd1141a29846ea862d040715bc340846d14a634f41014215933e04345338d4b00363742108c3870716363413d827500ce02bc59681510cfa1992107c34f0c8a2bcc529820392b228ba0d2c4f7034907c60d981cf03ed02ee2a48553145e13dc05d874481bf10ac2a280de833719ec0cd862908560774018863f001e074e6b0870a8153063427d80a8839718a4632803100cd0696029822080d7022403540ad89f62f7443280ad027e03d20d0c52d0321067607989650bae26c20c9c0db01b200420b8c7ed0736130a054c04917ba2fa423180a907a20c3a0b5cb0d030e0cbc1c3410d821a03ca060c0f30182043616a8cb681eb13e402481170266043400780ad029a1592062cd271369030631980f30eb2267c4d882d312f60314320816b161a01045338da710820c6c022814303261bcc0608549016614b428e40c18c6605ac53380c50c820b344cf8759018226c4079828705a6375c58686470c7a0104140897b030e03d43b48da710820c6c0c986f30cc618fc4f1805711121f1409b85fd1192) (ReplayFast.packedGroup 6 0x110401240df8976063401b85610ac604d4139800e81ab18f406f863f01ea2b640cb842d040604d2011c0111776150c0ee8bc1004600c418080a30e1e29744be899b141e35ac02185e510de21c45518af512ba2dc412c40a380aa17f40e58d610a822c3405140318a86063469e84f70b36122c24281351ac218fc63940238a8618f40118031117e10b428e40119776004452b89b513ce2eac6a08a2314d229ac02b886b019228442fd832503ba056c51989f114be13642d186d7066a098c2f287b7017a267455f897f050206a45c640c98bc613ac36b4011977603bc53388c91362294c50f89e30512015c4088837111235040a88a0d002228bc24984d70786002c15280c914b6005461285a310da085419a824d040e200c2e5805d0795032650f8a2f0926299c4d880571022054450684d714a60f0c25f80cb1aae152400588370f8a1dfc19282890df61bdc064897b09fa202c291859b02f2061404685b10335032650f8a0d09ae124c46480c913960b6436789990b4a0ea42fe8ca10706066c0b68240819306341e184d714ce0bdc05589991806179c05885c7181206e40d08ccf059102ae2fe828104de066a008ca671362278c02b8889106e1f141928289143e294c2c384b30022296c00a8c250b4602ac18480c912f602f415087bd0f6e212c3e782ef05d60edc08b40c98a86063427b8bb50b36272c09a82d9096e083413f899903720bec6ac40ab8a86299c192828911920cfc19e8341139629c44bd80bd0542098c3de87b70f76125c24c884b0f9e21fc1ef82ef05d60b9c208820b0a761892008ca1f0a8612cc4d889e302a228345338057106e1f143bf83250512294c46486890c0618f41638011015625ec05e82a10f6e1efc3dd87cf0e9a21fc1be8cd3021e080428e862b0a4604d43268c8d09620b9c11286b3092e0eb439e863b0272213408080fb0eee0a5c1f98b2701c102ae31e8a5309ee2ed406489ca802318f42a184b3141a299c02b8837064a0a24529833f0df20cf41a089cb14e203544bd85230a8202f40558c8d13321acc24b84990bce157400842c78c7a299c4d880570f8a0a2452984d306022ed44e5833d01930b644cc85fd1a3a0bec064415194ce0c941448a5303ba056c5178a5b002a124c2d1837f04c621fc05e82e705aa25ea077cbbb01de0b1c03785870e1e23344d98a551442283c5188de313ca0f642f186d710d621bc434880515fa1f4447a87f716360fd45fd85a50b4e355c37d8151064214fc2d781aa82a32fec14488cd1742054411382f0858f03bc5dd8d410b0e1c3c46689b314aa28846f189e507f60a240ad8a4714ba168c4b6835710061edc434884b17f61b5c2f2899b1a5218cc58682ef05d615041038037152a10e429f415b8bf6123431e819b066e06142b1827f026a1672077cd411a4e2eec0ee80ef0e1e233452a8a21141e27945238a5d0b46178c27582890dae21ac437886910e22bf447a8aa3110a2bd424b84990b8615740dc827d009e266c6ec835d16fa0d044be830902b6023213ec1dd0a8617f414081f9031a13dc17d859b1ab204d20fcc04d12fa07e4136c1a9170507762a1849f04da150458640ef84fa349a06ac54301aa01e404881dd09a203c43fa80ee84fb2eec31e826d06de150c2c3870f119a29545108a0f13ca178c27586d710d621bc434887115fa1fdc5448af517f609f4027899b17de0d844e68b7d12fa023402182590196055c268817d07721e3c61b83ad079509f64f28289144218f42fe82810ae6123c0cd86a7030a06944be80bd17060a840d4831b0b6e0e241af807c84db150c24f833704fe04d210eca55141e28c4523849114b9085e2f285e31311077e5088a3313ce178c270812580ae04920e5c28100aa358434a8b0d03160644136419b8c7a0b1a01ec5ef0cce303431e819b0c5221d460985b714fa085a018c023007a0cbc6b081cb006219b4171403d83be00f413c856683bf008c01e8ab1084a159c0ef863f0cda227207ac0231c2e18ac31481cb01ea0874215832f05a100f6011827d085600f21f8c87905cd0c4663285be84cf0d2418840418082099a1f3c04115fd08be020822e8453010411442238082088a10ac041042907d602081f4851f010414743df808210da1e8c0410b3106560208194845b010411643cd808221221e4c0410e490f0602084b8877f01043af439580820e521cbc041072d0eee0208d04876f010456e43ab8082341a1d1c041166d0e76020849c8717010436f409f8082027a1c2c04117290e0e0208b1e87030104554429780820a5a1bfc04117f90df60208dce86f301046b840d38082034a1b9c04109a90db60208d1686cb01043274363808231c21adc04118010d5e020876a86a301043ca434b80821dc219ac0410ed90c6602087e2862701045d1430f80821442186c0410c3d0c2e020850e8613010437f430780820c32182c04106150bc6020830685df010430c42eb8082185a173c0410de50b8e2b3827c85bb0a2414389e5139a100c0bf42d58a4600da169c6a30fca122c10e8d6106210b1e56c869d0d3e121416340518082297443588690fc625b4143805082cf27342de816705650b46385800e8597062c13642c784f2003a162c12b02ed0a464d7868480670a44019804c858306345bc85ac83a30a2414389e319b2272a050c281160e)))) (q (q (q (ReplayFast.packedGroup 6 0x29a44d88a67002217bc5dd89e305120c94076815300fa283401285230a82287c5868079145e135c6048493016e02fc6a08a6713c60c9414488c90046005452d82e710fe21e4403835b06961f3c02e826480f304d453380570f8a01e42c887150d4e09fc4fc4025977603b42b1803114d2299c008802512f604142b18a671362278c02b87c5064a0a242f78a1f017a1c5415089f90f6e008c00c81850f9e16744e5894109160cf4087847d0e460aba03ccb7505321de44e5402580622eec00889b101da01f45348d410bde00940c1856314ce26c44f180570f8a03545ea89cb091612dc0dc8d330d26147403c812102da0c7c2a3806680fb299c4f1832505120a545178a1f00fa148c40580fa80fb0a542b18a6914ce01f4082c71513f2061441540ed8062299c4d889e3002217bc5dd810501da15045868ce51a8103b600888330062299c4d880570f8a29a42f78bbb022e272c68a800f0bde2c8c076411783ee12da082c83314ce278c02b87c514d217bc5808a2f1afa272c32180fb92f601f603e8d40806300445dd8031016a3502076c56103e601e205ac0b5069a04b205ac5ef106602d40c580ec816b17bc41980b501db2c3434e869f0916332205ac541065e064405a40a380aa358442040319a8200c40518a3314d626d44f3805710d60c945d580111776008c52f80ed12fe139407d8a110a6a267401989cf01ae0fb451140fb946629ac02b88110efe0c94468848d144627c405e8c9b10160a941508cfd04c6110429187b70b5216ac5a587cf01a21892076c031177600440118a5f014628cc53589b513ce015c43587c5064a2eac46885ef0b7201f451189f1142233044ce80331942273c19988dd0cf206e403d81a9157e1edc3e7896d05e216a42d5820904b9028e0188a6b136a279c02b886b0f8a0c945d588d1002217bc2dc8bbb052a150c5918025142201344bf84f30a6a26746a08055050200cc2348955139e297c0078a23030a02f415587b70f9e028c26883dd0e4603b4199837702da0bc446e8099055e0824105825d0a46125c64640ed871205dc0a1812b0662073c0d840a38bde2c8c4aa800f019603b40dc87468063349c0088bbb00623502012c4f7004900c62c3836f004600c438788cd1462279452e8a211bc60fec0518a0f01f625f4080899b00662734617826b11762a543d4832306420eb429f4101817a0a2429a85eb10d621a4438874915fa0e7458d8af5027a30b4232821881f71c3c0188a310046279451080a3141e0fec6f1828914ba23342c380c7133633044358869100a2bf41ce88f515122c6c5fd8bef0b56002c07a85230a7e0eb406a84ad139a02dc48684b70982036c0de846e81eb25445b583ad0275035617b818d0322333c39740c7941e2794144802314ba28c446685ef03c600cc42089cd185e0c6c33c80c70f8a20440b3890d001606e406d807b03522e843db87cf12da16a42d58532818f0a2457e87d1073a0f245d082f10a0e089c6c940a38bde12342908985001e06142b1859d0a8204d45868c2680fb123425d80370ac6150409a8833038500c601185ef052a150c3878a2113ca283c00c89cd185e00c43db8afd151221ac48684b71982032c0dc899b09a234cc02a807b07ba1c8c41981b5036604ac09a82ae806300644e68295141e17bc51080311646150c0518cc113360a044aa800f034a06144be82ab06360e2403e816d07ba1122051c289052a283c2a185870d1221bc43487f7110a2a2448684b7019606e414c84d11a6609f427b83b90c9a20cc4cd897d0612054c2f58043037a116c04740198bde2c8c2a182850052333c00c818501e22ee41624031852a134c180802594f200ec14c40238bde13fc60640119a82008c50f8a5314d226c40088bbb01aa296c00a8c250146168c4cc8031145e124c0128a0d009e0f0c26b82710bce2e5c41b883d0702152442387b1050e0e1425f89cb0402032c1338097065a358427e81350916165a012ca1f133200c4517849301aa296c2d1801514ce0fa424685fb01be25ec02580250f8a204441b80ef1396031c20383b901e9031e1da83b11ac222fc13381271c32031a07ac34901be093c25f8ce90b9103be143867e804b124c2d18805108e332c6248b4105d60a2c146844107260092018c0d5002a296c50f854303ba00c4506830112f6179c05e804301de1dfc41b80fd128a228c06589cb0372091a077c0bd0b46201457e8847070a0bac100840f00f2148c2a0813509562c3412186b704d9008e0088bbb004626d46a08a6b1446295c2c380d514be028c2d1899d0bca03bc51989f109b21b5c435886f10d221c44028ccb15462c6c57a828b051a35d456380f51422355c2af816300bd03d64f88a3314d6288c2c383e901be25fc2ef80bd189214e467e80250abe30fa077c5e501aa297c4688a6b1446161c34481dd00622844180897f019202f4021886b10de21c457e87f715462bd46168d750526023407e8157011e11bc22183bd0afa044c66540239a4e008c6a040e1891a069a011c0230e1e2952011cbbb002203540118bc101c21c3c507821d15a2032204bc349031a0bdc5728b79020a0e1c0db814d012d03860088bbb01aa028c5e0802307d2037c127870f12fa28c46f1899b148e297405e85e50b4606ac36b886b10de201457e831915461ea4616828d03ca) (ReplayFast.packedGroup 6 0xf944e740858802010c0df824b0b8d01f6519849b14d617ec0cd8a2314be14b42d1807d12fe177c3a488030bca0cd44ce828700aa0a044e78d6106922f8203eca6b144614b42fd848d146612ec051850108ea267411b85e5074e2c12006c03f136a29ac52b802500222eec0188a110bc600341a68083144625fc2968d10801b00fc52b8bbb002200940188a110bc626d45358a230a5a125406484eb0e9221ac4bf880515fa33640c680a30ad2078402e8c190952273c4ce8af707520a1c18d800d053d00fe6938011007e045c01f836f004a00445dd858700fa054c0e2834d01061c3c4be88cd14aa283c4cd8a211ad602f42f1849510d621c43a481fb15fa2bd429783a9185a02140464091869a06142458cf91ac201b41c388bf05fd020e2b6818509ee03a469e859b02ee122c0a2851880fb00fc1b7802500222eec2c3870f119a295450785e31442125406484eb10d621bc438880515fa2a8c57a81e100fa01344be80bd03f60ea4041899b011a010c616825902ae02160be80b502261e42041c5fd0502066c52e821311460a1c0dc89cd05ea07f203eccd9014615a46ec808300c32b64007863f04f20b2c58682d2807f2eec0128303002212342fd870f119a2954510803114620fec2a9803f0c7a066c694842102a6266c32685e50dae21ac4378869100a2a8c20e81bb03ca0ee40fa82370a460e9c01b87a8807f00c4518855307f6288424a8a55119a291c52e8061133617945bb86d7007e21bc43483c7078a2a8c4428b1b04920584184406180aa34a405182811ac22c340c5838d07120bd41998b7e8063021c2fd803100c20244025808500fa35841bd844e812300c427a85fb091a102c6bb83d30a32003c13c82ca80fb12ec0c68af700a5018601884f500aa0a04583851903160fdc16540259a8201f44f18a671362015c4088a5314d200940088bbb0122283404f8a2f00c2287a04fc18514ce015c3e2828914a629a42b680ed09ee34f407481050b36122c14082fd0a3102460c289e314ce26c402b87c5064a0a245298081010e287c517852d101625ec01b84bb01c200b40b9817513321fec4e582f718060e1c0a7833080fb35040128011177601f452b8a6b136a279c5d58057064a21ac04880fb142102465358a57010212340438a23146614b426c880b0dae25fc2f284fb03b6267203ec07d1a4d021e0c2848d00f101f60128bbb030a0dbc0a980810022161c03e82890e1e233452a8a21092a027c50785e3010e0324275836d146221ac2d385a30ada201452e81e10c7a02d44be84f701d2166c267802d0122046c1f140b5819221c457a886b15fa02f40fd8b8305420eb411583cb07f21e3c3ce817d011a06ba04fc70f1442125452a88cd030a12342fd807914620fec2a9809f0a46045431e8d290842266c32685e505be109c3a489cd016225f407382f71805027e14480c106420c8c0c2848d00f228c452a83fb013e288446680371a12167405a897d02ea180c31e80bd10b6266c2f284270dae14ac4358869071e2bf43f08b1b0ff230b43288ac3083503060c2848d00f20fec51885fb1442295446680c10a460454604880b0c7a02c44be8d29084213ec25d899b0c9a05cc16f810905ee2732060c185091a01e451885fb144200dc684859d016a25f40ba863d1936216c1d3804b080e16dc70e893480f315b427a859e804b00944f18d41177600444d880c1141a299c02b88110f8a0c941448a5314d2287c2968061145e03b408285fd00f104164cc804f0ff6314a076ca1f14ce25ec1808a848183299c192828914a629a42fd8a1f0a5a350403cc19b14b6004c61280c10b46142a012c01100f2148c01280ed136629544f28a0f0512178c6a08a21092a0324275836d10d616942d385a3100a2bf452e84a9095618f456c83ad119e16bc5f7899a81db03b4012870f020a295a053c9dd0bc6274a012c0790a4600445dd848d0bf6009405389b3022a066c6a0411593ca0a245358a310aa60fec5108a55016a297427d85a30535029e05380ed8e1e26d2053c025177617ec03c852300221c3c52b89e7175628cc5118057064a202c26c8d4110d625fc36b84bb0bca1404698899c804b2eec03c85230022029c52b89b513ce288c24a8d4114d60c9451185fb0336297c2d1826312da02f443c897f05ce12ec319802500a5029e5dd80790a46004438789b313ca35045108495051229542fd848d033629742d1821312da20dc40180a70da617941c184ab13360e9c05e811512f9029e52e8a550e9225744be83b9014e00bc6ec4079802201e407680c5022e295c0ef8a6a822f1c3c52a8a31141e021e2f184e108aa021a076cd41018a01e40768a5714d604164f38a1100ae21ac07dc0c9144503b61b7807900222eec2c3870f119a29544f28a0f0512178c5108495019213ac1b6886b10d221c42d1880515fa2a2457a8a5d03c2066c2fe804f13360d844e68b7d12fa02f40fd804305e60eb4119825880f3350403c8bbb0bf600440cd8037018a02d612780b514d603564f380bf92fe2a1451140b5849e087c03e82890e1e233452a8a3112fa28845238a5d0aa602f42d1837904c60d2c1d583c706460c8440f83a10a1101f638789e480f32eec6a0803189ea123468485970316014c586802584f20cda008cbbb002200c45338a69004a02d415840258062)) (q (ReplayFast.packedGroup 6 0x1524291805f14ce23244d889e3143e272c00a8a5b064a015c19e82e7096a22240e3887906b60c242d587cf0fbe08a202fc9a1043e1c3c46689b313ca28c41fd8a21133630bc4e68a5d045e01a414d87c5102222242d485ab096e319c1f3874280972eec0068023008626840088001043e17bc054884119420c6c199804b14d629a44da8a33144637344e789e714be284429680570f8a23740dc807b03520a7c3db87bf0f9e25b43a68cd3040e03d2025c2810bde0bec0f88ca10666210418d80a903c6008c4d0821f0b72012c53388c9136228344f18a1f145e272c05d8a5b00ae14b426b86790f8a204444481c7096e310c18485ab04a60972025c0a900de1c3c51080c71365010e6a08001001a17bc0088bbb050a0104021818506a6012c27e805f00da173c28c82350916114c2cf807102e62ee2036c18518ee20ac0b788be80bf012c0008bbb001a0104127828506de00442c380231036017c53580bf1369017e012824f043e1c3c46689b3141e28c45108a5d133604044be404b97760034000804100860d4c142804b0bde1234289805f007a04bc5dc81c911e220b463c88be80bf2eec00682850082000412780110046017c09b806d00eb29ac06a89b480db093c40d807500da299a03ac04b049e087c38788cd136628c45108a5d133625f42a9822f10222ffc36280d1077201d403e407f80da278a03ec24f043e23344d989e51462288452e899b12fa1ea414489ff10060cd419087df0b5216ac2d0865080bf00445dd800d000201040218081091a0a140258513004610cc12785ef161a0cdc13f8067076a115c2db881b0a4606a402f806d0e1e26d45198a2312fe2eac13a406d936203fc4bd405f936628c4510897d051209d2021c5ef106635f468a8b7309fa003c1ed84751af6165c2cf869d02962c32020c285031a0bdc5bc804101020d1a020c5ef1066003c2e88b73090a07641ed869d01c62c340618c02806300c438789b3050e273201fca6b185e00c63878a3112fa1c644e6400180023502012c9b101da278a000c00d0bde2c8c0088bbb004a01fc0c280870ada00c40008a1f12f60c0453389b10a5a2a1405e89e3198e18fc0e28807166a00f443f803300260bfc15182e680032eec008800d004a00c4043800114d626d45118a110a5a1254275897f150a1d244f385eb038a2672000cd27004a15b4043818500fe17bc59180010c7e07140418b35007a10cc01982ff019a0cbc6b0848b01ca00fc58685cc807f1c3c5078a21133625f424a85eb0e9100ce0788bb905ad0006012856d010e06140a9836f0bde161c011870f119a27945078a2114ba00cc5868137006225f401f8c2f139a0104000899a808302f4275849505120dbc2c381e3008209ac2d485ab095612b4134852307e633bc3d185d1019e06e425284b70f221f2c0be81cc807f15b40c2828506a603c459a8bb9023a05da019c025010e17bc3878a0f144213ac24a89e50512008c52e88cd0b7200c44be80bd007e1f1443588891982266c01985d9050230bc4e6864d15c20acc020826b0612033c0dc85a90b5612ac28281f904ba1edc10487cf060d00fe05e880515fa12b43fe8b82806301fc2f78b23034900962f78b231066003c0148c1b18ba075c5808bf50ba2261413c895504b6122c0278b0d1c4a340c17f84f70076041a006cd41001a294c53489b11192299c012830300222eec0188a2f0aa6126c50f852d005628341e184d71aae0ae46b38811102a02f41d487e1154625ec18580a3081e26642f385d30746296c0fa863d02a62b64314402b94ce287c2968a69145e154c4d885fb007e25ec12780bd16820184401863d03361f7c694818506c6043c015403f8bf61234517849b14a629a44d8803709760634051803f069a05bc0158a5b002630945e485a30d3a0114021402b869a17ec31e8e17005616dc1da83b103a500fe25d803709f617ec2468a2f093629a42a98a530336140452d8013184a057c23a85a3161a01142028145074e00fc44483090666010e11d831505ee08044e58287042900fe5338a1f0a5a20145718819095e0a741734031977600345298a691362299c01280110b0e1a240188a0d143e14b401f897b060202f466388031012203455e87df0e961fdc3c280610c7a2cf402f805302a606140e2834d012216744cc802d0bce010c07e80cb02ee043c08f83631aca019c2ab840f01ca021455283b9074a04a2030ca67198e200c55b849514a6232452d8013184a168c15d833505d60ca4195828b0205017e3ef84951192299c31e819b00c22b642fe8459062202cc036862913320cbc416840f085202344e58d650132055414380d2807f074401f881914b618f459e8569069a020a01fc8370f8a00c450681d119b2028c4e5899905b2179c4a2833314b6020c31e8b3d0ad100360068d40805f17ec24684fb01c200bc02482f908ee35dc11f8067031204fa006c02500222eec2c38689007e295c46889b5001a28cc24d807d02a607144ce85e5013e284402783c309c21b5c437886907ca1d2c3fb8aa31636273c561805f0196021404b897e813f126c535848d0bf6288c29684d9160a1d2436b83a712fe21a411b84bb1636060203eca33093623445358a5700fa28442f184e10dae21ac43488051636017c0658a230a5a109c2ef80b1031a028c601899d05ee) (ReplayFast.packedGroup 6 0x178c1dd40078022000400380198cde18b2003c011002a00340008cb702621b3410f80070052093c00c8a29143227144ba89930a5a0a1c05e80d70e9209d40f381eb19890066127821f0066168c01e8019050e2ddc0108351131602f43a6852d12a100664de89670032260a01ec9bf007a2632019ca1b12ee00644ca40298d9a087c0988029117a0d645278a29143227144c984d90a5a0a1c1528033140e33042f5886b06da015c1e6863900b900ce0c6848d09f600dc5df804510be0e22014c6cd043e00a4018806f042e1b5c435886f10d221c41098aa316360a3414388a5137e26f44dd8149130500c60c6848d09f600dc25d8bbf008a15bc59683ff1c5900a60988a1b11820b6c51589c7132a00cc14385e509761b5c2a48b2d048a0e2a003c011002a00340008cb702621b34052809300de268401f8029000e34d4018403f86b23282019ca4f118228ac4e38a091062265427083e50dad001e4d08033093628044eb800712dd00ce49e82130f8a204443586d70bc628044dd86d512d5004600a800d000232dc09886cd14da087c0088a311442273452e8a4b050e14942a58ca512fa00cc2da8a54806728c42a589cd119a168c5bb831306e6266c1ec83330bfa0a0417d806b011205647124011802a29b40008cb70d9a00443378cbb16e60ee41568123193e1cc43e1401180021b340988cb7002a00cc00680110766087c536871f1386264401ec28716ed004600086cd026232dc0198011007a0504296871f0506048c2fc401180220d3c2fe828105f6204c0b5810a807b29b438f83b3055a327c141812312e6168c24d8b5680671c7c522403193ba168c0184029943625dc27780288063274c4ea80a706d900a64ef8a1b10522d22008c5fd05020bec409810b161a061c5c8858309ce0042011c5f11baa15fc6c4401d94ce0b9c43c87cf1102212c4f189cb1192294c2d1851f077e067c25184a10d1a130410583050a1a0c32008c71f193e112c092400d86de000465b81310d9a0aa40bf8015043e00345338a2f057e296c00989e3143e015c192852d102220bc40582e712f621fc43c80730022201c1a587df0a9229b45248b6b0b460c3c47287c3072e0fac476858a801b000465580010d9a005410f813102fe32dc0068a5513ca0fec52e828916ee00744cd400d97360032010c97512c62ddc4bb40198a5a068a008c07305ee06345c88b2c801b0d54098817f0d9a29b400680110bf61b5c38f83b3193e179450b8991150a0a044b98cd1165e16040394015806a0002008c86b00ae3832006ca6d001a1b5c38f844a801b21ac4348057163604cc4ed400780ae21ac6b540019a822eec0008dbf1b82375c014856d0bde133400481d5003201040c28353166a00cc01240019a82010c0088001043e00340038a6b14d226d45198a23139e1364296801504a225fc2ef8a1101ae15443a4880d097e1e141f78258802b001c53589b50022000410f8043139e0a1c5118a6914661364152852d11a2008c181800d0bde16e45dd80a3007a267452f80150a9212ec50885eb19820db443585ab00ba18e40104015933a29ac1438a6909b20a9429688d1002a204443588e50f86330406c83b91422123411b83a716d60e0c40185ab0fbe0e6418540158a5a0a1c3f08319007e0172003c04300020044003801514ce26c44bd8a1f145e31844e54015849e00c438786fb136628c4510897d139a0a1c06b80bd0ea22e2c26d852b10221ec44028afd10e21ea454b80f3072a07ac1f98046800f008c18180430022000410f800d0b722eec051803d000e299c46489b1143e28bc4e580151332296c143852d0aa6016426b82a500d201743e28811111225340058c4301b6017c2d5819304aa0d0c184405f8a5a0d2c1c1881f10fe0eb418782e702320ca4324405d8a5a2b8c1e4802106520b9a02cca67050e28bc2a9852d119203e41b78689141a12ec02e87a70f8a204444480590b5216ac02f8309056a0f9c32f819280bf16ac2d48a2f0aa6299c19986f9068a0d0c02f8459082a1404185816f10421ed442588830c360b9c1008c0a80bf064c0b8844280b3299c29688c906960d4440f887f0e9a0e8418582e7082e0cac19483f900b20f543d988430fd21d542f683af003e12bc1c881ec80bb14b4143880515c61f841e4831905ce0e84185832b065204ec04e85a0800f087c2f785b90e1e23344d98a3107f628844e6899b14ba0a1c2a98007141e17ac660836d10d621bc43485a90b56201457e87e115122c6c0f083a118ce086c0058577027613042378255037a0d0c3dc820504ad001e2a9828707d2123427d80370a460a6c03485a90b560f4400388110fde1b141cd83b9033208dc40f83a71a4900fe305830a8047010c0008011007e008c6a0403f849e012c01f8074809701fc533403f849e2684387803e80472eec0068023008626840088001043e17bc025805d14d629a44da8a33144626744f38a5f064a1364296805718120a94408886b016e3304508848d097615243e183b9046e0e9c5b58383100620342d487df0e9e0e84153405d9342087c02f806d14ce23244d88a0d1332278c50f8a2f1396296c192833d0a5a135c2a984b50cf20a9440387bb06b60174153406d843e01bc38788cd136627945078a311442266c4e68a5d0446330202fc9a1043e123425d84fb006e))) (q (q (ReplayFast.packedGroup 6 0x26ca002c001031a13dc0028bda803b00040018cdd1ba1001e001800106ea001c000844d0e3a25e46e886cd001213b400e839f001600444e48a2d050e035c24d8a1d0a5a15445a08749097e200c2dd8334803b0bb45428a1c800f000438e8dd10d9a0dd422680030012001c516849b003a018c4cb823913920a1c011801b00b5008e00085e50e3a21ac0d686d6803b00046e886cd0e3a001c516849b000606344628375089a002417d8019002e272414381ad002617a450586d710d621bc434805715462c6c1cf8ac310f60d3c1e0854916c201da00cc0011ba2140c1aa800b124a34341c3827b015e2cb400c400780020dd438e8dd1000632045568011002e27244d0836b000e265c2f281c10461001e000844d00063744008839f00ae21ac64080170e3a0bec00380b90bd21b5a00cc2910661004e17d80b880230d3c579400b990e05fa002c2fb031a0012003c00109da0bec0c6823d000b17fc05640039b3200060008005000e098400189f9059e19bc59540038002001c00b80030009001e00380050002005c14283170016003e65c85c51361002e0008017000a0104003c72d0002005c0028cab177500160008017000a1b340988cb702fe001c0058261021a0ff44fc832714b6004c4f182e50b4625ec6408d9f145e126c4b6801c8017001c00280011736005a003c72d000a000400b82cd06aa0b0a002c001002e0b345dd8011136200144bd82e905ca26644fc8281015601542fe817b161a38940c58ccf15060e32002cd41000a00445178a5314d226c45338bbb0b0e37040008017059a1a24003818d062e2de400c8a0d009e287c0058ae300ae278c1a4809702d60e1c07380230636003c00981a105cd002e24984d70bce0f0c3f98811106e30f4005855b0dee171c0df81e9011d008e00082cd002e06345bc80070692025c1c380e7065e003c56c83108033000400b82cd177600140088a2f14a626c45338dc1006e287c29184930032278c192802314b6004c2d1802592da0fc2011c5fb0976348c0cd4019977600440028dc10056037a008c0c5177600041768063021a001c4bf800105da018c0868011000f0a040008017194221040c68b4c800b370400080171776001c4d88a6901d626c40008017059a0b044bd82e913320a0413785fd01560154002804d0602287c13b8bcf017a014c007806700c2121409a8c34800f031400082cd1776001c00b82c105da0884008c70f12f9001624684f51a52001405085b303fd001e0ce8016800b0f3c1e98ccf0135000600086cd026232dc00386ab0d5a002452d8013002216e433785ef02ca2dcc00c8d9702fe1b4446b89e3004634b41aa8367057a044400283e08047299c1928a490a9a149c173887f10f21eec3ef829f054214a41c840198022000400380090d9a1eac01180250031008e00880010cde2dcc2f7803b115600660088007000217bc004872d16461eac0114011800e002400081310d9a367c71d817f002200642b58035004d00660038009000232dc008897b14ce04c471d817f13c60c9400986ab0d9a292429382e710fe201c27440119c76367c6408e3b1b3e051c39640078002001c00889f9003217bc0148672804b024c01240198022299c0038327000204c40098a5b196e0afc3668a530b460064517849b066a007643c822c80330004098801114b6299c0038327002632dc15f86cd0e5a024c00e80010d9a001c00880190e5a024c2b580278062012a00cc0010022299c00383270262004c52d8cb7057e1b3400c809319020076631801c8023006400880010cde17bc01340298cde009e6788422802300440008019000e32dc09886cd005227ec5188a5d05ba295424d85a30426008419a87c5141e1edc24683fb14422ddc4cd8c5b165a00b44be8027167e0dc46f7402d8bf6123427d80491202165c6bb81890a3100a60088007000232dc09886cd043e00a4458824f006605fc390825f13c227ac4f689b912d2168c5a082870e9a0d42014c0010d9a004410f8007026200a401687210812097c4f689b913d2168c2f18194805b000400c8093003213ec2468029002200040038cb702621b3401681db0ade0da2014c0110032001c0008cb702621b340bf802d005e00a2016c21f0e42102412f815d13a2261c1448b7680531c84204825f13da27444f485a305120082008c001003215ac56d8001196e001c01489fb003220044f2831d05ba04c452e856b0d9a29542d18a21092a01444b6826301921edc05e8a0f053e25f42fd849f120206a40168189002100a60008019100215ac0038cb70d9a00a40198301091a063c03c816915e500ce39089eb13a22a144b4403189a60c045ba818e8053000400c856b09ee03da00cc0070e5900563668a3114ba295424d85a300a100465868bd700cd003602884951441001e0008cb7001a00540038a2f1396004432286cd093604c452d82bf14a6084c3e2801912f617540778a0d014a266200cca530262296c3668031141a022c01f8998802328bc53386cd0a9a00443378cbb16e6278c1dc8057102229b43e140118d9a299c5248527145e126c098801314b60afc52985a30696207c43f80dd05ce104c194828e800f00540068001196e00440038a31139a00a400c8a5480531b3424d82dd026229742d182130f8a008450780a50062266c077897c8043) (ReplayFast.packedGroup 4 0x1c5298003001a28bc366800114c2232464389cb143e14b44058011133201940e082d90e8e0ccc19c833b00121934329868f0e1210ec0f785490ea6355c00f4009964e0022008c00513c6001c64389b10512299c192800d145e1b34296880b12f606344e5805710221f1424d88c90002004c17d8a0d0422135c1998ac30d9e16941d48382801b1b3400080051362299c0088aad13c6170452d83250b46287c24a852d004900261eb85c6800b001c00186450009001e0008dd0800b00040018007119a26cc52a8a630bba374416e86cd000a28c424d800d00c6266c00a89cd012a0704004886b10d200e418c8a890ca60b8415b4015800e00344cd89b300c600046e886cd000a28c424d800305ba2954281823906d625f42728b76801b00046e886cd000e0014518849b000626cc16e8a6314aa1774466800903c6003400b89cd002a283c009897d07f6288436b826910d6169c18c40158bba138401085850dad00360038005146200046e88a6314aa17744d980030012140c17a8015003206344be82ed1a7d001600180011ba2001c4d98a6314aa1774004856b155a0dac2d1801d002e273400686d709a600144cd8a77038220fa002c001000e298c52a85dd003a005c00480031ba22ab41b585a3001a1b5c002897d09de2882006c6cd001a)) (q (ReplayFast.packedGroup 3 0xc0058007168a266411c800e8017000c0048017000200144d88a6714a6001c3668c870016170452d89e30b460c940068d9f145e126c008400d8012007400b4009800e002432280028013001c0048d9f1c7633740014009800a294c00386cd000229844d88a6700060034517849b0012002c4e582870032296c6658365106e26641078a0d0026318c00a4019800a000c003801b14cd005650f8287145e25ec1278b4101ae200c5448b1b0b120cd2004c0070d9a00145298003001a28bc24d80011362299c4f183250012170452d85a3002325b443c8c6305cd00260028a671362278c02b883710221f143d383250512) (ReplayFast.packedGroup 0 0x11bb600040028009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307655 : (runProg 6 (evenMask 217) (s2307655,get4 s2307655 0) p2307655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h64 h114 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307655 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,Z4103,Z1004,Z1004⟩,Z1838,Z2692⟩,⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,Z2042,Z2849⟩,⟨⟨Z553,Z3962,Z553,Z553⟩,(R (R Z1427 u90 90) u124 124),Z2276,Z3257⟩,⟨⟨Z771,(R Z4032 u90 90),Z771,Z771⟩,Z1630,Z2430,Z3436⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3738,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1051 u69 69),(R (R Z4121 u106 106) u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1881,Z2726⟩,⟨⟨(R u1 Z382 1),Z3906,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1292 u58 58),(R u57 Z2081 57),Z2908⟩,⟨⟨Z610,Z3980,Z610,Z610⟩,Z1486,(R (R Z2328 u105 105) u125 125),(R u64 Z3277 64)⟩,⟨⟨(R u65 Z821 65),(R Z4049 u90 90),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1673 65),(R Z2487 u128 128),Z3501⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨(R u70 Z1103 70),Z4139,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1923 6),Z2783⟩,⟨⟨Z442,Z3929,Z442,Z442⟩,Z1365,Z2195,(R u57 Z3003 57)⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1550,Z2357,Z3325⟩,⟨⟨Z907,Z4068,Z907,Z907⟩,Z1752,Z2615,Z3570⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3839,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),(R Z4162 u124 124),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1976 7),Z2823⟩,⟨⟨Z500,Z3946,Z500,Z500⟩,Z1385,Z2231,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z703 7),Z4014,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1575,Z2409,Z3378⟩,⟨⟨Z950,Z4086,Z950,Z950⟩,Z1794,Z2654,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z4108,Z1019,Z1019⟩,Z1849,Z2704⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3882,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1223 57),Z2049,Z2859⟩,⟨⟨Z576,Z3968,Z576,Z576⟩,Z1451,Z2285,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z778,Z4036,Z778,Z778⟩,(R Z1637 u128 128),(R u64 Z2438 64),Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3754,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1067 6),Z4126,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1890,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3912,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1322,(R Z2138 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z618,(R Z3984 u90 90),Z618,Z618⟩,Z1499,Z2333,(R u64 Z3281 64)⟩,⟨⟨Z845,(R Z4055 u90 90),Z845,Z845⟩,Z1695,(R u57 Z2505 57),Z3512⟩⟩,⟨⟨⟨Z187,Z3805,Z187,Z187⟩,⟨(R u7 Z1118 7),(R Z4144 u124 124),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1940 70),(R u114 Z2792 114)⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R Z3933 u124 124),(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R Z1373 u123 123),(R (R Z2217 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1561,Z2382,Z3333⟩,⟨⟨Z919,Z4073,Z919,Z919⟩,Z1768,Z2620,Z3577⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3858,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1155 71),(R Z4166 u124 124),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1991 71),Z2834⟩,⟨⟨Z507,Z3950,Z507,Z507⟩,Z1389,Z2236,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z720 71),Z4019,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1581,Z2413,Z3385⟩,⟨⟨Z959,Z4090,Z959,Z959⟩,Z1799,Z2664,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1855,Z2712⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3896,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1231 57),Z2060,(R u64 Z2870 64)⟩,⟨⟨Z586,Z3972,Z586,Z586⟩,(R (R Z1476 u89 89) u125 125),Z2299,(R u64 Z3266 64)⟩,⟨⟨Z787,Z4040,Z787,Z787⟩,(R u1 Z1644 1),Z2472,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1089 70),(R Z4130 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1901 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z421,(R Z3918 u106 106),Z421,Z421⟩,Z1339,(R Z2143 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R Z627 u69 69),Z3988,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1532 u90 90) u126 126),Z2337,(R u64 Z3286 64)⟩,⟨⟨Z872,(R (R Z4060 u90 90) u124 124),Z872,Z872⟩,(R u114 Z1722 114),(R u122 (R u114 Z2585 114) 122),Z3540⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3816,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1127 7),Z4154,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1947 70),Z2811⟩,⟨⟨Z478,Z3937,Z478,Z478⟩,Z1377,(R (R Z2222 u105 105) u123 123),(R u64 Z3059 64)⟩,⟨⟨(R u70 Z679 70),Z4006,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1565,Z2393,Z3341⟩,⟨⟨Z929,Z4077,Z929,Z929⟩,Z1775,(R (R Z2642 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3863,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1187,(R u71 Z1999 71),Z2838⟩,⟨⟨Z519,Z3954,Z519,Z519⟩,Z1394,Z2240,(R u64 Z3174 64)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u64 Z1591 64),Z2418,Z3408⟩,⟨⟨Z977,Z4094,Z977,Z977⟩,Z1813,(R u114 Z2676 114),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3724,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,(R Z4117 u106 106),Z1041,Z1041⟩,(R Z1874 u5 5),Z2722⟩,⟨⟨Z368,Z3900,Z368,Z368⟩,Z1237,(R u57 Z2074 57),Z2892⟩,⟨⟨(R Z601 u5 5),(R Z3976 u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),(R u64 Z3270 64)⟩,⟨⟨(R u1 Z806 1),(R Z4045 u124 124),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1653 1),Z2483,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1914 6),Z2762⟩,⟨⟨Z433,Z3923,Z433,Z433⟩,Z1347,Z2188,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3992,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1545,Z2346,Z3319⟩,⟨⟨Z898,Z4064,Z898,Z898⟩,Z1746,Z2594,Z3564⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3830,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1139 71),Z4158,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1958,Z2818⟩,⟨⟨Z490,Z3941,Z490,Z490⟩,Z1381,Z2226,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z694 7),(R Z4010 u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1570,Z2399,Z3372⟩,⟨⟨Z939,Z4081,Z939,Z939⟩,Z1783,(R (R Z2646 u113 113) u123 123),Z3609⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1198,(R u71 Z2004 71),Z2843⟩,⟨⟨Z527,(R Z3958 u106 106),Z527,Z527⟩,Z1409,Z2258,(R u64 Z3220 64)⟩,⟨⟨Z739,Z4028,Z739,Z739⟩,Z1621,Z2422,Z3425⟩,⟨⟨Z1000,(R Z4099 u124 124),Z1000,Z1000⟩,Z1824,Z2683,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,Z4104,Z1006,Z1006⟩,Z1839,Z2700⟩,⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1210,Z2043,Z2850⟩,⟨⟨Z568,Z3963,Z568,Z568⟩,Z1428,Z2279,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z772,Z4033,Z772,Z772⟩,Z1634,Z2433,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3739,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1053 u69 69),(R Z4122 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1884,Z2729⟩,⟨⟨(R u1 Z385 1),(R Z3908 u90 90),(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1293 u58 58),(R u57 Z2083 57),(R Z2909 u128 128)⟩,⟨⟨Z612,Z3981,Z612,Z612⟩,Z1487,Z2329,(R u64 Z3278 64)⟩,⟨⟨(R u65 Z824 65),(R Z4050 u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),(R u57 Z2499 57),Z3505⟩⟩,⟨⟨⟨Z161,Z3799,Z161,Z161⟩,⟨Z1105,Z4141,Z1105,Z1105⟩,(R u6 Z1924 6),(R u114 Z2785 114)⟩,⟨⟨Z448,Z3930,Z448,Z448⟩,(R (R Z1370 u89 89) u123 123),Z2196,(R u57 Z3010 57)⟩,⟨⟨(R u70 Z667 70),Z3997,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1552,Z2359,Z3327⟩,⟨⟨Z909,Z4069,Z909,Z909⟩,Z1754,Z2616,Z3572⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3840,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),(R Z4163 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1977 7),Z2824⟩,⟨⟨Z503,(R Z3947 u90 90),Z503,Z503⟩,Z1386,Z2232,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z704 7),Z4015,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1576,Z2410,Z3380⟩,⟨⟨Z951,(R Z4087 u124 124),Z951,Z951⟩,Z1795,Z2655,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z4109,Z1022,Z1022⟩,Z1850,Z2706⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3883,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1225 57),Z2051,(R u64 Z2861 64)⟩,⟨⟨Z578,Z3969,Z578,Z578⟩,Z1453,Z2287,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z781,(R Z4037 u106 106),Z781,Z781⟩,(R Z1638 u128 128),Z2457,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3756,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1074 6),Z4127,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1892,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3914,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1325,(R Z2140 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,Z1500,Z2334,(R u64 Z3282 64)⟩,⟨⟨Z847,(R Z4057 u90 90),Z847,Z847⟩,Z1698,(R u57 Z2506 57),Z3519⟩⟩,⟨⟨⟨Z188,Z3806,Z188,Z188⟩,⟨(R u7 Z1120 7),(R Z4145 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1941 70),(R Z2803 u126 126)⟩,⟨⟨Z474,(R Z3934 u124 124),Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨⟨(R u70 Z674 70),Z4003,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1562,Z2383,Z3335⟩,⟨⟨Z921,(R Z4074 u124 124),Z921,Z921⟩,Z1769,Z2627,Z3578⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3859,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1156 71),(R Z4167 u126 126),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1993 71),Z2835⟩,⟨⟨Z510,Z3951,Z510,Z510⟩,Z1390,Z2237,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1585,Z2414,Z3386⟩,⟨⟨Z967,(R Z4091 u106 106),Z967,Z967⟩,Z1800,Z2667,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,(R Z4113 u106 106),Z1034,Z1034⟩,Z1860,Z2713⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3897,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1232 57),(R u57 Z2067 57),Z2888⟩,⟨⟨Z590,(R Z3973 u124 124),Z590,Z590⟩,(R (R Z1477 u89 89) u125 125),Z2301,(R u64 Z3267 64)⟩,⟨⟨(R u1 Z795 1),Z4042,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1647 1),Z2474,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1091 70),Z4131,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1904 u69 69),Z2753⟩,⟨⟨Z424,Z3920,Z424,Z424⟩,Z1344,Z2170,(R u57 Z2926 57)⟩,⟨⟨(R Z628 u69 69),Z3989,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1534,Z2339,(R u64 Z3289 64)⟩,⟨⟨(R u114 Z875 114),(R (R Z4061 u90 90) u126 126),(R u114 Z875 114),(R u114 Z875 114)⟩,(R u114 Z1725 114),(R u114 Z2586 114),Z3550⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3817,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1129 7),(R Z4155 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1949 70),Z2812⟩,⟨⟨Z480,Z3938,Z480,Z480⟩,Z1378,Z2223,(R u64 Z3069 64)⟩,⟨⟨Z686,Z4007,Z686,Z686⟩,Z1566,Z2394,Z3351⟩,⟨⟨Z931,Z4078,Z931,Z931⟩,Z1777,(R Z2643 u113 113),Z3593⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3864,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1191,(R u71 Z2000 71),Z2839⟩,⟨⟨Z521,Z3955,Z521,Z521⟩,Z1395,Z2243,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1615,Z2419,Z3412⟩,⟨⟨Z986,Z4096,Z986,Z986⟩,Z1815,(R u114 Z2677 114),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3733,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1043,(R Z4118 u106 106),Z1043,Z1043⟩,(R Z1875 u5 5),Z2723⟩,⟨⟨(R u1 Z370 1),Z3901,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1274,(R u57 Z2076 57),Z2895⟩,⟨⟨(R Z602 u5 5),Z3977,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,(R Z2324 u105 105),(R u64 Z3271 64)⟩,⟨⟨(R u1 Z809 1),(R Z4046 u126 126),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1656 1),(R Z2484 u128 128),Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1099 70),Z4136,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1915 6),(R Z2776 u50 50)⟩,⟨⟨Z434,Z3924,Z434,Z434⟩,Z1348,Z2191,(R u57 Z3000 57)⟩,⟨⟨(R u6 Z638 6),(R Z3993 u106 106),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1546,Z2348,Z3320⟩,⟨⟨Z902,Z4065,Z902,Z902⟩,Z1748,Z2597,Z3566⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3833,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1142 71),(R Z4159 u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1967 7),Z2819⟩,⟨⟨Z493,Z3943,Z493,Z493⟩,Z1382,Z2227,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z695 7),(R Z4011 u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1571,Z2401,Z3373⟩,⟨⟨Z942,Z4082,Z942,Z942⟩,Z1784,Z2647,Z3610⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1200,Z2011,Z2845⟩,⟨⟨Z550,Z3959,Z550,Z550⟩,Z1418,Z2267,(R u64 Z3221 64)⟩,⟨⟨Z760,(R Z4029 u124 124),Z760,Z760⟩,Z1624,Z2424,Z3427⟩,⟨⟨Z1001,(R Z4100 u126 126),Z1001,Z1001⟩,Z1826,(R u114 Z2685 114),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1008,Z4105,Z1008,Z1008⟩,Z1846,Z2701⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3880,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,Z2045,Z2855⟩,⟨⟨Z574,Z3964,Z574,Z574⟩,Z1433,Z2280,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z775,Z4034,Z775,Z775⟩,(R Z1635 u128 128),Z2434,Z3439⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3746,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,Z1886,Z2736⟩,⟨⟨(R u1 Z386 1),Z3909,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1294 u58 58),Z2124,(R Z2910 u128 128)⟩,⟨⟨Z613,Z3982,Z613,Z613⟩,Z1488,Z2330,(R u64 Z3279 64)⟩,⟨⟨(R u65 Z830 65),(R (R Z4052 u90 90) u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2502 57),Z3508⟩⟩,⟨⟨⟨Z163,Z3801,Z163,Z163⟩,⟨Z1110,Z4142,Z1110,Z1110⟩,(R u70 Z1935 70),(R u114 Z2786 114)⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3931,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,(R (R Z1371 u89 89) u123 123),Z2203,(R u57 Z3011 57)⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1553,(R (R Z2380 u106 106) u126 126),Z3328⟩,⟨⟨Z913,Z4071,Z913,Z913⟩,Z1760,Z2618,Z3574⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3841,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),Z4164,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1978 7),Z2831⟩,⟨⟨Z504,(R Z3948 u90 90),Z504,Z504⟩,Z1387,Z2233,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z706 7),(R Z4016 u90 90),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1578,Z2411,Z3382⟩,⟨⟨Z953,(R Z4088 u126 126),Z953,Z953⟩,Z1796,Z2656,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1025 u5 5),(R Z4110 u124 124),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1851,Z2707⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3888,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1226 57),Z2054,(R u64 Z2867 64)⟩,⟨⟨Z579,Z3970,Z579,Z579⟩,Z1454,Z2294,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z784,Z4038,Z784,Z784⟩,(R Z1639 u128 128),Z2463,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3757,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1076 6),Z4128,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1895,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3916,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1330,(R Z2141 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z622,Z3986,Z622,Z622⟩,Z1509,Z2335,(R u64 Z3283 64)⟩,⟨⟨Z856,(R Z4058 u90 90),Z856,Z856⟩,Z1704,(R u122 (R u114 Z2578 114) 122),Z3521⟩⟩,⟨⟨⟨Z189,Z3810,Z189,Z189⟩,⟨(R u7 Z1122 7),Z4146,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),Z2806⟩,⟨⟨Z475,(R Z3935 u126 126),Z475,Z475⟩,Z1375,(R (R Z2220 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨⟨(R u70 Z676 70),Z4004,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1563,Z2388,Z3337⟩,⟨⟨Z926,(R Z4075 u126 126),Z926,Z926⟩,Z1773,Z2639,Z3579⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3861,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,(R u71 Z1994 71),Z2836⟩,⟨⟨Z513,Z3952,Z513,Z513⟩,Z1391,Z2238,(R u64 Z3172 64)⟩,⟨⟨(R u71 Z726 71),(R Z4021 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1586,Z2415,Z3388⟩,⟨⟨Z975,Z4092,Z975,Z975⟩,Z1803,(R Z2668 u50 50),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,(R Z4114 u106 106),Z1035,Z1035⟩,Z1866,Z2719⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3898,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1234 57),(R u57 Z2070 57),Z2889⟩,⟨⟨Z596,(R Z3974 u124 124),Z596,Z596⟩,(R Z1478 u125 125),Z2302,(R u64 Z3268 64)⟩,⟨⟨(R u1 Z798 1),Z4043,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1649 1),Z2476,Z3486⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1093 70),Z4132,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1905,Z2755⟩,⟨⟨Z425,Z3921,Z425,Z425⟩,Z1345,Z2179,(R u57 Z2927 57)⟩,⟨⟨(R Z630 u69 69),Z3990,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1535,Z2341,Z3317⟩,⟨⟨(R u114 Z884 114),(R Z4062 u90 90),(R u114 Z884 114),(R u114 Z884 114)⟩,(R u114 Z1731 114),(R u122 (R u114 Z2587 114) 122),Z3560⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3823,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1130 7),(R Z4156 u126 126),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),Z2813⟩,⟨⟨Z481,Z3939,Z481,Z481⟩,Z1379,Z2224,(R u64 Z3070 64)⟩,⟨⟨(R u7 Z688 7),Z4008,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1567,Z2395,Z3353⟩,⟨⟨Z933,(R Z4079 u106 106),Z933,Z933⟩,Z1778,(R (R Z2644 u113 113) u123 123),Z3595⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1194,(R u71 Z2002 71),Z2840⟩,⟨⟨Z522,Z3956,Z522,Z522⟩,Z1406,Z2254,Z3211⟩,⟨⟨(R u71 Z732 71),Z4026,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1616,Z2420,Z3417⟩,⟨⟨Z998,Z4097,Z998,Z998⟩,Z1820,Z2679,Z3654⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z1045,(R Z4119 u106 106),Z1045,Z1045⟩,Z1879,Z2724⟩,⟨⟨(R u1 Z373 1),Z3902,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1275,(R u57 Z2078 57),(R Z2906 u128 128)⟩,⟨⟨Z607,Z3978,Z607,Z607⟩,Z1482,(R (R Z2325 u105 105) u125 125),(R u64 Z3275 64)⟩,⟨⟨(R u1 Z811 1),Z4047,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1661,(R Z2485 u128 128),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3791,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1100 70),(R Z4137 u124 124),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1918 6),(R u114 Z2780 114)⟩,⟨⟨Z437,Z3927,Z437,Z437⟩,Z1353,Z2193,(R u57 Z3001 57)⟩,⟨⟨(R u6 Z651 6),(R Z3994 u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1547,Z2351,Z3321⟩,⟨⟨Z903,(R Z4066 u106 106),Z903,Z903⟩,Z1749,Z2604,Z3568⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3835,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1144 71),(R Z4160 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1971 7),Z2820⟩,⟨⟨Z495,Z3944,Z495,Z495⟩,Z1383,Z2228,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z697 7),(R Z4012 u126 126),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1572,Z2404,Z3375⟩,⟨⟨Z945,Z4084,Z945,Z945⟩,Z1786,Z2652,Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1202,Z2035,Z2846⟩,⟨⟨Z551,Z3960,Z551,Z551⟩,(R (R Z1424 u90 90) u124 124),(R (R Z2273 u106 106) u124 124),Z3231⟩,⟨⟨Z763,(R Z4030 u126 126),Z763,Z763⟩,Z1625,Z2425,Z3432⟩,⟨⟨Z1002,Z4101,Z1002,Z1002⟩,Z1830,(R u114 Z2686 114),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,Z4107,Z1013,Z1013⟩,Z1848,Z2703⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,(R u57 Z1220 57),Z2048,Z2858⟩,⟨⟨Z575,Z3967,Z575,Z575⟩,Z1450,Z2283,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,(R Z1636 u128 128),Z2435,Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3749,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1063 6),Z4124,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1889,Z2742⟩,⟨⟨Z391,Z3910,Z391,Z391⟩,(R Z1295 u58 58),Z2130,(R Z2911 u128 128)⟩,⟨⟨Z616,(R Z3983 u90 90),Z616,Z616⟩,Z1494,Z2332,(R u64 Z3280 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4054 u90 90),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1693,(R u57 Z2503 57),Z3509⟩⟩,⟨⟨⟨Z164,Z3803,Z164,Z164⟩,⟨(R u7 Z1116 7),Z4143,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1938 70),(R u114 Z2791 114)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3932,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R (R Z1372 u89 89) u123 123),Z2214,(R u57 Z3012 57)⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1558,(R (R Z2381 u106 106) u126 126),Z3331⟩,⟨⟨Z916,Z4072,Z916,Z916⟩,Z1763,Z2619,Z3575⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1153 71),(R (R Z4165 u124 124) u126 126),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1988 71),Z2833⟩,⟨⟨Z506,Z3949,Z506,Z506⟩,Z1388,Z2235,(R u57 Z3122 57)⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1579,Z2412,Z3384⟩,⟨⟨Z955,Z4089,Z955,Z955⟩,Z1798,Z2657,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1027 u5 5),(R Z4111 u126 126),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1852,Z2710⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3890,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1229 57),Z2059,(R u64 Z2868 64)⟩,⟨⟨Z580,Z3971,Z580,Z580⟩,Z1462,Z2297,(R u64 Z3265 64)⟩,⟨⟨Z786,Z4039,Z786,Z786⟩,Z1640,Z2470,Z3470⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u70 Z1086 70),(R Z4129 u124 124),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1900 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3917 u106 106),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1336,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z625,Z3987,Z625,Z625⟩,Z1510,Z2336,(R u64 Z3284 64)⟩,⟨⟨(R Z868 u50 50),(R Z4059 u90 90),(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1716 u50 50),(R u122 (R u114 Z2582 114) 122),Z3524⟩⟩,⟨⟨⟨Z190,Z3813,Z190,Z190⟩,⟨(R u7 Z1124 7),Z4153,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1946 70),Z2807⟩,⟨⟨Z477,(R Z3936 u126 126),Z477,Z477⟩,Z1376,(R Z2221 u123 123),(R u64 Z3058 64)⟩,⟨⟨(R u70 Z677 70),Z4005,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1564,Z2389,Z3339⟩,⟨⟨Z928,Z4076,Z928,Z928⟩,Z1774,(R (R Z2641 u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3862,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1163,(R u71 Z1997 71),Z2837⟩,⟨⟨Z516,Z3953,Z516,Z516⟩,Z1393,Z2239,(R u64 Z3173 64)⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1587,Z2416,Z3390⟩,⟨⟨Z976,Z4093,Z976,Z976⟩,Z1809,(R u114 Z2674 114),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,(R Z4115 u106 106),Z1039,Z1039⟩,Z1869,Z2721⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3899,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z2891⟩,⟨⟨Z599,(R Z3975 u126 126),Z599,Z599⟩,(R (R Z1479 u89 89) u125 125),Z2311,(R u64 Z3269 64)⟩,⟨⟨(R u1 Z804 1),Z4044,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1650 1),(R Z2482 u128 128),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1095 70),Z4134,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1912 6),Z2761⟩,⟨⟨Z431,Z3922,Z431,Z431⟩,Z1346,Z2185,(R u57 Z2928 57)⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,Z1541,Z2342,Z3318⟩,⟨⟨(R Z892 u90 90),Z4063,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1741 u106 106),(R u114 (R Z2590 u113 113) 114),Z3563⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3824,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1132,Z4157,Z1132,Z1132⟩,Z1952,Z2817⟩,⟨⟨Z484,Z3940,Z484,Z484⟩,Z1380,Z2225,(R Z3076 u58 58)⟩,⟨⟨(R u7 Z691 7),(R Z4009 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1569,Z2396,Z3359⟩,⟨⟨Z937,Z4080,Z937,Z937⟩,Z1780,(R Z2645 u123 123),Z3596⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1196,(R u71 Z2003 71),Z2841⟩,⟨⟨Z526,(R Z3957 u106 106),Z526,Z526⟩,Z1407,Z2256,(R u64 Z3219 64)⟩,⟨⟨Z735,Z4027,Z735,Z735⟩,Z1618,Z2421,Z3422⟩,⟨⟨Z999,Z4098,Z999,Z999⟩,Z1823,Z2680,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3737,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1048,(R (R Z4120 u106 106) u124 124),Z1048,Z1048⟩,Z1880,Z2725⟩,⟨⟨(R u1 Z379 1),Z3904,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1291 u58 58),(R u57 Z2080 57),(R Z2907 u128 128)⟩,⟨⟨Z609,Z3979,Z609,Z609⟩,Z1485,(R (R Z2327 u105 105) u125 125),(R u64 Z3276 64)⟩,⟨⟨Z814,(R Z4048 u90 90),Z814,Z814⟩,(R u65 Z1670 65),(R Z2486 u128 128),Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1102 70),(R Z4138 u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1920 6),Z2782⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,Z1356,Z2194,(R u57 Z3002 57)⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1549,Z2353,Z3323⟩,⟨⟨Z905,Z4067,Z905,Z905⟩,Z1751,Z2610,Z3569⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3837,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1146 71),Z4161,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1973 7),Z2821⟩,⟨⟨Z496,Z3945,Z496,Z496⟩,Z1384,Z2229,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z701 7),Z4013,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1573,Z2406,Z3376⟩,⟨⟨Z947,Z4085,Z947,Z947⟩,Z1789,Z2653,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,Z2039,Z2847⟩,⟨⟨Z552,Z3961,Z552,Z552⟩,(R (R Z1425 u90 90) u124 124),(R (R Z2275 u106 106) u124 124),Z3237⟩,⟨⟨Z769,Z4031,Z769,Z769⟩,Z1627,Z2427,Z3433⟩,⟨⟨Z1003,(R Z4102 u106 106),Z1003,Z1003⟩,Z1833,(R u114 Z2689 114),Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307655 ok2307655)
