import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s1473399 : Store4 := (node (node (node (node (node (lf 1335443) (lf 3825541145) (lf 104576584825607806998102042) (lf 114852675792889672121417788)) (node (lf 120407194837147) (lf 106115691405487) (lf 123710025113761) (lf 3178801)) (node (lf 125905692598437) (lf 12101532535098593321030) (lf 1925227) (lf 3441003)) (node (lf 11879702699) (lf 132505178579145) (lf 132507192107185) (lf 128654135607336))) (node (node (lf 13825851550) (lf 1531963) (lf 123709890978005) (lf 1720445434587889726)) (node (lf 12684894365) (lf 106115691389089) (lf 7181475939) (lf 3522875)) (node (lf 10920940896786848227366) (lf 8560262142083443753096) (lf 68726792478821) (lf 3219847)) (node (lf 132503030849709) (lf 1531287651155091538) (lf 8892402629997261095088) (lf 119859250413626))) (node (node (lf 954862087250813074) (lf 68723839311931) (lf 9298167940976811344076) (lf 17249050865)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 127558718357668) (lf 3391829)) (node (lf 1400875) (lf 14832738507) (lf 139104127590605) (lf 1376296)) (node (lf 1482805) (lf 1540282755513466950) (lf 8389566549) (lf 123158724870216))) (node (node (lf 101715094462613) (lf 139101174472861) (lf 123160269275294) (lf 3547567)) (node (lf 123708011454617) (lf 125908377247941) (lf 7584161833) (lf 3408225)) (node (lf 11879686315) (lf 14966972619) (lf 132507192090831) (lf 109961363914776)) (node (lf 4228325399) (lf 123709622493385) (lf 1024123) (lf 125359358771296)))) (node (node (node (lf 110512261243017) (lf 35737953443865) (lf 122610245001371) (lf 141304224653501)) (node (lf 102815008776339) (lf 105565935485086) (lf 141302345474257) (lf 3473717)) (node (lf 1026915284316102818) (lf 128107132035269) (lf 131407546245323) (lf 3408241)) (node (lf 11745452199) (lf 1080978823360118984) (lf 141303419363537) (lf 105565196386356))) (node (node (lf 84672462880915) (lf 94905178124558541550665754) (lf 121510733455565) (lf 1720442135247568958)) (node (lf 14832607389) (lf 141300197744801) (lf 13134604257418583777378) (lf 3522881)) (node (lf 128104447402149) (lf 120410416455883) (lf 132507057873101) (lf 3441021)) (node (lf 106114751766697) (lf 121510330671253) (lf 1007733) (lf 131953878499386))) (node (node (lf 204823) (lf 106115557187757) (lf 9298167940976408625308) (lf 141304224686273)) (node (lf 8191210140627843104918) (lf 13624713411) (lf 6644359207) (lf 3539285)) (node (lf 102815948431523) (lf 15906513101) (lf 8855504637150434525356) (lf 1638472)) (node (lf 1387172460663054386) (lf 1540282755110715414) (lf 7852433461) (lf 138551887888456))) (node (node (lf 101715094446217) (lf 9298023808194401697964) (lf 53332555735073) (lf 3260687)) (node (lf 1008911880453079192) (lf 1026937276964839618) (lf 57731139051561) (lf 3375461)) (node (lf 11879686309) (lf 16040845519) (lf 131957436039342) (lf 125354526933016)) (node (lf 4228177943) (lf 119311307448473) (lf 1007723) (lf 128658162139236)))) (node (node (node (lf 1417373) (lf 101716973658265) (lf 999920078253801626) (lf 140754468831420)) (node (lf 837756402579759250) (lf 35738222010417) (lf 141302345375905) (lf 3408183)) (node (lf 1368103) (lf 128107668971721) (lf 130857723322570) (lf 3359091)) (node (lf 16040452263) (lf 696403) (lf 141303419347153) (lf 123157382692916))) (node (node (lf 117108525670547) (lf 105015911211163) (lf 139103053766813) (lf 8658067521)) (node (lf 6375596055) (lf 106115557105825) (lf 1603345246266916965) (lf 3424585)) (node (lf 101716705222793) (lf 120410416439491) (lf 130307900350637) (lf 3359103)) (node (lf 864788446912544936) (lf 120960574849172) (lf 1007715) (lf 119859653066816))) (node (node (lf 10604445847) (lf 103916399665309) (lf 794719) (lf 17248821441)) (node (lf 106113677910173) (lf 117111478853827) (lf 1612345847780524070) (lf 3473751)) (node (lf 129204361715875) (lf 8707854109071898132676) (lf 1957999) (lf 1867876)) (node (lf 101716973625493) (lf 5973385241) (lf 1908953) (lf 128657088397396))) (node (node (lf 7969714099905612644488) (lf 9298023808193998979228) (lf 106390194929471083827036192) (lf 3424537)) (node (lf 93469629776035) (lf 647239) (lf 132506789388457) (lf 3506533)) (node (lf 15906218149) (lf 1513262256791076936) (lf 111225898279995991999184976) (lf 98967321215016)) (node (lf 1396149973103722518) (lf 15101272217) (lf 8255266875) (lf 138554169589866)))) (node (node (node (lf 148439304618014) (lf 12953526441) (lf 53332555817045) (lf 8657952863)) (node (lf 10537361557) (lf 106115691421881) (lf 9445746397716005126304) (lf 3522871)) (node (lf 11275657378) (lf 7969930299079227113608) (lf 130857655943338) (lf 3506547)) (node (lf 62126769446953) (lf 12544308438262711230546) (lf 132506789224625) (lf 138550545711156))) (node (node (lf 117110136316053) (lf 103366643761306) (lf 139103322218701) (lf 70926889525345)) (node (lf 12819112095) (lf 141300197630113) (lf 130307497435301) (lf 3293515)) (node (lf 8560081976655523119240) (lf 1053955576194228418) (lf 132507057823949) (lf 3473791)) (node (lf 1080969475564863656) (lf 5973270551) (lf 811059) (lf 131954281152576))) (node (node (lf 1261056277933662230) (lf 106115557138605) (lf 123710025195727) (lf 3416479)) (node (lf 123708011454623) (lf 125908377182403) (lf 7584161893) (lf 3440987)) (node (lf 1053937981860438178) (lf 14027448523) (lf 7584210991) (lf 92369177608216)) (node (lf 101167217803412) (lf 53332287332425) (lf 17248886969) (lf 125358956118106))) (node (node (lf 7969822190145161560200) (lf 532543) (lf 123710025212065) (lf 3375401)) (node (lf 99517413499043) (lf 13826056386) (lf 16175145129) (lf 3457383)) (node (lf 3288719399) (lf 123709085573321) (lf 111225898279994892218925104) (lf 116559507521576)) (node (lf 3825639465) (lf 52233044189259) (lf 68726792364093) (lf 3825639465))))) (node (node (node (node (lf 1597587) (lf 35737953542185) (lf 122610379350219) (lf 114852565098911132447113276)) (node (lf 102814874558611) (lf 106115691405471) (lf 141302345490593) (lf 3375413)) (node (lf 125906229469349) (lf 1477237858288402505) (lf 61030211084331) (lf 3457387)) (node (lf 11879702695) (lf 132506252353741) (lf 141303419363561) (lf 131952670539816))) (node (node (lf 10134659219) (lf 34638710399027) (lf 123709890977997) (lf 1720445434587758654)) (node (lf 14832378013) (lf 141300197744825) (lf 876643) (lf 3375425)) (node (lf 1333122668064743462) (lf 1663051) (lf 68727060930661) (lf 3375485)) (node (lf 106114751783081) (lf 1531287651155116117) (lf 9445818464107209818288) (lf 123157785346106))) (node (node (lf 954862087519248530) (lf 68723570860085) (lf 8265136760400524181660) (lf 17249050849)) (node (lf 12819095703) (lf 9445602264933327044768) (lf 129757741613220) (lf 3424597)) (node (lf 163831125229611) (lf 15906480331) (lf 139104127590573) (lf 1474612)) (node (lf 1387141674337476658) (lf 1540282755513466902) (lf 8389566517) (lf 125357748158536))) (node (node (lf 101715094462601) (lf 139100905971885) (lf 122610177917086) (lf 3383707)) (node (lf 864779649745649816) (lf 954875284611965122) (lf 7047028777) (lf 3440993)) (node (lf 11611234469) (lf 16040714443) (lf 132507192090799) (lf 116558433779736)) (node (lf 3825524759) (lf 15101272277) (lf 8389615723) (lf 128657893703776)))) (node (node (node (lf 11275534473) (lf 106115288703145) (lf 122060556427466) (lf 141304224522429)) (node (lf 120407194820755) (lf 105015844126878) (lf 123709890896033) (lf 3506485)) (node (lf 1026919682362613922) (lf 114912455598217) (lf 131407546245291) (lf 3441009)) (node (lf 12819226795) (lf 1080987069898670284) (lf 141303419347177) (lf 109963242962996))) (node (node (lf 99516071190675) (lf 105016045559979) (lf 139103053766869) (lf 2105473)) (node (lf 8117414157133615939732) (lf 106115557171377) (lf 1603340847951945826) (lf 3547567)) (node (lf 101716168335497) (lf 120410282221763) (lf 132507057873069) (lf 3473789)) (node (lf 132503030833321) (lf 120960776315076) (lf 958563) (lf 138550948364346))) (node (node (lf 87421443301523) (lf 106115557187741) (lf 1826911) (lf 141304224555201)) (node (lf 1318945) (lf 13624729795) (lf 7449665575) (lf 3359063)) (node (lf 129204227498147) (lf 14832738501) (lf 9298240007368015970476) (lf 1736788)) (node (lf 1387172460931489842) (lf 1777753) (lf 2105577) (lf 119860995244116))) (node (node (lf 119309428007061) (lf 9298023808194401697948) (lf 106390194929471084095537232) (lf 3326223)) (node (lf 11208532131) (lf 1026937276964864197) (lf 62129453998121) (lf 3391845)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 131407344681134) (lf 128653061865496)) (node (lf 1396149973103820838) (lf 14564368537) (lf 1007707) (lf 131956697071716)))) (node (node (node (lf 1679517) (lf 12416622761) (lf 120960977551514) (lf 140754468700348)) (node (lf 981871590655615122) (lf 96718788228421268288241712) (lf 9445746397716005191888) (lf 3424567)) (node (lf 3154452519) (lf 119311039013001) (lf 130857723322538) (lf 3391859)) (node (lf 16040583343) (lf 6107603027) (lf 132507057660081) (lf 125356405981236))) (node (node (lf 117110136283283) (lf 104466222637226) (lf 123709890928845) (lf 8657969249)) (node (lf 6375858207) (lf 141300197728433) (lf 130307766132933) (lf 3457353)) (node (lf 128104984289417) (lf 129207314800843) (lf 139104127639757) (lf 3383707)) (node (lf 1080961229026328744) (lf 990910679573102740) (lf 1007699) (lf 123158187999296))) (node (node (lf 10604437650) (lf 139100906021045) (lf 778331) (lf 141303419248833)) (node (lf 123705863954589) (lf 125907571876035) (lf 1612349146718060582) (lf 3490135)) (node (lf 129205167055019) (lf 5302214727) (lf 7584211051) (lf 1917034)) (node (lf 103915996881045) (lf 6510288969) (lf 1908921) (lf 131955623329876))) (node (node (lf 7969822190145161576596) (lf 1564735) (lf 123710025212121) (lf 3490073)) (node (lf 95119098552483) (lf 113812943986883) (lf 15638241481) (lf 3359079)) (node (lf 15906349229) (lf 1513271052884099144) (lf 111225898279995991999184944) (lf 102265856147496)) (node (lf 1396149972701069334) (lf 14564270233) (lf 8255135803) (lf 138554572243056)))) (node (node (node (lf 1433759) (lf 12953526425) (lf 68725987057755) (lf 8657952831)) (node (lf 12684861595) (lf 106115691421857) (lf 9445746397715736690848) (lf 3359035)) (node (lf 11678318759) (lf 8560226109437932765320) (lf 1941613) (lf 3539315)) (node (lf 1369155863667154990) (lf 1531274456747122770) (lf 141303419117745) (lf 105565599039546))) (node (node (lf 117110136348821) (lf 104466155389082) (lf 139103322218653) (lf 70926889525313)) (node (lf 14966595743) (lf 7121298999747529801888) (lf 129757943210180) (lf 3178833)) (node (lf 8560118005452542083208) (lf 1053962173263995074) (lf 132507057823917) (lf 3506559)) (node (lf 434227) (lf 6376022087) (lf 679987) (lf 138551351017536))) (node (node (lf 10330573028833030774806) (lf 106115557138589) (lf 123710025195679) (lf 3449251)) (node (lf 106113677893785) (lf 117111747322053) (lf 7047258185) (lf 3490139)) (node (lf 1053944579064430763) (lf 14966989007) (lf 909419) (lf 98966247473176)) (node (lf 103366241058964) (lf 53332287332377) (lf 17248755897) (lf 128657491050586))) (node (node (lf 1269787) (lf 516155) (lf 123710025179345) (lf 3408169)) (node (lf 125905692565667) (lf 1646665) (lf 132506789159081) (lf 3506535)) (node (lf 4228259887) (lf 132505178595529) (lf 132507192107241) (lf 119858042454056)) (node (lf 3825639449) (lf 52232909905947) (lf 114852675792889672658419804) (lf 3825639449))))) (node (node (node (node (lf 1597603) (lf 35737953542169) (lf 122610379350171) (lf 114852675792886373586534460)) (node (lf 120407060603027) (lf 105565935583406) (lf 123709890961617) (lf 3391797)) (node (lf 125906229502117) (lf 128106595147973) (lf 109412288176133265261609034) (lf 3285391)) (node (lf 12819243183) (lf 132506252353737) (lf 132507192074449) (lf 138549740404776))) (node (node (lf 10403094675) (lf 34638710399019) (lf 139103322218715) (lf 14093889000143992897598)) (node (lf 12684861589) (lf 106115691323553) (lf 1876069) (lf 3408193)) (node (lf 10920940896786848227366) (lf 181425459019851) (lf 132507057873125) (lf 3391869)) (node (lf 132503030849705) (lf 121510599237829) (lf 9445818464106941382832) (lf 125356808634426))) (node (node (lf 954862087519273109) (lf 68723839311925) (lf 9298167940976811344028) (lf 17249050817)) (node (lf 14966579351) (lf 9445602263833815416992) (lf 7449894983) (lf 3473749)) (node (lf 102816082665643) (lf 14027432133) (lf 9298240007368016167116) (lf 1523770)) (node (lf 11363716799950966136882) (lf 1540279456575832086) (lf 7852564565) (lf 128656283091016))) (node (node (lf 101715631349909) (lf 139100905971869) (lf 1843297) (lf 3162383)) (node (lf 1008894837821505688) (lf 1026932878649893058) (lf 62129454227529) (lf 3490145)) (node (lf 12684992683) (lf 14966972615) (lf 131957436268750) (lf 119856968712216)) (node (lf 4228276247) (lf 123709622493337) (lf 8389615707) (lf 131956428636256)))) (node (node (node (lf 13423018121) (lf 106115288703129) (lf 999920078253801626) (lf 139104127525053)) (node (lf 120409073901723) (lf 1581121) (lf 141302345474209) (lf 3522869)) (node (lf 1026919682631049378) (lf 128107668906181) (lf 130307900137643) (lf 3457393)) (node (lf 16040452267) (lf 1080987069898670280) (lf 132507057856721) (lf 116560312827956))) (node (node (lf 117108257235091) (lf 105016045559963) (lf 121510733455517) (lf 8658067569)) (node (lf 4228128799) (lf 106115557171361) (lf 1603345245998456930) (lf 3375433)) (node (lf 128104447402121) (lf 129206375243971) (lf 139104127639781) (lf 3506557)) (node (lf 132504104607917) (lf 120960776315028) (lf 958547) (lf 109964048269376))) (node (node (lf 86871620378770) (lf 139101174472891) (lf 6510338139) (lf 17248952545)) (node (lf 53330676293657) (lf 111063963566275) (lf 1612349146718289990) (lf 3408215)) (node (lf 129205167038635) (lf 15906480325) (lf 9298226494919463764140) (lf 1785946)) (node (lf 1387172460931514421) (lf 6510288981) (lf 2105561) (lf 123159530176596))) (node (node (lf 101715631349897) (lf 9298023808194401632412) (lf 106390194929471084095537184) (lf 3375385)) (node (lf 11476967587) (lf 1630279) (lf 16175145189) (lf 3424613)) (node (lf 15906250925) (lf 1712209) (lf 1974385) (lf 131951596797976)) (node (lf 1396149973103820822) (lf 15101272265) (lf 1007675) (lf 138553766936676)))) (node (node (node (lf 1679533) (lf 12416622745) (lf 122060489179290) (lf 139104060407996)) (node (lf 981886983952629915) (lf 96718788228421268288241696) (lf 8302034753247350751392) (lf 3473719)) (node (lf 335911) (lf 128107132035209) (lf 1071986469458493610) (lf 3424627)) (node (lf 8781505959783715651750) (lf 745555) (lf 141303419314385) (lf 128654940913716))) (node (node (lf 99516339658901) (lf 104466222637210) (lf 139103322218709) (lf 8657969217)) (node (lf 10805829787) (lf 141300197728417) (lf 130307766132901) (lf 3490121)) (node (lf 6789194545579406164104) (lf 129207314768067) (lf 139104127639725) (lf 3408255)) (node (lf 1080969475564880044) (lf 5973368855) (lf 1007667) (lf 125357211287616))) (node (node (lf 1253401) (lf 139100906021037) (lf 778319) (lf 1157563658807279808)) (node (lf 106113677910169) (lf 117111747289283) (lf 1612349146315407398) (lf 3539287)) (node (lf 129205167022243) (lf 6375989319) (lf 7584211051) (lf 1966192)) (node (lf 103366442524836) (lf 6510288921) (lf 1777849) (lf 138552693194836))) (node (node (lf 7969822186296669536392) (lf 4362592315) (lf 123710025212113) (lf 3522841)) (node (lf 99517145063587) (lf 13423403202) (lf 15638241449) (lf 3408231)) (node (lf 8707709976289488486564) (lf 114912858317001) (lf 111225898279995991998988336) (lf 105564391079976)) (node (lf 1515577) (lf 1008925627771322520) (lf 2072701) (lf 1515577)))) (node (node (node (lf 1695903) (lf 12416524441) (lf 68725718605909) (lf 8657821759)) (node (lf 14832345243) (lf 141300197744829) (lf 9445746396616225063072) (lf 3391803)) (node (lf 11678310562) (lf 8560262138234951729288) (lf 62129722712165) (lf 3449251)) (node (lf 97318524526761) (lf 12544308438262711230546) (lf 9445818464107210014928) (lf 109963645616186))) (node (node (lf 810733705035423890) (lf 1548349) (lf 139103053717709) (lf 70926889394241)) (node (lf 10671579287) (lf 9445602264933595545776) (lf 129757943210148) (lf 3342673)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 139104396091597) (lf 3539327)) (node (lf 3959857203) (lf 6376022039) (lf 13651140117477859147826) (lf 116561655005256))) (node (node (lf 1261056277933719577) (lf 139101174472885) (lf 123160269373646) (lf 3482023)) (node (lf 123705863938201) (lf 125907840344261) (lf 7047258153) (lf 3318163)) (node (lf 1053944578930204834) (lf 16040730831) (lf 909391) (lf 102264782405656)) (node (lf 846777897163456660) (lf 48933972287513) (lf 15638143161) (lf 131956025983066))) (node (node (lf 87421711769747) (lf 516143) (lf 123710025179297) (lf 3457321)) (node (lf 125906229436579) (lf 12101532535098593321030) (lf 15638012073) (lf 3539303)) (node (lf 4228243495) (lf 132506252353743) (lf 141303419363565) (lf 123156577386536)) (node (lf 4362543145) (lf 104576584825608357357961290) (lf 114852675792889672658419772) (lf 4362543145))))) (node (node (node (node (lf 13020446866) (lf 31339638497305) (lf 121510733373595) (lf 141304224653533)) (node (lf 120409073885339) (lf 105565935583390) (lf 141302345474265) (lf 3424565)) (node (lf 810742502202319010) (lf 119311039013061) (lf 109412288176133265261609002) (lf 3375473)) (node (lf 16040468655) (lf 1008921229322191048) (lf 132507192074417) (lf 102266661453876))) (node (node (lf 10403111059) (lf 94905178124558541550665770) (lf 123709890977949) (lf 1720445433782452286)) (node (lf 14832345237) (lf 141300197744817) (lf 13134604257418583777378) (lf 3440961)) (node (lf 1333122668064800809) (lf 113813212455107) (lf 139104396091627) (lf 3416479)) (node (lf 132504104607919) (lf 119311307415701) (lf 9445818463007429755056) (lf 128655343566906))) (node (node (lf 1237015) (lf 106115557187765) (lf 9298154428528259072156) (lf 141304224686305)) (node (lf 14966841503) (lf 13356277955) (lf 7449894951) (lf 3490133)) (node (lf 129204361732267) (lf 14832771277) (lf 9298240007368016167084) (lf 1572928)) (node (lf 11363716799950966136882) (lf 1540282755513368598) (lf 7852564533) (lf 131954818023496))) (node (node (lf 119307817394325) (lf 7084401006900703232156) (lf 53332690051153) (lf 3211535)) (node (lf 1008911880453079196) (lf 1026937276696404162) (lf 62129454227497) (lf 3514795)) (node (lf 15906218155) (lf 16040714439) (lf 131957436268718) (lf 123155503644696)) (node (lf 3422871575) (lf 14564368585) (lf 8389615675) (lf 138553498501216)))) (node (node (node (lf 13423149193) (lf 12953526453) (lf 122060556427418) (lf 140754468831452)) (node (lf 120409073868947) (lf 35738356162593) (lf 123709622460577) (lf 3359031)) (node (lf 1026919682631073957) (lf 128106595131529) (lf 131407411765419) (lf 3482023)) (node (lf 12819226791) (lf 1080987069898653896) (lf 132507057856689) (lf 119858847760436))) (node (node (lf 99516339626131) (lf 103916399583387) (lf 139103053766861) (lf 8658067553)) (node (lf 6375612447) (lf 141300197728441) (lf 1603345246266892386) (lf 3408201)) (node (lf 97318121808009) (lf 129207314784459) (lf 130307900350669) (lf 3539325)) (node (lf 132504104607913) (lf 118761551593620) (lf 958515) (lf 116561118134336))) (node (node (lf 10201784466) (lf 103916399665325) (lf 6510338139) (lf 17248952513)) (node (lf 1297071879269629976) (lf 112713432342723) (lf 1612349146718289958) (lf 3424599)) (node (lf 102816082649251) (lf 15906611405) (lf 9298240007367613317292) (lf 1835104)) (node (lf 103916265447573) (lf 5973385289) (lf 2105529) (lf 125358553464916))) (node (node (lf 6789122479188201341064) (lf 9298010295745849426076) (lf 106390194929471084095471648) (lf 3408153)) (node (lf 11476983971) (lf 598087) (lf 132506789388489) (lf 3457381)) (node (lf 12684992677) (lf 62128917192777) (lf 62129856946225) (lf 138548666662936)) (node (lf 1396146674166186006) (lf 123709622395033) (lf 8255266907) (lf 131957099724906)))) (node (node (node (lf 13691617436) (lf 106115288604825) (lf 1810525) (lf 1153060608667254972)) (node (lf 10805813403) (lf 96718788228421268019740704) (lf 9445746397716005191840) (lf 3506487)) (node (lf 96218610196643) (lf 8560262142083443769540) (lf 129758144315562) (lf 3473779)) (node (lf 1450033) (lf 1744981) (lf 141303419314353) (lf 131953475846196))) (node (node (lf 117108525703317) (lf 855787295844155546) (lf 123709890928797) (lf 8657838145)) (node (lf 10805829783) (lf 106115288670369) (lf 128108474179749) (lf 3195211)) (node (lf 8560118009301034123428) (lf 981897982156300482) (lf 139104396091621) (lf 3441023)) (node (lf 1080969475564880040) (lf 6376071191) (lf 811091) (lf 128655746220096))) (node (node (lf 10330573028833030774806) (lf 139100906021021) (lf 778271) (lf 3350935)) (node (lf 123705863954585) (lf 125907840311491) (lf 1908841) (lf 3391835)) (node (lf 837765199746654370) (lf 7449731143) (lf 925807) (lf 2064508)) (node (lf 103366442524820) (lf 5973286937) (lf 17248887001) (lf 123159932829786))) (node (node (lf 7969822190145161576584) (lf 4362592315) (lf 141302345490653) (lf 3277089)) (node (lf 125905424130211) (lf 13826064583) (lf 16175145161) (lf 3424615)) (node (lf 1433647) (lf 132505178595533) (lf 111225898279995991730552880) (lf 109962437656616)) (node (lf 4362543157) (lf 1794139) (lf 70926889492573) (lf 4362543157)))) (node (node (node (lf 1695919) (lf 864792845361676440) (lf 68725987057749) (lf 1720445434587889758)) (node (lf 10805813397) (lf 106115691389105) (lf 827491) (lf 3440955)) (node (lf 1384489) (lf 8560262142083443769480) (lf 68727060930667) (lf 3187075)) (node (lf 106114751783085) (lf 1531287650886656082) (lf 9445818464107210014896) (lf 116560715481146))) (node (node (lf 954848893111279762) (lf 35738222026805) (lf 139103053717661) (lf 70926084087873)) (node (lf 12819095707) (lf 9445602264933595545760) (lf 1062977070777794724) (lf 3375445)) (node (lf 8560118009301034107016) (lf 13758980293) (lf 139104396091565) (lf 1245208)) (node (lf 483379) (lf 5570617367) (lf 8389566565) (lf 119860189937736))) (node (node (lf 84122774184073) (lf 139101174472877) (lf 123160269373598) (lf 3514795)) (node (lf 123708011454621) (lf 125908377215173) (lf 7584161865) (lf 3375457)) (node (lf 1053944579064422562) (lf 13893198023) (lf 909359) (lf 105563317338136)) (node (lf 3825623063) (lf 53332287234073) (lf 140753059381432) (lf 138553095848026))) (node (node (lf 102815008792731) (lf 516127) (lf 141302345490641) (lf 3309867)) (node (lf 99517413531813) (lf 1477237858288345158) (lf 1080992018976014504) (lf 3391851)) (node (lf 7449600047) (lf 123709085556937) (lf 132507192107217) (lf 125355600674856)) (node (lf 4362543129) (lf 104576584825608357357961242) (lf 114852675792889672658288700) (lf 4362543129))))))
set_option maxRecDepth 524288 in
private def p1473399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x254602488f90e7d1fe631585af042a219c3a584510b8217143ab87510c8219143aa87470aae09e430f888f0e621cdc3a486630cb619e4349894303d61d0408887f891a7012439f83cb11a61d2c47cc21510cd234e1e685c1122e1d3a457c0490e7e0854457874711f2234c4ae84d711ae219c3a588cd0d821b1432c865d0cf61bbc46dc87f0ea213d44a848d780921cfc10a895d07d60fcc1f8874b0e921d3c46b88da92bb177c1f583f307e21d2c3a4874f05de0e4446d845112b720b41e049558e661b2a47cc8af0e8e012439f862b0ca21914327874f0eae1d54228895511f2256610a88670e96155c4abc8cd1052187a47cc3eb07e61d2c3a488cd083e0dbc36188f908d5255645787470ca21d3c024873f042a0f2c1e6895390ce1d2a457c8af12aa24ca46bc6c10cb2235a499c0490e7e08544ab827912661d3c1f888670e96233435f86c50cc6197439886ef128e1d5431a88e69267085431b890312a61cc433188671265255e2ef83f10e9e09e431b895292ab22bc45bc62b00921cfc10a827912a6219c3a588cd0d7e198c39888b692a70fac1f8874b0e9e23344148902915f012439f88af11a70f2c10a85df10ce1d2c1e7874909fa0e8c46948af8c560edc13c86230e62198c33c86e9076a135c4a38755115e25463a0811502450ed635f8679076a0f2c024873f042a011c433874b079e0f341d087490e9e105c32687551286190c3a087570012253e20e894f0e99250e2708942929f01dc241849108160c7c19082c9129b0d7c17c48678072219c0eb894b82de07624a4c74904f2223a4a1c199024d22be26b84f512861d440f4849f115d248643486e891a7135c279892111a5251e26b84ed110125162e2874909e61d424a1c4d709ea1d4443f85570dde188432e8738924324843a8493d84ca098c49e494185de133249fc3a903b524f629e80169277091c0ea466b841606bc15d46578032195c33546eb8cb2127c2e386eb095924e63168754926f090c114493590522332499c6bf119d24c637987330d5924be20b841f12361d5a496c6c10e4e1b82447c36f09be155c447830291b70e6c20b841f0eae184c307823d04ba098412f851b0e86005c2e481c30a820e7c34487510b6e197437784ae91af1abc33d84d711b6048c181874106de235a495c1bb0e8524a620f839a924f157430f4925893e16fc29184ae9247048c490c90110fd247e047823a923b14e400b491b84ba184a48cc8870dd1245e3218756922b14e42d349138a6e1842488c53d11d50bfe17f86fa921f1ffc361490d8aae242e24f84cc921305c4084490785de12c624f84d0895712ac2d584b0911f223c31048b78c4622dc228874e920b18cc3aa490388a2188a480c8ed0cf523fe30f88fd910e1b7a47dc18f004123e632d86e2905320a439848f787421d2a469c4d709fa234a47ac7270d09236e26b88db060623ce1b7875491e307243a148ef910e1882476c7270dd523ae29f801691d3203c33c46738dce19ca473c5570c4123962ad84d491c710cc470c2db0755237e34788dd8e661a8a46dc4f9074704543a0439b873616b41d148d989b2218246bc4f90ea90d5e1e083570c3d2356129823491a7048c3a0456f848a070c34186850d0e198c32c865b0e621a943948621052615bc2fe48d185c2005a467c74b119b0e441cf48cb873e1d2a464c2410bfd231e2e18742918b1a24091867d8cba19f2461c5bd0d061ccc38848c185aa0eaa45fc543002d22f621e860e8e4b1c9c39248bb8eae17043a548b9910e1a0a45bc62b0c9a188445ac5570ea922ce0dd81c903d622c64078682915f12b4456c5570dd6133c455c6590de922a6210840e8d1b198434648a7843206bc09e48a584be005a451c7270d0a0722450c39f113f197c363489d895a226e1cf88998dde1c3c362487b8c8a21ea44bc1c90d8e2256373868a91271abc448c7270d81223e44386ac911b0724256888b906a1a22444c5eb0e99221e3998730910b040c0ea488385a6001a440c75110ff127c256487d8c8621ee2f08756839b17240e441c3838616bc0e6469b8cc61a6a43cc20f05890bfe17f86b58cbe1ad243bc52d0c2121d631488738d9e1c7439b487185de0bfa437c393073d21b60de8243038921ae0dd81f9022a0724268868310d31ccc3794867875a0ebc0eb80a910cb0d2c00b48638b8a12b2430c49f0951217e12c8016908f0d04423485d8376209639886631049216e26084bd069a14ec00b4859898212f41a682e290af055428c485589421474283485383260082428c5c3048a18c42fe484f866a0554003484d8686059c00b484b8686104a424c6f30e6619e2423c3430c1d2116046802090871a54420c70f0df120fe11a883d818e103a41dc08f081d20e61418234906f0d8401048358cba1bba419c04903d920c60fa882f822a07aa416c8290d9520ae17787c09053198c35f4827898612ec27a8106904b1a0c0e34823885e005a410c2571015207e12b8255002d20762898519103705cc40cc343002d205e0c780f0902b0cbc00b48138aa6133a408c3350a2d203e399868e901b1bcc266480b8a6a14cc00b4809848e08d2403c27b0c41201612285fc90070bcc400c3310599199e33380188fff196c39447fd859214423fdc31f063a0d141c547f98206002409d47f780720eba3fac099002d) (ReplayFast.packedGroup 6 0xf0a331c6bf0092198c36583c2931b26340e34991833215ca4c7c8b103d926364aa86829317155430f495f8c6e257a4c4c9190951261e2128612930b118c24c46a986721052330c6610d51260e2ad84cc9303114430f497f8722107c1ce890f0c051ffe3ff86ec92fb0dbc2b8497b8ab6133a4bcc27503d925de29085fc92eb1a3c399866c92e701240f7493192620bf24b8c1bb03d925be11f829492db112c24c496b87220e724b4c2730465259e17783c092cb1cb44b1c89f0739257625388990731256631a82770c4909ae164833f05d109a6135801104d122f63248951114a14f445e49518c26184421f8910929f17842ff87230cc61cc4403491587062452452c2611149250e1a48345097524ce49984390a82183a499c8bf0c1e184421d88a4925f211c19b4913869e005c21d854c91e70d2c17148eb89c6138426e87eb070a1f0a447c34b05d113ae44784eb0eee139c3e144eb89d613943bf488f911e1faa467c8b30a82150c46748d3916614fc29e88cf9046005c465c2610c2522ce307861104be208a02ec20700b9223e3e384e90f0521f626d84dd0eed208e218882290f70d8c1ac85a490cf085c07080768ddf0fbc24d46b381460d3c47546af832204f2342c5eb115d197e2d3865d830e16722b7c171002d123608b813a876f1c3c35943b584f6240a1cdc7530a421d42154c16f002d078613c862083bf012439f81df03c20e6c2f685e10bd617a43a287570e9a1d4c154874303ee1d1c12686130c2210c4405439b83c207d40ef80490e7e21ec3a381f703fa17b42f085eb0bd21d0c3a087450eae1d343a9825303ae075401a80ff1016005c217861483c3077c2da85b10b52012439f81e10bda17842f487450eae1d4c154874303921a0c344868b0cc6197432f86f30dde1b1c46788b30bbe135c4a386590eaa1d242ab89408553085412986130c22075c053880a83c3077c2da85b30b52012439f862b10f61d1c43e874f0b9617342e785e104f211443ab86410eaa155c31387310cc61a0c35f81c90e86219c1da88ca83bf012439f856f03ea0aa40ef81e10bbe0e6c3a185c703f21d4427a87408737177c26b85ab10ce234c3a585c50ea213b427987550e92155c17782ff099907862d683cb07d60fcc1f8874b0e921d3c2e4895d05de11443a18747078224bc36688910735077e0fa848d09ae078c0f081df076e1d0c0fc874109ea13f43428750876f012439f86af09ae011c433874b0722223c3a783b7073e24cc36287470cba038437780770cb221fc4b1800e876f0f3c1db874909ee19643aa88db8dd2155c45bc6630e6218a2447c391079a11441cf86bf0cc61b2c3888731078216f426286288d5f135c1e583eb07e60fc43a587490e9e1abc466448d83ea012439f85df07960fac1f983f1119e1d2c3a4874f0d7e0e4417784510cc61b2c1e042a98ade0aa424687430b8607dc3ab88858c8a1d1a246c48d0b9a07d4024873f10ce1d2c2e085c50eae1d44322874703fa1d0444281030c1212f2246c48d0e86171c2e187510eae13d4322874104061d1a246c5d70c5625443a585c10b8a1d5c3a886410c86191427987550e9e1d1c3a4827907b2223a154c62b0ade07d4024873f008e12342e585cd0376078c0f081f903ee1d043a386510c8a193c3a787570eaa240c2ab87310e6e198c32d86830dee072c11e82430e8a22dc4478749001201dc15482b9046604fc09e80ed0312047245bc0490e7e011c1dc83cd07a6134c26a874b0e92136425180090ea21d4c03b82df05520ae42608233027a03dc0a9811c910317ec424c8870e451236315856f03ea012439f87430b961734433874b091a1d1c328864f0e9e1d5422883cd12b112361c8862b03ea012439f8047116e07f41db83cf079a1d0445787490e9e1cc400486430cc601dc3ab86bf091a253c1d047f9801e01da360c3cf11991a163a4849f05de21fc49084d08cb3135c27988808adf012439f87f90e8615bc32c85ab0b5e17242e385c30e961d443ab83eb0d0a177c26b88488d0b012439f821b043a1d1c3a0811504f207ac34786630cf21a0c4a181c30eaa08f448946598ff21d0c024873f116606ec0e486850d121a2c32c865d0cbe19ec37786c7119e177c26b88da8d5f1b0436286590cba1abc37788f3060522ce10d821d0e8e1d0408a82791165233e1e583eb119d258629187548adf1fe43a180490e7e15bc2d685c90b8e170c3a587510eae0fac32086430c8a1d543a7874708a225844b282df0e920f4c4ae49658976181c1d5496189e613d43a4874107a60bbc4a183c112aa19e245cc51b0ae915be31587f90e8622e43a786510c8619343a387570eaa09e42b748b98c561fe43a189610e8e193c3aa84510376155c0e488b90c3d258e27a875092c318ac3fc87430376072434186630e62257e22888ae91e7251c47949458e661ba246bc4190e9922be13c86228ff3012439f88af0b5a1fe4469894507e60fc446b87490e9e1d1c4aec27905de18dc4a9c4511206252643983c08d9f1c7436749458b5608542ef886709ae1d2c2e28751109313d427987410e92045417784d11092048a469c2150796177c433874b079e25123fcc5cd115e012439f82150ff21d3c32187570b82254a3fcc8af11a618ac024873f0ff225443a585c10b8a1d5c3a886410c8a13cc3aa89490e8d)) (q (ReplayFast.packedGroup 6 0x90c3c8841b0f1d2bee2f285e70f412be60d9816d02c2144a57bc2c905aa2bc2573c00115cd2bd6009809095e70efc0f74af18a2225dc2a7493381da24ca577c403085a25dc00b4ae7806628960ec81d702de0422509c335065e100c17283aa91a7234c3d085e50bf5277e0de82030389266613a81fd052525fe19a82cc92ef14440b385189267058c083490d837e09d40fe811503d6237c14948d38f46106c3d0473389ba2892393c5c513bd1c861e6897e8e3b192c499471b8b82266238cc3cf11a51c563178a128e27136448647058bc625da36ec18115cd1ae636e86b880331c1400c46b78e421ada388c71d0e291b9e39387128daf1c9c36b469d8e4e1a72355c7330e211a8635586a08ceb1aac33a46db8dce1b6a369c6e70da516f638d85bc8e2f1c642de47158e2a16f2388c7110b7919a638b85bc803319a400c4aed869e005a42ec1fb10b9267e274899e944b171c5124a21893e28824efc4db12b925fe2e0897e9333137c4ef48d38b8a2662324c64911a5290631c8a4092b317b44ac49778b7e25da1dac5ed0769239625188e4952308745484a5589b22952540c21d150127662e189d8928b13744a2486d8b8621b2403c5ed100d21462f088509517058c5454a938c8a2a4a575c20f127529be1058a6e94470cfc5114ae981ea03fc0ac4ae782c206d2572c52f09792b8e066820505292b860548449002a09c256fc00900ed2b76199840a95b7003409e8ad9827e2b5e075811c8d671acc1624ad5849a261a569c0ff002d2b461b4835b0b492b3e2cf835d0b4d1c3e199836a8e071c3c3814acd801201e2565c50d08251a1e38e86869593114c3e546ff8e4e1bfa563c097057d2b160a2819495870b7425f4ac18a5e144419f84ba957f030411a46b38c221acc3094abd8a5214ac00b4abb829a08ca332c66500312ae60b3815893730bbc4dc4ab78bc62ad628f85fc9567106c3e54ab1891e169a557c59f06921692556c0bb05852aae0dd804903f607bc4ce83c695530edc1804aa78e4a1b32504ca090bf92a9615e82bf02da0d3c551c0a3002d2a8638e868703952a7e06f82c0953b17842fe4a9b893e1f3a54cc15304652a5e11e8232952b16ec4c94a93849a1842548c4fd151f0fcc2ef4a8d804a02640214a8b81da0432544c36d05da0c7a543c0ef04652a160ac823295071cc42b94a8180120fcc03b4a7f8bca106c2fd4a7d80921d8a4e5c9cb0bf929ee439899294f302dc0294a7782c608ca53ac55b0c3d29ce0aa823294e30da40104a6f820624ea536c23d057929ae12382be94d303bc08e4a6385da298a533c0b5012e0392532c0d9011a0322531c36d06312986006813e938f15c4379c9c70de5297e1ca87ca94bb194c1c285a494b715cc2fe87250e11296616e84ba923b08ec119809b1039151e29d891c8a8b151400a854694af178c42a4a55893e155c2674a539312262a528c4e71321293e0df827b0451293600980110a91292e215861313d3103c20581730136211c00b48dd8b5e16b4024828793d227fa142c28700360a12365c1ff019a264c14a88dd0d95292613f84570c4527fe02483d7078927562da85b90df327fc31046f789a61bdc37c871d0e1e1cdc34a89d50c41291e21f843d002d291621c843b002d290e009801504cd29061b7855309be147c2b84a3f879a25aa51ec1d903aa029401f4a3b8f4e09043db4a3986920e1a51bc63d13e5257624f895c946b07f40df827503d51c4e38985bc946713b43a84a3181ee12f250cc11514321332517c3d9145b0e4c1cc4a2b8136005a514c6c70731289e2e485c70f9d289651289449203026c209471f9202048a332c71f0cc9289644581c494470b2419c4a21899a287e49084a6943b0294488499b8b7a266c1e04a1b93f20f0250cc84303d5285e0dd8832942b178c29085fa942717844c04a118bc217ea2bcc1990af1283e26c84a6941b1cb444f896a8ddb1c7437684a6901b1ccc40646c38e3a1b0a505c5fb14131ffc2544a078e3a1bb2338c71d0ce127fe4ff8738940b09e40dd89f303ee2802501c49f09ba12b2358c71d0d612806394869303d91a66355869893ff210426649fd8bd218824efc49f13bd27ee1e084cd13f3210436849f789b224344d1862293570f4c4d549f59346187a4f9c2450b8617fa4f8c7390aee1c36387870c912b0cdc28b46c78d8e22540e349ef84ee18824f2c51d13c927b62ab82ef1292187a4f5c04903fe264c13c89e9933a07b24f3c1bd038d279625084a893c723f423646e58dce1b924f0c5e30a3e17ea354c003011e1aa232dc65b0d0e071a4efc523094d2776066899313b7275c23649d98bce090c2ff48c98bce23224ebc9550dbd27562da81ea93a7155c30f49d19346134a4e7c8690e4527362ff89cb8e5e1a340e249c98ae21cc639889c78e661c1a4e2c5690a21270e01c8078938321242ff49bf9092187a4dec7250dc126ee2a989b9894613324dbc1bb038926d603d83fe936700cc0ed49458b8e2182347c9450d1d262e2f4898a936321a435f49af822a133a4d6c3d913570dbc23548ab822a16f426788ab0e2526a631a8279115e269e0f589a58e6e1a4e38e869293471cdc4d0c71d0ded267e2e281c51116218a4b1c9630e75267636986e70d2d266e36687270e2526661c8899785de256e4ad896a932b17244b549938092) (q (ReplayFast.packedGroup 6 0x2a41544c6184aa095c6304c638d3216f2630ca47002e0d343074c5f920210ac309860f04aa095c1a6801698bb22441cf4c5b87220f441cf46c787220f44363839e98b30e1418f4c57858e0be262ac3850939314e2a8859e98a31bd42674c4f846a08ec0b28270989b08d40b2823a915b136424f8945022a22b2625c2411689312611a823903162ae2623c1030979280613c81bb14022142622c4e7094215542538c4394a223b438449e58b8e128460789e4838b16e40e24a13982a10845ec840f1426104a620c63512b21cc452848618176038a35dc5c507262e82233c5310a5e07540ec8371814a005a0bdc341002d02ce29185bf09b2155c51084d90a4616fc43085e10c5a155c620861f06aa0bbc310817b0166136424f85230b7e15c433286bb094e20d439585fb08ce0dc2620c4d90a4616fc0bec17d0e6d2186385817d940e21820bdc55709b218b4291817d02f62954379857294531724121841d145130fe106893a987b0eb41d780a911a130ee597885e9027128c4094c39896a12dc1a84c3781c201e261ac6ab0d060722619c383093930c60d685a2985f263c3a04c2d91de1c8a615ca070955140e2f6869f0e6e140a5dfc1df03922efc39f4c298cea1b52281c2270a061882613c6a10e5d30961cf8c23913e1c5a610c205038d307e39b868703ee071a60ec3910ef1306e1ac8388983305cc1334c17860a0b1c1724c1588420eb2609c4e713c9303624b849d06b60e22602c9a10d9e0f5c60248cb8ca2303238ec6510e3a10ec4654c0d967e10ec6064c11844a1882607c8350cd122fe2a088be981b2cfc525825f1489302e25186e6981314742534c0787a630161778c03899a16dc1e0420984122f42600c73717ff1b0c4b549f193e218825fec209019a0a5a5fdc2c917f30cfc1724bf797b20ec214ac27705292f1e5e389d897db2fb417e4bf588560eb25f9c4bd098613cc1714aa184862a825f8c207038d2fbe20f874a931f09ec4c74aa195421cda5f6c9550d592e4e1028b9297d70e441e04be986de155c2b84b6384ee08fc5b14be784ee188a5f2c3e717792f6e5ed840a97c7149425d4be189862f7e499851697bb09dc571c23f15c52f6e060841297b30264012803c97af1a743524bd58a5a18525c9c1bd17252f4e0a0851296bb06fc5ae4bd184ee2f325e7c33d070d2f361208295819a0a52559c41f15652f2e20d844f13b22f264248622931f07e40de81df131e07225e3c72d0dca11b25e2c3eb0e7d2f0e0d682c29783012402c4bbf8d1619cc02c4bbd85be0eaa5ddc2d907552ee6461886c88ab2104334435788aa0d5a4a4c4551292249a5dbc1bd176b090c0e54bb38e521b0c4944bb1961a1d0a5d7c9110c212eb62ab87969757105c11e86128d6f184c30885431045199e35b8666975311445cb4b0d961a1d3a5d3c55b0fc52e963f285550fc52e6e3458673113e1a241db883507b62e6c02e8469060503be0778156961b17b45864b93847e2e4a5d1c6c712d52e8635586e909512e7e1148b9d80f6103a5cdc4e9073216dc4314b0d8e8207e45864b7f879a2332586c45116fe2c325c9cb9315c52e660a58512972f0e441e14b9587221c425c9c65b0d4d27a630989e90c1d2d2e59f842f08622d2a525c80b0c21240621586130c1e05cc52589010a5a150400b809b014a104c1d88b9186c2288a5c7c90317172e2c11449018856184c3078173149624040528017108e104c0128b12920305cc21583ad07620f9c1a682e5002e0b244804b8d822a26a2450c8a10d152e2e350873c9713222c0e44897912e2e1a5bfcb7f0e6d2e1e1ed839c8d031844309843f1015066e340819a970b23b42564b83898212ec0b881069287250c1c3492f8a5a24bc523860e970304544bd4b7d96fa1cda5bfc1bd16fb1a1c0e44b7b8fde0dbc3e2492f8a8618440b781650986144c28b82d906c624ba5bcc4a3169123fe2ab88ff13592dde296860f0c2212ec1a58b758152110a5b9cb730f9a0f3c3e04b73879a0f4c3de4b71872227b25b7c8730c3d2db63f289ed0f812dae330873c96d31fcc4f687c896cf0bbc4fd4b6589da12f25b1c19904060a4a5b0c21b0bbd2d7e0fc882e96bb09ec0f64b4f89462d3a5adc7350c3d2d6639b868713cd2d5e2f68b5116ab06fc59e4b53893e1c425a8c5ed16192d3e373873514e92d3659f843f087a2d2e40588a50c212d2635586bf07392d1e2f9874c968b06644864b438d3207aa5a0c1bd0dcd2cfe307861304c2202a59ec6e70e6919de42382cd069a0d2c30740cf893e1b9a00cc0190cee033a4efc23f13bd2cee2f685eb0f412ce62f68b0e966f114422987d6966b06fc0f54b3386b60d9418f4b3182aa2472597c03b04b6075a596c049078d2cae05d80e4965306340c880f0964f2af42884b25803e0d8428c897702ad2c8e2f385e30f4d2c861b2836105992c7e3b68a410ec12c76062805096370d6c1c64b1986ca0be24bdc4a312f52c5e3f1841b0fb52c3e5868b0e962b154c2824b1381820242588c49f0a42129a587c8af0f352c0658087ef0a421faa586c27b0c452c2e1b4856908bf006c230445d88be007422e45838b06162c2884b09933a07ba583c2d106312c160628052960707f40ff87589603147c29187e895fb01243b248d395f6234c57e85fa95ff0ebc05383aa95df10a45774afd8bfa) (ReplayFast.packedGroup 6 0x2f4631e8bd0979b18f45e64b938b922e4a59cc2211671324631d8c909a6b128469a4be78bda2f9a671c20319c52f7631b8bdc970f17245c34bf18b922fc2592c3691649260e25189829b3b179c6ce4a158b7e28526e1c4df1919139625084e49b83156c4fe4cc78b82331a450c6311141277e2e389de949f17b452740ef831203ba67bc0ed19ed36fe3618a3e9b7b2ea43ea4dbb800a041a6dcc24d0c2536de00080fd147936d620f83911ad936ce12289b783ee26da684c279022a3422356c45105de0bf460186ac983f170c60f4db189da193c2d34daf889e106c2354dad926608ca6d5c451131536a61e38873120523162e488c50391369e6b687149b4b17844af44c5898a1c526d1c5e70486272a6d0c1fb038d32461208c909b3f00e410881d89b3b170c12185fc9b3709e46844d9999461bf24f3c64f16c1222e0fc84ab1116279a6cbc0ed0211365612986149b2708441f48039159936460dd81ee91d307bc47481229b1f0b94001803c9b1b268c3134d8b938218826c4c41f142126f64de8a109b0f31ac62b831e9b0b127c2674d83821e03c25d4c3cd175136062df8b109aff07f413c849f09ba045426786fd10821a6439c8c950b6a18826bec7370d9e2e5a6bdc5d107551a1631b844f0d0935e6293860e9aef1b3c39b895e9aeb047409a4d7388a20f54419899d165935c61ca845312cd2bde16c8af69adf07fc2e082450376329c6b2435792aa221c1ab4d6d8b82258a6b5c7370c3d35a62f382410bf9359e01f81da9acb09e44194d63866a102a6b0c887101e188c2da88329abf023c11c4d5d80d60112505c5231415356e42087390e292d9e1c88b66838708f40e14d59819a278a6abc41f13c113962e284e51811355626f897c9aa7023c2094d518e4a27826a7c9a30c4135362df8727094e16cc41a872b0bf5352e0df84549a931b9c34888329a8f0e5459e8cda9a8b09144e54d438b66187a6a0c07900ee008c0294d3f80720eb269ec31f18ae0c8269dc52f05ae14441b382cc9a7306bc2cf4d3784a608ca69ac51d0a092bce2dd8af297f31ff45fc4d3397021e9a698c0a711e62f5e001803e933309d40df899917ae089a697c1550a2d349e0ec81d5014a349a696c1d51a57093c12880169a5307640ea84bd098202941a68d2782e6005a40bc50902e2205c48e4d258472102428b4d23846a08ec0548165002d300e43489551805348610982150015347e1fa800b063526561e889949a3b0f5c5b34d1b869e02a400b4d199a2e10ec522891104aa184268bc6130c1e095c4884d15901609943094d13876212e40ed4d11870a0f842494d0f8c9e343c15f80d1002d343e32781ad057934361c286530939342e019803b012531ee63d840e995306ec2e38ca89a1306ec0fb81ea9a0f029401e41c58b560712682c7710f2e1e243c38791121b066431f890c9a070c344794d01869a0b9267fc5eb08a6187a67ec3e900792d363228b4c99f70cfc19b4cf982d606d267bc16302ad33d604f82c099e7028c0724cf1813a024a677c1d703b6084c0844ced872227aa4b6c0e30931015e1e1896d00ad33ae024805699d30fb46574ce789f2177a672c4531315226e2bf84988d13171c274889b0d11338e11f81bd0e65337e1ca8cde8d131a242dc886299c3044409d4cdf88a60f0a66ec5510a25336e2f584530c4533661ca844d0785335e20f896a99ab0e443734cd3881602be1b48510815b02b4057862299a3170c0cc824514b50ede2f385fc8607036424a405b8d221a5434b8891076e19cc369896b0606016c5cb841706da25b6065896c999f094c0ed4ccd82b22a5a665c5e3181533261e889928bcb170420e85e50bfd331e1c9841d073933161b78576998718f420f89d899831a9439289f2997f16f45a1c115168532f60c98288983f09140dd8c1e997718c42f0841d08a62f24450496f83ee09d44b74cb98aaa27f2363c5c90d8d2e8e1e88ba28cc70e4c2e483d112d6114c331468b8b921a2a65bc5ff047a32aa4bac05912ea07ba65ac11518a132ce08a8cb185de2aaa657c64f195b13dc2ef468989d21a224e5c5c3139502c613f81ed0162188a655c44f0bd6188c1ff827300f608d2654c49f1335329e45881c6986f0fc461b4ca583b20a640ed4ca38d3207ba514c3931451328617789fe93cb139c4f24c9f843601ba455c553094622aa64ec1870365326e0d181949837038424b849907de306a64cc44d18f1325e3258612992b09e40f549ef8bda27ba5cdc891073122862f089f28d172e6c0e446898b92218c0e485b711410c062f0855714b5017617784d707a20e4434486830d160edc4aa889f0ce60c044b3839d00ba0db422584170196324e24c85d7092932460cc8998991f1b4c4ff4c8d85de26ea4c6c5c907220f444c6899299170f444f54c898bd626a2643c39112ce275c4d64c85879a03344b5892d925a11b2641c6ab0e4532061e68391132620b45c34c7f819611b263ec4a313f531ee1b0841295db05c45764c798c7e26aa63bc5310a5e005a63ac21518e700e40eb4c71802600442a648058b862012637c3c518db27e4268493185de138c49884d0824b045402482ef09c627fc36886d50cfa19d434c812500b60a3c0f84c6b89ee0c82634c2ef07ae2fb44ff4c6784c6099400b48658c22183c131826510c93196308860f097a)))) (q (q (ReplayFast.packedGroup 6 0x3a92377c3850ddd334628f8cd09d97159428e8c429d93090c6ce8c2704513b1e3098261117d3b1620c8b869d870ebc57f803c9d83105c1d54135834604d275fc38909393af60c285a290a70da406388529d7716942ce816d03613ae619a8e4c9d6f02840714eb580160c7a0dac13d027605a40da4eb3802e0b841d54eb182d206ca757c3e51cbe0eb261cc1d903ae289461c885e9d5b041469384c29c73116c71c4eab8722266a753c34f0c8a3a9c16080a3002e3aa60b382329d4f0d3c0b68017013a08d2551c219057a0afc0d48aa29d4b00d40eb45978b2e162c0ba485f84b6217a40ac40f0816021c40a4abb84aa2aea430c49d10c2124a751c5f10bde1e8249ec951127a3a86308860f087a319a74fc25d03aa184448d8171069e15225fec63f17f927d62ad89f512f52ff60cc8bfc9d3b03d40ea4e9b8c2624f430748c393be171c24f88c29d33002c18c415182a200822cac595092d3a5e11c80bf01253a561258249002d3a4e12a8a469a33191c68c4e9185de114c3df4e8f829208ca746c5bf0b861e4a745c5610ac60082678c239046602fc6784e89846608d40a68e87810e005a742c42d0852005a741c395089a259a740c0a118e530ee01c8c3a9cff05bc0864e7d98ce184473dc17103b539e6523854a9cef040c62384c1069a349a73ac2790f7139ce434880f1c7a16e40f74e718b5e09e40f646f98b5616a42ab84df0df139be2e18c2e9cdb125c24d8347071130ee63981d9187605bc735c0a904d939a60b9817103b9399e20f8a149ccb202c289489b8afa226a6c4c5c10c5e3622731c09d1bb10136011804c957f031c55f4e6184f209ec3dd8aeb0f5522360fc84dd093e171c4464bed97da0f1272fc433086e005a72ec44b08b21f9c3198d8c9cb70f4c4b34e598c4e268c6c24d8d8aae363452a4e578852104a72ac6351ca709e43134e518b6a16cc22889ea9c9f17842f587de9c9717843f94b479a2a392c296860d101614d404e80a7168e08e40aa8cee968f2d1c3a24e4d8a2e14440c681569c972d1c30882530e892d1e68a8e47168d39260c581569c8f10bc2188c671495345668a860e9c87029c0eb4e418c8a2d2a266c21919ce1e5c2ab84cd0f1613f42ef86510c8a390c3c8879901661e4c576878d1b6b0f346da4aed85be2ef425d84c115fe2bb2266cce70f2e0bbc2ab84df1c82133410c8ce70f2e155c37a884111da1ce472185df09ea1e4c05987991a861e44465879509ca1e3421a8e458756183c309834d1149350e42087390df61b4c2ab83d30c6611446a189669c87194432287910e2a1e62720c21919ce1e5c2d885b7093e1e4c27a85df0c5619443c883d31c7f11444f64e3d822a138c2684ce78432193c6734e3b85de0f5c6e183c793f20f1a71cc32f002e109c040840e9c6f03dc5944e35808e2ea443988069bb302f46ec4591892e164424a4e338a3e1e52717c0c71c5d38c620e8a109c5f02fc2074e2d810e08e2715c55b0f2938a627d8d649c4f00246a04e25818e37ea711c1ad058938860618028937b146c1b6859c88d716942cf836d0a3626f42354d879b0e387e098800a9c3b08745664bcf86b22f3a70dc27b037e07ca70cc04b000d385e1c484929c2b17844df8a109c2717845088849115d38462b18e0f81661e5a706c59f02c206c2705c48101be2af42d14d1f87e6347a704c51b0e4d381e4f788491ad1381637387350c51380e2f189bf142938060b782329bff0bbc2ad8a209bfb0cd41978087011e005c40b80069bf711640104df99ad237de4248be69beb156c6bf4df387da18c431687890f2e13dc1c28caf043608640058d869be30fb4318862d0f121e5c27b8caf14ba086c10c81a700162ccc01045f7879e0e4424f89670bee1b326f7c3cf0722127c17784db0bee1b3437a89670c3213322fbc8ed1122129c2fb83989bdb0bbc2908a209bd713dc1c283ed195e124c10d8219001631ac18f82c7111d37a61778de789b628826f2c391079e1c9a6f1c4f707da0c5a6f0c1bf0f0d377e1a0833892f307dc4bc48ad8f521e9445687729a0b1e243c382411a09377600884489bb71ea429187a49bb3009c0484bd183fe2f426ebc4db09b21f1a38dc7970f1a1c6c3c54dd5893e133426e8dd389b21e0a559cab30f9a10743eb4dd186b20cf41c54dcf84d61054205809d069611226e6c0cb150126ee2f78455137524b61ed80cd125a2e1a074c0e701d2027c00480749b97054c48e4dc9814a09c2339c3cd07221364177836f17da259a02bc1bb072201241e881fb10661a4434b88910ce61b4c1ce841700ad329e65388329b8f0be418e831f068a0ba26e2c009027d36ae3948a0712493596004813c9a9b064401048ad8a4622b25cdc4db173522ae27088aa89d3081c274412587ae0492622c51d18892f2e3178bca982707fc6b2498d8376263250bc6331b55159e0fd8a168acb171c60944458aca007c2b344418882004c2224d3b8b8e2e1202ec5c900b92e6e24f8d4c941717145cd46cb87aa1b2a445c5c711151a2e2df8a0a89d313a43454cd18c763342092c1fd024932162e48c84860318b41804c458c6a31125ffc3d117fd225e2e488969797179c5e54b4f8bd22d3a193c3271a7528a60de8a28974717245d14a0183ee2802498c3d71261082631b820899031724640498d83f6263214ac6370529) (q (ReplayFast.packedGroup 6 0xa2a7c4c7ed0fe212847844f8785de3aaa781c62f0f8217dc3f046179ef209ac00f801b0826102c57a830d1e060a14230864b0c2e0a6e14d849c9f0b17b42f487a69e07006c135830f08263d3457a830d0816112c0c98f7904e6135c7ad8f0316460a1427e8f6d0c562c0424e829b01be024400182e9002a33bc44587ab0fda1fc43ea87f30f0a1e640df8df187222792445c62d111637c27a6c0251e993e0e3f987bb0c7e1f9a591cb230f5617c43f84f81837e0e444554f03803613dc57a4b019e061fcc31987e692473c047ad86230e6e1cd450387251efa2c044914f7d9efa1fb27bfcb010bf93dae4d08f6b1e553df63f88c090fe52bd617382eb00062bd27bcc309068a0baa7b2c3450b45360e009801504d90c1618282c705cd0c3e1878e2f00423d947bb8f5f1b053dde25b8f709b073d941878d831c5e008476a822d0c2a288c205844b010e0a040c2818b032600141398f77131218ac7ba8efd9dfa1fcc31a87ba93133c0479384d71ef213e47be87ed0fe21fcc3cc86230a3a171c4c44f7d96023a3431187370e6a281c39284a70bfa3dee3da82450f253de6793888d0c463da439b8a071e593dde00285cb1eea3a7427f82db002e03e40ba4f7589ee168c1a282e49ecb0c3c7178021031623ec7b284b701e13dce3e487f10fe638ec3b74cb38f061f1c659876c9c77012471d4f659ebe006c6c18f65061a000476a8f4d07593d9600d800500020b9400980911da93d565808f650fd9360e18780051eaa360c25b8f7100420234063840d14460cbc0aa82e30a2613bc2b44f71831e3dbe0a780f09b073d54187800504e6135c174826b05ce0054697840b018e008447d814f050213f427b8c451b2a360a622c44b1eb63db477e87ed0fe21e143f98c450f753bf63168efc9edb3c9c7808f690c461cdc5038f6b894e2c047b2c7f10a3a1fca7a3cf011ed212b47b286e91e8e1fc27b4c77f0fd237047b3c9a317013d9625686e9110e02cc6e087ee9eb31f443d787cf0fa61de42aa8d7e9eab3d642798f549ec717842f687aa9ec3188c31085571e253d7e0c9818b0a253d5600282e904d6004c7aa4f5d8ca6168a7adcef10fda17143ea4f59800a0b8c009833f1eab3d547abc0c7017e10327aac0010122104a7a9c51110a6102a7a8ce8d17623d3e3d280b30f513d3604c80909e97135c27684f51e1e3c0c7a485c317621e743d387a30f520bbc6a189829e931e443cb878b1a863cf27a3c8871b813d16796862f0fc13d0e31787909e8327d43f84f3f837a24da445c7ef0f521fac3f987830a42090c4454a419b861bcc5204f3d8f2a370c3c54f3b80ea01dc04f80429e731ea43dc87970fca2e4c3b64f3787221f4a799c4a30fa13c4608a877c9df70e443cf430f861e3bde00f801d0515248e25385fb09e33bdc3e7430f803e0c3c63d8231124612dc2788efe92473c4463d822d0c2a0c3c002827309ae13dc27c82e5002a0cfc697840b0896116477d810f18ea3c9c79987c90fda1e143b782ef022a080446e89229e673ccc79acf01140e268479585bf09593bee27c801f1df53cce39b86230c523cc63178ba69e5f281c4d08f2b1e5b3c0474684ac9e571fa43e18f2985de260a793c5e10bd21fc2792c20d18e53c6e2ad87e89e230c3c00284f709da0b9a187c01f18f608c41878e5d896e306e27a8efe861f397463d822d0c2a021c118800104e6135c60d844b06c211646978f25061a0c3c27e82db075a005c78880f9111a3c6c58085e10c5a274c39b8a0709561fa43bf811513e93c9626b84ff1e1e3c8c74ec2131d393c3e3e48f0f0fe53c8e7808b010bc23c7431689d30e6e281c4d08e8d094e1fa4790cdc30f853c7e10981d49e3b2c043f787eb1e16156c2df8a209837397463d822d0c2a021c118801f003a0014000827309ae102c191832906660b9400b830d061e13f41d68f1101f200f42e58289111a306c78c8f1d1e3522363f687850f3206ec4464f1d9e022c042f0862d13a61cdc39a8a070dfe12ac58a87e89e371fbc3f987830fd61f942ad81150c5e396278ccf131e2a3c5e22887e69e2b02cc77c4f1388a21f92788c01f003a05d40db829f054a2bac6a0803c9cbb007c0028e5d09e612dc27a82e3067e3bea787c7f10fce350c6e14c7d8fde3c2c2ad8c7c9e1b27d43f74f0b85de1f1a77dc41304623bfa72ec00509ae0ba413582e7002a0d1418284fd1cba3bea784c7f30fe21fb43ea87e70a3a17142538f079232285a780c49f09461fa272ec459089634bc139841304623c140878d951e021fcc3f68785022a3972780cb011e0617843118737140e26842558f009e0b007c77f4f038c5a18bc3f24f018fd22e043bf4eff823603c277ec6310f713bee697844506d53be622887e09def107c3f04ef583aa076c108803e9de718ec31c87b29de316fc2e087ce9ddf3bb43b183d50f993bb61e683d10ecd3bae183834505c53ba604380a504713b9e1a785109dcb005c1978b269dc7144c2948abd1c5b34ac7164ee1818602f411d4edf831e0a22013c0bd004e014a76ec2ef07220bf435a87169db7004c00a826e8247080c0914c338ca630ca76cc3450696127276bc2630a7e184276acc7b1446104a769c42b0d6e183c29688bf01360294768cc7b0826288c1d84ecf8b4616740c0816109e206c25fccb27157a2fe2766c01710be) (ReplayFast.packedGroup 6 0xa2c06180b9194a01c46588bb11ea6170c7f94f538f2e3fbc3c54cb18f461dcc3c3879d0eba045422883d3196111ce0028fdd08e53416201851106d215a2681c3a51a052866682879888e7000c19a8f528547077425b829d0696105c13984d71fee112c06382a305a60b647c284ed09ea003c7d78459084e11e421284730042005c0c5818502ea3ff47f68269053228646a0862d1f513ff642f8284919f19144674ffb9ff61f9431a87b29ff718cc31b87b89ff3109c00b4ff7853a0a8c00182c91ea53fb67e48fc71fea3fb41e7879d185e1e2a7fac79f185e1e327f6c96b0d7e1b0c44387291fda37043d34ff38f923fbc3f94ff18f7a1f4c7f7c2ef0df13fb64ec8feb8f2e27843ca4fdf879e25aa16fc0a70152076a151c1dd096e0a74151842105be0ea42158285194a3d2a7edc0490eb93cf679e87969fb31fc43e48dc30fe50a8e0ee84b7053a0d2c5f942a185420a8c24d461781e2001a0eec1dd053a3f642018617018e0a2a7ecc1dd053a3f647ef83a91d0a0b447f5801d0036030c05f8fdb17323af27a8cbb11ea21eaa7f5cf5f0515243611f890c9fd3090c12087889d7b00a4003430f8f4a23243da41dd853a0c3c2108faf03b932460c98ebc83bb0a741878e8508560ea4210834b082e09cc26b8fe905a213dc27e8b0119220a14107885f15ce077407c800699233e846484fe9853a3f661a58bfb1fb20b927f3cfe70fce18dc3dd4fe78c6218bc3d94c9196462ec43d387a50f56148456e4c318c9e30c2486c7ab0fce1eec3f9890d0f091a967aa8b230c7a17ec42987290d4a281c25387a50f6a1fac648877e90a73d5442948db803a02fc5118414861f0a74135888f00060c3c46d8425082a3ebe0638fae91b70a741a582eb1fce112c5918f5b082e09cc26b84f71e023fa43f988db1ef93fa67808f5516463d6c1398add0c5a1ea43f58f37037e2e827f3c29d1fbf09ac4478fd980063d4e187841495bb3c042fd87290e46281c44384a71e361882429c8ed0e4a17ec7be430f813a02fc048429d861e0a7456e8f531ebe214c16c8e2f1fd23f82429cf5309e63f7c14e8fc510a53f0669581da9ea73d4c7178add1fbe3f047cc829d061e3f647f34fe99f32001a7f3cbfb10a53f963dc8c1f0f2d3f8e2f08c1f115d3f8641d80069fbf0c3c14e8add1076358c0034f53853a09ac7a9485390a614427edc4f70ad12b76717829d1ebe0c3c7ed8f5f15b93f760638fdb964a008256ecadd004124c67e2893105c53f6616880069faf102c2078bfb1e9a0c341d64fc19ebe0a7214dc651053524c600a8e4c8c2f064c288429d861e185c14e89310c2a095412b8017067e0b5c7c94931861e185c14e893105b23e4476a4931861e185c25b829d1f8224c413984d709da13d4279800f1f8a354c793828915d63f240108fcb082611642258b05151a2c047b08f8d1e1e1cdc35f85d30ba2268403a8fc31fab38ec7778cd69fa7268c6e04fcb90763ecc2054fc1803e062c0c28a231aa6104c003822d010e0b5c7e04f9980420d846a9429d850a3e64307829d0c293e664988f991f953f461f18f4a90e321c43e24fcb850a24c430b84b70516007c51184ed09ea104c7a68ca51f953f3e3f88b810f093f362ff841f0fa22ad43e94a198fde1ea43c187971e1606f4251855b03f228627e5cfc916463e027e4cfc90faa17243cc4fc98b8617043c64f819f0206ec61787a71df61dcc45587a89f031e5c3c387950f1a3e043b84ec9837a3b22699cd330ee53f1e3d58c2f0f313f1619f82c905c53f0e3f287e31f161df27e0c175002d3efe5c9876e9f7b00bc0144fbb9346260a7dccbc10e7d3ed677d879b0f3a1dcc092875c9c771f443de87631c761f4a7d8c7ad1b861ee2498c01d14463d5a30bc30f0c2e38bc7d88ed5011e08b404386151f66102c49882811bf63e7622584d708c2001c1b4835b05a20b5400b85cb18623c3c27f8f231e6b03fc78f49318c2e3ec41878ed5011e3ecc205844b045a185404382311c5e09cc1448cbd030a001c16882d5002e05d42e5893109fe03fc77e898892633c0479384d709f2168c085836d18ea3ed479a87c90f0a1dbc08a89309e6b3cd431887371f393ede2ad86289f6b3c043118f690e6e281c3498f35095a1eec3b785af18253ece16480069f63185c7178f9985163e647d883e3075a3d3476a4fb19c5e3ebe1458fad803e11827d5cbb11f433a347d04dff8a4237fa7d4c7f10f321dbc2ad85671f4f26943144937837a1a6c49b4fa585de2882011c023000d3e8e60287369f431fb42e387989f3f00cc0034f9d8c523e6e2ad87b69f33007c511840a9de7156c3f8463d9de61ee431e87e49f2f1f0c3f48e3b0ed13e563cb863b0f11084610881d69ed70c241a283868c2f09ac30b8f6b0c2a08b42094f8f872227ea7c6c88712aa188c2d9874f0bd2396c3e24f6b9ed609ac7ab827309ae3c9c7c68f8f0896008422c8b0112453e4e2098f91811e001a7c7c26b08153e3618786171ed63c9c7ad826b1eae3de413984d709ee13e41758021002a102c22c83690212112c2e585a303622bac4468f2f0e6e188c781c62f1e061f327c5c11510253dae30b826b04e6064c14081850826102c11686151ef2135c7b584f709fa31127b5cf5b08963e2c77e84d71e023c9c3118737140e3daa7c5c5cb0b45185e30b826b1eae))) (q (ReplayFast.packedGroup 6 0x3f1425b820f20220762848cb2309ea13b46c1908d211f3f247c0508da022076a845c8ad0f0d42263e387e50f2e0f4c65950878f8a3e2c3bb5085857a0b0410d80e49f071c242b9489396e61e743d587a30f3e224c3d4463d8c7a3e0a486c90d0f75420e3f9841f0fc942060ed81d5042a00fa83fca350ef137de6fb88c8a0fb17842ff507b919221244f750798aae27ba83bc5e10bfe3fa43c388a10f3528d608a8a34a0eb17fc7f487a30f0e28dc3cd50739fd2410c3c3507196463f6451dc5ff0bf628ec28f87a911921ee2837c5ed17ce40cc30f4f779f9e268c7bb49898f4626243d942098f4e1fc43f187b70f0208243b5506d8b320b0a835c3e51a7d41a63f887e319ae1f42833c6230ab6236a832c51f0ae541665a890590f4d418e3d48c2f0f2d41863d38c2f0f2938ce7198796a0bf1eac3d1841f0f3d417606280bd0819416e817861ea0b3262c3d44ecf9d9e144a4c0c98113de1eac82bc7150f45415601b8eae99a70ccc6695053828e412e0cf817482a3054482540af866602ba819c5570f7140368068f4c92633f1417189310a22145c8188013000240cc00e8568a0a32c2c205504fa09a116c806840ea09b0ccc22c840aa097144c6a686168607116c18142fd8f8a2dec17782fca093264c3b5504791561d62822c081002d224e1b782ef19ae224c17e5043848a1e6a563c09b158d41064208e3ca07f1f3472d87bc99eb029467a503da062008281dc6930d3d40e613a87b8a06f09d43d7503588b64092819c09102a20da42085015a0620cbc80c8513028e4052818c511031a145a817c55716a21ea2816c147205a001a708c7991c221e4a816c11701e140ae46687d4a01f03cc078500d803615a48064fd788160ccc1d68fd7201e40a600d8568a04f022c00350258822125405a8090a04703fc0ea502181661ee280fc1a3057940766ce8790a00f129c278429d853a3b5480383ac9bf7116c6fd501b84f21e6a80cc1510a25405e0a58516a01b0204045900d002d26063d98f631301405600b90138062001a808c40b200e104a807c40f0fea0094806cb99000d402e4b387c89bc306ec6f050098fc6236c481500781823d32800c9a30c512c4613d87aa95cf09ec5884a7980f22b9c53c80749fab0c3418484929eef1eac3f8855b100d2c463d28b110f4d08c611887a4993f2fec172834b08152b763d582770f7526262ad89ee91b71e9c13b87b68b2f10ac447446f8842223a14ec40b1fae0074511423184ea1ed20eec30f0bfe285451d405b89ae09cc14e834b03ba11bc00182c9058e29c446d8597096e0b4c16c84ed09ea1114007898900222b7401082891526092457584491e4e3f2422c8651082a0dac118836d090a122c0ba8197053e350464f8c690c5a1f543e487850f321dbc0fc83cf0ace012402d4c698f8e3cdc634876c993f2f2431089a3193d2f262ab8bc8993f188439c870d0aee1f1c4dc87ee9793156c3f74add801e105c1398281200208f41168d2b04aa10547e48ae11e4e3bf42e885d3089611e402980771ee62f242ff4989801e000c20b82731046005c7938087014e028c21384151f822c042258fc90c461cdc39a86c313421c947e18fcf1fd628dc4c48053193e3f524c4c73b0dca1ebc7f286df935a1eb22cbc1dd08de29c446d82c705920014001829d0696105c36f8421085a0ea42158e8505a2165c1c7898900420a2412484451f3a0daa4c4cf2716023d5413984d709fe262407f8fa115ba3c3a4c4c28104e63f048008989045a112c20a459783ba11bc14e86df1d0a0ea42108a7111b6001427c8f77051209242cb810b1f5f083c0eb4597853a1b7c74281dd08de29c446d82c9058e10847bb8289049210ac216800500063e742cb4f778b963eba36fc1dd08de29c446d82c705920a741a582eb1ef213dc27e84d70dbe0044222841704e63db47ad84491eee3bf41408021200b11641b54f779e4e3d547808add10a61bd47e74f6d84aa172c30846df84e6208c00b8f5b010e109c20a8b0108963db2237c1dd053a0d2c801846f1eee12dc36f8bf29eef11bc14e834b2006077417486df994a3a12237c29d0696400c0ee841704e6135c80284b709ea13cc5f98421075210ac74288db1f823c9c5808f770512092423784071e9208e40a48f61000e1cdc39d80290d26268437280471f8606ec0f681f90eee1e0c22889aa88df135c13984f50856174c2e58e85051209242108b011e4e13cc1c7841705ea3c3c7a485c3200e112c20282390292058400382c50052032c0238f611f1a1cdc39186df0d2626847e181bb08de07cc5bd811513c21e0a803c4451fe53dde0ee829d0696401425b8bf308423dda802c29d0696400c0ee841709ae0ba41728421075210ac27e90051a56174c0eb500596023d541398fa11e4e2b74446500389da13dc1725001831606140ba4fff8a3e1ee22cbc415046208b40ba85990b2d29c616485171ebe1ff41188415018e29c27fec4a7106a23b439587090ae61fcc50a87ee9fef053428b45978b2e05d464885871fe70dac0104fed88a21f8a7eec28911b7031c46d4f77803e006c7bb84610d52001a7d7c01f1ed63242681c7990ace1dba652cf5f029a144c28b8473866615a2151c0c30041077614e834b04e6077425b82a31ebe11cc68184ed09ea13cc5f9800f08420ea42158b01050a) (q (ReplayFast.packedGroup 6 0x185e1238f24860b0c1444784f311e501ae0ed806b03a90c1601e805b1d96354c6ca84d70c2e0ba41738f79060a3d6c009801509ee13f484680071a5e425c11e82471e023d547ad863d1f06129c41a88ed0e561c2438287850fe61fc43dd855314a1425e11980ed21011c163828605211f1d3c20f87d09f0718f47808f551eb61fb43f5877f0f6a1fa427885e30aa606644298f82a11b354c6ca8e61000e34bc7808f27088a4014010814f046608f412381b91dfa2f240ca8111099e384437a87251efd1ffe6c087ff0e09422e0108d671652060c2d150898ef21ebc6fa87d09cc3023422d840c8c2f00f402d8ecb1aa612dc27684f509e62fcc0099081047a2bac6a98d95209e3bf4209822f0c2e421c13c8e610b821eba843cbc91e4e3fc431085c10e6e26847ec4617a10e044430b508789ae2f247938efd1ede414c4fe8e751cc22ad439488139342204a829c737134225ea7b7c7b70f8a1e0417781fd1fa1359e7b78020987f091c61f8d66a09f34bc0034fd78a2240c42b44ecb867e09ac69584b7046608d47e0808f0fea05247d9403d91ba00f42cb9014987308c47b446a59762418483187a50ee61e1c3cd85551d9500f635288dd187200f222fc01f08bd30e627b8bfb1872400a6b9c1bf1ae508267f382091e4726042ad9008807b1a9446e803d17f60b9461cc34b18713c567878f1d1e2a3c8a61cc5d106051bb639b85bf0dd90c0e80883ac807b13f401e88dd06063e8461c43038d4a0c0c1d48f4791163a12708c7ed0fe61e143dd88ad8aae35fa445c5d3143205bc0eb4303861a1a941d68303213108267bb87370e7a281c4d086611a6608246c0902486071a9416d830d075a00ec00b8033007a23747eb800716162e6201ec6a507c6305446e846f007a13dc181403d8d4a0f8c60a88dd08de00f4181cbfb202100f635283e3182a2374237805b09ae0c2427e82db209e414c32883031faa1274225845901be03840108017007a067c00081191ec63d1c4568445111522b67a38de1028e06542a88e11115a1fb4588849f0c5234ec39a48ad8c5a22b43f587830eda127c0fc827b106634ec348505391ba1a941f18c1508de426446e84fd209e3d8c77e86a505b60f8c2378fd708962c3c80687370d26425c845504f8d4a0b6c1f18c1500b600ec00b904f041e217c32882bd02d20752827c6a507c6305401d88dd08de34fc1848f518b96218261ccb011ea11a9635288dd05ce13f427b826b111e424c61c503584861b1a7a3cde1201a3fbc8454c399ec63d6c7c0488b91162c447d446a591ba0b9c27e84f705d2223c26b8c3904d61a941078b011e8e40440eb502584f63da27a3cf631eb608f48498f551eee2f242fe8ed38e521c8c4d08887100e34ca352c0151b062c047ad908d021203b428b8f011eee3d1c352827b20bd30e646e82e709fa13dc18682e9002609ac7bc888f00b63b4c27e820f0ca23f548088413187200045894ed3911e09ac17480150026360c0dc908d021203b407580010a2e40d4812844508b2065401048dd91ba413c2e58ed2a09f237427988f3202b172c3074fc39792201c498c73705fb1ac44d08fc305fa260c78589a105de421a46ec4f309ea13b425b84d7126223741d48421143225d24e7c9cf13c140366f087ab0fe61e143cc8b11022a155c40381f9134d3fbe73787970ee21d6c08a8557040209ec4d3880692eb2c044ba87ab0f921fcc5888fef176125d64ba879d0ee61e8c3d482ef1a8604542ab84d292eb39bc4ba878b07a61e427e8c2790ded2c7e5918b011e1e2f244c087370e6a1ce439e869313421c9438686611f8634cc51d820904f616bc58f4a198ba6076246ec93105c213cc27a84ed096e135c8478a1911ba3f4484c83ac99a318b47b948dd91ba0f2c1f583e319622c045d885a90b5a25d43f387c91c7e1fca4bacbb10b5a16a4737878b0f2e38fc3c848dd9bc2334c1c483ad201a103c22588dd0c562c0424e80e1196618b43e487850f3225d43b74cb38f8e1e5c3b683d71965263e4d7877091bb334c806840f0896003c46e8461017603144c7821b00ed263e6589089176216a42d68cd10fce263c3e44cd199622ec42d685a92112170c3c58791131f0f4c4f648dd99a64034207844b07121944827849d01be038400b8021202a414c2a8823d19a21eac3e487850f322c443b782ef131e07e446e4cd19bc2178430f87370d0e33442e18e6f038e07e43b94cd18f1630143ad4975822a07e402483d712e92866847893105c213cc27a84ed096e135c77e8a1916463ddc6688e6f1fd21e5c5a2c771168a1e2284cd0111daa288c848c01d1e993f462798fd099a31dcc3d487870f361e9c2ab8cd094333bf484883eb07c632c4486ca19121a170c5d850979cde42563b88a350f11424666983ad201a103c1c4800f0b96174c8488a1908c202ec0628077196239bc486509199a6413c24e809f01c600b40a8c151000d423e49882e1096e423c107885f03a935ce1008d72a11f24c4276908f21262f6c8485093a062334c4e2508f896e13b4279893105c2423c511801d21212c7e4198b1ea1233b547a685d10759423e19983890ba2172c2e983ad1a7e075401d900d04da218420781651616144a498c4f309da12dc5f988f31262423a02ec05d04862fc2847cb2309e63f1447984f509da12dc848908f09e6) (ReplayFast.packedGroup 6 0x1ffc3d24ac5958e2c4a35ac6b50c82183a35ac6b51cba3f9c27c84ed021e001427b8ac505d600540848aeb1cba1ad426b8f5b08963c0c4464e5d89da13dc56282eb002a043c1648bdb0d6a41a427c8461003e172c72e50698d6a13dc276810f0592054456284f9000a0bac00a810909ae2bac793844b111a2dcc7ad8f011e5e1cdc30f8f1b095a1bc444f855b20d12b1608782c90826021c16a801717b6054435a805b158a3f9c27c84f709da112c26b8461214a34ac2e5823302c237ca852cf27111a428679787371bdb187c2ad8dec958b005c3278e95035a174c15e46b58c9a183c08786b51589427e1f1829c9ad71fc43e48add0ab640044dc4ac58592116c27b84ed158a2bd657a8412958b0f8c18149bf940e251a35ac10f0592116c22c80212062016c27c84f709da112c00284d70826021c6b58ac5137e0bac00a81090d6a3d6c7808dff212f1fc43e490970fa937fe31887b50f5e17dc3d646b589023c9c326844b034e038457585a30aa23d6c780888d1e5e1cdc31486b50b7642842568dff0dd2255484f90a3879e0f443b050a18f8634743b446b59eb63c0435a90a1095a1ba435583911bff37fc3e850a18f861f3c1ee87688d6b3d6c780909d095a1ba437886ab0d6a21c41c88dfea13b1f0c7c387ce937f19344df800505aa005c84d81a101c641ac085888d02ea18c411e87b50f6e1dd43c4852103f206ec39950899bde1eb26b5c10f08b61164010864d0592104c04389bf00b640c479384ed1e0213e427b844b09ae2b142408d6b1eb64274119823d1ed2422485083cf0f8a1ffc3e450a187220e7c35f888712aa1aac311909f83ca2e5a84ecf5b1e4e3c0432681a70b46154430f8737140e26842568f2a9ad73c9c32682d5002e06840a285a30aa2426c071906b111a3cbc6b5509b9d2a08ca562c2c90826021c22d8459004219342768ac51ef2174424e4ac58c9a13e400283e305aa127400b81190b32161456245958b2a125284bc55b1f1d4236443906692e725cc3b15067a0ce187a7c7c2ef079e3e3a4cfc245133d422e124903ca097188c6f6898b1ce940f60a2904a9bff1f546ff87bc9ecb0e444b34129828a04a40ba4e5d804206c46f949bf830226fa6f9c35b06d2168a6f6c8af0f6d26fe0a2818d1eca005a0a8cbdb19a640f2087c03d02a218ac307810f1076102c743833f20062c044df8fd51f96288c5fd8149003e39724dfc03d067e400c02d8efd000e0924539410f807a0544315860f212e2e44209808717b6354c225830500b6135c7938007021e3bf4580844508b200840a782331d2a26fc7d08f551e0237b427f82db111a37cc31687eb1e6e3d160dd8ba09bdb068c7cb49bf89ea13cc170800f0ba2174c021802700ea3344659410f807a0c140a8862b0c1e425c5c88d53000e104c0438bdb00b6135c27684f9200600541a2810f1bda08cc4df82709bdb053c0108459111a3d143748869183718bc498c7e31e2225ea0a8c03d02a224c46f6840b081e3f2c7438a23045e05bc00f8c1b193e13f477f4deda02a37b27f0c7c30fd63cac6a187e09e0b1f143f187ef1792350c4a04ded807a24c40a88b910826016c182823d1fc208bc5ed844b09ae37b478290539f423df67938f011792187c39b8735140e1c947bf8f7c9e0b3c9c225823d09ae12dc27a84f30b9603c477f85d30222007c0c184611e1a3c1478485c31d1e3a5416182e101c238ec7a08ab5211a1c8a7a0c98d0ed53c267938f409e0b27d43ca4e8f9e4e3c345e489d320a63dba6f6c151007a0c144988fe11722104c117808717b613b427c9003002a0d14138810f137f3c144df4a778a421d4a4dfc64f211524c60a8803d060a016c30a89311f963a3c74349319722104c0438bdb0896135c7938ded1fc208cc0a4814f002e008422c89311f423d5478a8f0105b63c244df85fb09e229dc25686e9211b221c4e94931802e3c9c26b84f509e60b845b98bc91262187a7f0cb911f2537b622584d709da13dc27c888d1f423f843c9878b0f2a38ac6f64fe19e4e3e847978fe10e6e29d43c04fe19e023cbc39b861f0ab61f14177886a82a300f47f0908d1076102c2078815011a05bc1998150a11b3f8401e805b211a425c12b8255002e0cfc7c950979fc2016c01e908d1f26425c02d803d060a0cfc204826b17f63a5418683ad014a313a84bc05b007a0c1427990831f8a0cfc204823b1d2a05342e88c4f014a30f27f0c03d00b629cc7f0805b007a29cc7c984090469423669784090dd9420e209822f0a2d3e5e08b81949f072f2430f4e878816103c19f8e869eeb09e43db4f2583f201244744a83931615545414ecb829203c24dfcbc9137d26c67e48fd9136240aa71fc1bb11552cae3e287ef1c7e1f8a094c129032929de84187d294d7091455a46ed82aa08ea182c03d00b60c14376834b07523a14382cd2b14ee3f02376c5d1060a0eb40198007007a0c146ca87051e4a34fc02d83ad1d96327c2258bfb1a5e1bb401d8b2b05ca00545ed8461003e0da45354f698f6a09e47b44a6b89f2172c2e98f7514d606c2376cf271e02135c7aa8b011792187c7b986ed1ea33e5c3f54ecb806600ec7654f25860a0f8c60a80330076016c835803d0e0a3b2c5fd82e5193e2f6c1a28459000e00840a78233048e3d42765c2db1a56005c74780068e0b12dc17085d31a59))))) (q (q (q (ReplayFast.packedGroup 6 0x3c743458fe09027043c1a5830508420824781842b1d0a0ea420b805b09ae1c147d08f0d1e023c9c42987351e323e0a182c10f08420824781842b1d0a10b4094834b082e016c26b84b709ea13cc16c838f007a0c1470184451e4e31340478407011a0bd47878f4913020dac2e18007214e05146b38233022208f474785ff17923c4c39488131edd260622282f51fe50826094810f069613b4801800309ee13e40078bfb084210ac74283a9085a0e9420b805b09ae10544c08f27142a3764048801d003602d47b5856b00e230c41044a159efa3f9c3828f69111a3cbc852872908a228543f14f7d8c9e06b474a82c1057a086c533498189da13dc5fd8129082a043c1a584f9200610842158e850752105c02d87fd102240c47fb85510ac2161c0b28163004202d457a81db13013c5624f894093033f9c7d090690bc241d442489809e1b3a14701cff7080e313250cc5210f6904a6087834b1c063974094805b1e063c3417582e909fa2862786c129021e0d2c7018e5d1e06016c25b84f514322fca781cb010b063fea50cc0050c56100c212842708b211e46fd8efd002e3f5c2228a189cbb13b427b82ea9c07043c210842b1d0a04a4315840300b63f9c580845f035a37cc7b58461186202ec2b582c11ad7059428b4c458fa61e5c2e4906296271e0c08a8f0c93731fcc2df87ea846f3a5411b43c793720bbc1e344778f8a1f8c64387d085fb1e743d18c870f3d04a6094810f080a0d2c02d82fd10461094215845f08ee0bac27e8d05189a160c52bc6a50b962192352c6a51167289c3c685c50f25160e32288b288ef043c17e842508be10ac094844b09ae13d42798d0516e62f2423b8f850c3e1cdc4d08fc31a6511de08782fd1046101402d8c4c85fb04a4087844b069611dc52b845f0b060ba417584fd1a0a0bf257ac2c10bb20aea2c1ca57021e3a142c182d108ee04a4225841709ae2c2c57a8f011e1e3c145e48e031fc1160e087840500b6160a57ac10f08061ff428a814d0079295e23b8129021e100c225841709ae10846fd8f5b20623c047938f8310a61cd223bc129021e100c225834b09ea13cc23b8b0b0a22295c17e82e294af043c202805b05b23a142c1cc4d007911de27984f50252043c201844b0696105c02d84d70842109c22c845b08ee11e417180171fae00840028f27088a3e0c39b873513421c947ec8583143241c484385c1206e34ca50cc19f058204640b281948b0713d48564129821e13b41a584f705d610842158e850752400c00284f9080a112c02d84d708be04a4691815f111635ac0858fa1176206b40ba9069047a3972094c10f09da0d2c27b82eb084210ac74283a9074a13e400790030806112c02d84d70ffa204405785830aa2161c0a6816502c6118406280bb00e20b0450c812892471e743bb8a350f5904a67d08bb113021e747d1875c821f043c16490150252102a35acb730f561f243f387d505de11440df8eaa844b0fac69f422387c61652094c1290d6a043c164815100b6088c00f801b044a118214ec03f1449089611282230592000c52b8f7915ea13f449184d708260a746224af580362bd2542cf012161295e11182c9000a000c16982d714ad248e4918efc94af007c1c484f5124611142098b13002205740dc81190329248e14e84129127083c0ea429d8ca22c4c56280970bba1272112c2230036007c23082d9213d088e591844b09ae37ec580829d150a3e247ad82fd09fa2dcc7808bc91f063c747be88931e0a248c39a8223044a1bfc52b909c950b13d417ecb0105f90a7616c85d1053904a635a812916022a12274c7c90faa1e143f687e709d21dba666cfb10f6d2a165428129021e0b245ed86b502a2016c7d682c90826021c225800509ae3c0c78a8f5b1f3a13f41758f7d002a33327cec44b0592104c0438f031e2a135c6224f1589ea0bf2781c4d705b20b4416a80171e2a13fc6958f3499a342a400290b2950b04a408782c917b61ad40a8805b19a23eb4225800509ae0bf427e84f505d63c5400a824715090bf679384d71f061cdc39a8a0713421c947e782fd1eaa3d6c780900714210bf626b82d316e60bf2668c129021e0b24209808717b60544002800305b20b5474a8f9c8253043c1648413010e2f6c35a844b02a2016c22c8021025218ac77e8f0314da42d427e821903460b0c15e847d01c208f42668cd1215d42d677e90a9000a18ac53690b38216429c16784fea15f1f4c4c6876c94db091c107903c8253043c1648bdb08b200840a8805b1e4e104c04386b50896135c5368129215e13f427a8f551eb63c047c187372163281c4d084a71e5542be1648bdb08b20084209808709ae42b4622cc451ed238440598e74a15b001416b84450232005c829c145032a30fe0b582328253135c16c82d105aa005c27f819d088a04a411e8d2b20a529b622584d70ca23c0c8548f5b187e08640d18a6d1ef930fe7818c3ea07b08cc0c082bc987f42a40028003207a091c61f823302c6042281ed0a91eb6112c002810b207942ae3e287810f2a1f441c890a30d1140f685484d709fe3df4167823d207942a625b82d7214f3a5481ed03d002d3c0e16a909b028a005a35ac10f05921ad427b84ed00063c0c2e8810f0592054435a84ed053941a65d887aa9ad72c8c6b58f2f0e6e419a781c2eb00262c4c2094e5d8f4e) (q (ReplayFast.packedGroup 6 0xbbc893ca35108638f2892c0b50041448e05a8f4ca2431e7c4098b34a23f204c4b9511d99ee130a5e9cabd0cc9089e12085e70e4a1a746b482270a362f4a870c5f121c1446e0df86e6a22f445c3e15119a11e1fc288bcf650f9d44563de878b07224382889c79d1df6259a733cf150f79295e59181dd20be13c484785211ad21ebc73387b2876f3fa41db4151866a0542302c01114ad15ce30285fd0bce417a2acc7b311921e8a0bcc8410e1a15646c281790ae544460a690fb221f2044003510d8856184c307825318ce0d341a1910ba0220ec2884c80b0862441e4108612a20b0e445ad5103875a43fc1d5510197b20eb287fcbd91da943f66e8838b06ba144287dc14d1abd43e6411860703520af20bec51d0bd205f47c14a69831229a25adc5ed16b62d062f68b409ccb00dc60a419d8a6a1b740ce8e650a2e0d8c2b4469f8bda09dc11f81bd0d3d2b2e0438acb1c5943de105825d2046208a4c4c451131143d6194832b05f1391e7238d14a1e73a141d550f181661f9209ac117026941e63f987bb20f21eaa877c09f0142075a876c42306fe124a875c7d301661f521f4c3e91a7d43a629490bea1cf042407690baa1cb191c4c35019a032008400381531abd43062c690c11221228e0dd81f91702228c37a50e3831608d2870c1bd0d55437e19490df06a1382e0d385631c15437e2bd836a913322644a250dd8dfa436e34c81f0a1b305141194cbf837e32fa768c42b12a235e43078911143a026c7684e9988fa038474c50d79d2a0a0416050d58f8a29d62f48a74a1a71e8c0de8790a1a311443e050cf8f0e2f9c3c450cd9d2a3a22865c1af0416194c42f82bca14b0e0c85250b58a5642d2864c34d0a99431e1279022a033199480c80209d73001475c50198ac64062862c0f3029605d2861c853102943060508498a17f0cbc69750bd814e005a710ca251c42008285dce2d065e145a85cc3350cca26c402d50b7810e1052716ce2d002d427e1c1909ea16b093c0d5814d01fe05d2859cc670c2542c66978a73065e3a52856ce85102942a66958e88a14f319c30a50a58a5200f484f41138226157c6c2509f8a520cbc843c42306a141c60b18d969b0323b46c05069816a418e04b80e29d5b005475650538ab61e9a80ac0330761401e803810510462f52803c16f0a5a03f4633832f1c99400e41186149fff201c3d44ffd88b6103a7fcc7030e712e765ce8f3e9fe70cd46688d631fdb105404e8c768fef0fa43fb4467896a119a7f5c51b0d3d33767ce8e8517ed295e01d8a568d3f1a7c39b82270c42050466e4fc3884241aa259c4b30079392e7d88e4b0bc21eec2ab8e549f63188c30f85571ce93eb61248ea89f471cdc39a89a10e4a3f6466688051e793e76742840e9f1b0bbc4b384d10722204a7c4c3391aa53df616680069edf1ef420f87c09edb0bbc3e44e0382de32947018bd49ed709544114f0d822a2e040dd884319293b4e4438f8d1b823fb272ec23b032a21126eecd95020a208a6eccd2b0469334619a82cd0a220d9c7eb4c179a5e055407883330a2606442b44a999102188252bce85076128ee207840b010e0cac00b4a25811e20ec6268235082a3a1442980a906821122401c803000d27ee1248a871d950c4624c8311092d08361068ecc9363158c0a9851291bb3d7c54c485388463fe2332c3330ac214420cdc66503351c260b78e848d63156c4fd44b786620082186c0151bb9057e11a823903160562094c16f04e1043e1078a2480b700840468414807b016c2c18129007a043c1a5815f05d60ba427e8e5d04d61054212843100063c0c1868091003a3f5c52b430d821e016c7b6882280b7016c01e810f0696057c17584fd1cba3d6c1748003061a3de41358129082e135c6e78415084e024400e80b51fae126c7c2862b0ca23ddc5e48ed303b9016e01e810f0696057c17584fd1cba3d6c1748f7904d6305c094841700b6135c6e78415084e023400b8ff7088a0dac0108145096e19445368cd0896f11147aa8f271e023bf44298bc90dea1c242678111032a065c7fe85730fd5057e08789b1084a00f435888dd05a604a421882c9082a37645b9834b1cba160c27a80030122006c0db8005016a007441184b71e063f5c0af817518ce010c00784d70ba201c47e18cb09363043c1a58129007a1ac446e82c905a6397427a8003082e016c26b8415013a024400b8449003a02d47eb89b10ca239b42ee82bf02d60b0a4d8cf851dfa3ddc4d88a3b210e1704634c27b0f3d26c65e487290e4626844438ccd13de34ca438c5d10b9639b2035cc6700d51ac627684b7007a04a4087834b00b613d42798bf31f8a000c1638415013a023400b8ff71e321ac412a85cb0d6d1ac604e80030086111400b800f082e135c22480271f923c3474a90a700420dac1b68485091601c457a8c69032e26c431686b1179215da358c70b0e121ac439289e10f8a1f441e788709e3334ac8404f0d888a001408c800300863c341b5905300413c367e4800f082e121424580711e1a26c63ea90a313613c3677e8f2713023a3e39487231342221c6668a15979207824c0c5ff0bf63fac34582451ffd204e08a87788d171e5445087b6860b0df4802420981fe076201ec129021e0c1421082091e0610ac216841709ae204c01e800305920b4420a8091003a3f5c7808f271e1e) (ReplayFast.packedGroup 6 0x102c16a854f075239a2104c4fd042607743028c390412001c07a8e9d0ba20eac2148e8510be349c816901708e609b2104d015006608247424c3992fe44fc17b47f7956a077427f83e709ae45c42a2803d0c0a45bc3fb83ab160210a47428c39041e217c2e581d502d20af416280b901c930e661c8bc91c2202cc7b3517183ba13fc8b8803d05b6153c0b885d31a4d45c60ee84ff07ce45bc3fb83ab075e002c2148e850066174c8b881d51a4e059487e8cd10a2e0c6419982f8a2e305c407c8cd1000d45be210916987c60eaa812c7e30f82128c8124a418fa229043de516785de0e4482bc1150779312e3be8c4b0f6534ee69d879e948329043e64f678fde1e0c7b38ffe9fe3217c87782be956b459c62e84f30966077455a8f6f1e1d2ad68b38c5d09e612cc0ee84d7156a3dbe27985d30b9617447568853081630462498359067a0e2255acb2316022dcc8b48bc91fe245ac251851f1ede415c31684a31b861bd442087250dfe1ce455a8c110a0d45b628f8752a2d73c142db8b2aa2d32dcc79b8f1318f9459e62e81dd08cd447677d87730eba0bbc08a89ff1fe727e42694ff18b8231a47f8446789ea13cc00784b30ba617447f98ead08ce130c07e8e4d06660cbc88e80170036001c877802f010a35048b1c05100513dbe8688f6f1c2944762b4911ca1bb268436787cd08a2301a86dc7a91e6e1f1c785876d0bce27fc89786cca1130cbc211840a9ae702cc6b94c5d98ba1d5a65ac783225e32d27a3ca070cb135ce3c1912f0f721a4451a4d3b8fa61de462587ae98bb077453cc751146702cc3aa49738bda2e843888fea83bb07743ab4223807208541f58a7883bb13dc0ee822309f213b451987c30f4a1dfc3f0862f05de3eac4b9876904f635ca519c1dd044628cc5dbc62f0e9d28ce27b81dd044613e42768a330eee1f043ce8fab12e61d8413d8115009208041da89a503e128ce519874494af34ec37a4a3383ba088c27c84ed1f5625cc1778a330eb21df41eb8451076a21cc5964a3385de127c519827b022a38f4024820121b928ce1778a570ecd25ce01c83eb1e8e34fa0eecf6309da13dc7ad8a3303ba18c44b987b521121eba4b9c4ed12e61f3c3d28391176d01760de805c976f13dc27687c305de13e43bf906d04f604541de876892e713dc4b9879f1bde1e724b9c49f09f213dc83684d1a2ce127c1778def0ef2204c3b181bf1c7a0804421897283bb13b40ee8750877b27fc024820121b61b520eec4ed1eb6127c27b84f909ae07743b9879f1df61e7408a82ef079e134462e86f483bb13b427c81dd146613dc7b18f5b176e127c26b83bd0f7a248c1c8911b0d210ef624f8f5b1ec645441e783bca22b1b4c38b4bb78e8a127c27b90a509f2135c8b29163222a1e2c3418bb6a2c73784836849f09f2135c8b18f25184b0e446124f258ef2204c3c68f250ec541b632684f709f2003c10d80e107e201dc24d8d41018641b28b2c49f0c9a003c107885f229a45948b3c7610eee1ef40248391037e04546318e1aa2cb0ef48b1c3cf07ae1d8a8a6c0e107e201dc6a080c3057d0ef624f82ef229a30741c88c691c7a1bf442086990e720ef45a8514d893e22748a68778a2c31ed477c8df6a2bf1eb47b790d11bed3e367c6912384ee254e17789529f1b1ebc20f915c946713dc5198fbb1ec63e327ddc79f0f3a1e8c82f915c9f1b13dc3a4912309f213b47ad849f204a13dc5b984d71f761b347c6512389da3d6c7bb86f4a04b1df43e682ef072245327c6c4511f193eee2768f5b1eef23b44a34a57876a268c71e458b97621d120eed0250c5613e426b8f77204a162c01e864d0c9e175c31584ed09ee135c52b83ab082e2c8c7dd85bf03ba1c8c4438f229f771f0c17787e91f76457a812d0250ead36064a08d810de940963a984f70e92135c27684f9224640942ad8d810dea3c5282bc94110821ce482b50258f4a1f84317902494af13b47f38f5b14ae26fc394515f8fd208c46e0515d88a21c62891d12308420f8c24983ab0b1a00f26a5cf5b0faa1ebc3cf87d10f9e455c6a5512389da13e427b84d715cd352e29086311c0d088e21088a907c6088c89183ac95cf3d6c7808b2319aa45746a58b1112821bd44768ae699ab3c045918f5b22ba352c4a0915f0dea1eac66a87d49a971ddc3e287bd0f3a0e446a58b80a2bf250437a86fd10821a6439c86210c520ef41c88def0dce06fc3d243bd8f3e204c0df81f3077a19a28aed15722b2414c2ad839105de45343c0515b9e02353c4a051598ab61f128abc55b0fa1454e34989a122a545563d587c90f0a44a43dd51539282248a8a8c7af0f7a44a43bc514f8a8210bc307514d837e452e22a8e3c9cc7102c7318414a29308040f751478d2620ca870c78109461de43c08771072243828a2c7b9146a1e0a8a1c7b7146a1e028a0c8330ed544fe00e80030662024420a513d97aa103c515c16f145544ee13a8832a273429c1978510a26f127c3c94937926e1c8a7bec36706c63df289ac853081d38e64298e3908153fb66b1830d1fd944ce0b188109fdb0cd46b18fed1d71447688e8512962b128c58a5131866625da40ec33315e109b640e816504d9376e05c80c300ed0c3e18785fb0bfe376c29182410f7133560df8cd4a25f3cdc88d4ee7865e3b9a764c5e71d9144b61a7840aa2571f544ca8798a253))) (q (ReplayFast.packedGroup 6 0x3ce4573887d1df24272087c05d0622365c224834f06820d1c20a859d0b4e061c2b5801d1e9a0244000810e8623017418881af04324304892c0a901460b12860cabd08920c6e1a385a6862301741888de1082e0c6c79c81f5043613a43f387cd0f461e443b38243174513a66f08ecd0eae13a477d8787112e1d7279ccde10bbe0fcc79c87e70f9a1e8c3c8877d0ece090c0fc8ba29e73378476690c11df61dcc3c38f390eb943067d5862f0ead3b363ea879f09d318bc7d5431b86220174007831b043632c47d584e91e861e62274ccb11f5637845db84e886370c342ef83f5063611245e98ee50682158c20a8e63224a2a34037431b81b602a405382bf058a01bc77b81a705450c4602e830d041e177c6e7831107e6002c6cb8abd08922f4c75c838105f20c6a6cbc25b1c850c461e5820f061a105c1fa8ecd002614a41a08ee71c9a145c2a880011b2e420411e8f5b062243043a750e590fa1f0c869c4e30efd43061c8896b0d7e221c4aa871520173c5c80543118faa1e7c3e6862f129d017602e8311120210ac2eb83ad081e0eac04c803d101642626f2c78d0f2637943c54fd197461d9a7d2c7af0eea1ecc3af83911e7307e444b4dab8f061ea43f587970f7236ac8a24cb58f1218fc3c84a518f261dc45288788931310bc4118c6702e21842188c05d062226243218425130e183c45f8c038136103a4c4c05d06221ade46784ed1ff613d427984d70d6e31145b9855713121dcc3ce87a30f360bbc228836f0332300c383857693132dcc5d889890df316b42f689ed05de114437c82770f6526263de85c90f151ade2e584108acb2f247c28ffb22d6128c8a987371312412a208c6b7229e319a188c05d196a15943218425130e183c86081731e0e290c133854901360284208849906660c441c44f07930e10944528847081537c63e98e751e712d2e1628ef7017223ea2b2ccb500ba135c2b284fd09f237844568b73161a1e943e187cf0fc217b413d863322f92c365a58fd0915b1ea43e987eb0bda127c2e291808acb32d402e8b0d09ee43946f885651c8222b25c9c7b50f4a1e4c3e787e10ed209dc5c946ad893e43dc5b985571cce1d3c7d28f0706de1ab27d2c6730f152d2e87b856d0b0619145a5851b1e922f247338fa521a318cc3a74fa5893e3e94783c79d21a24412733c7bd0f9a350c7334df18f4a1e4c5138c2e8b1715b487b85651c823fec2c54565a1ee3fd47c28df10c6615926f8d0d30efa1e446f887e28acb07745d890610ee61e8c7838564a3031f1c3f283d91e263c2c75550e5996a017458684f70f521f4c3f587970f063cdc2f685c5093e06f435586e90d0625144ef851b0b061ee2586c05d09fe190458690e5084a43043074b0d80ba13fc3208cb509ae27a4324880d0c33105c30c480d8f4a1e4c3da87e1144e18dc586461996e643dc8c091830c321f0431b87ac8c33127c4b5871905de1afc30c880ca3071f3431b87aea30343dc5d8879f0f3a45743d150f78b8e17143c64cb580ba135c8969181196a13f47f0c97516e243dc7f0518180ba25d426b87a90fa61fac65a85c5093e13f48c087c6a25b190c21289870c1e319c1a1912c9fc33f847e8cffb1fa143de32290f712352dc68c18e470c56190c5b98fd10f4a1f0c77c87cf0bda2dc27e8c557230a1e747e887a2a30b155c4038737140e268473385c510fd460e4ba87a90fa61fac3e385c5093e46064ba81bf0bda1f4c8978f370d9a0f3c7ca8f6517923c4c3218e46a2ff30ac39b517d8722254a339c4510ce545ee2e2889c9fa3350c78a4cb580ba25d426b84ff1fa232d48bc917b115b3fec456517b8c860fb44c390ed18cd45e64ba864522ef083c74f4cb59e023e143d487d30fd62f242e28cb4a2eb1f445d487e2a2e71e943b987a30f4e1e6c22881990a3a2a0a7e8c05d12ea391c720862b0c861d54456cfd10f4a1dcc456879a9fa345c426b8e591fa245cc3bc85c50efd45ce456911ca2e31f843be88ad0f653f4627f84d71cb23f44895513f8aae1144620512b8efe30742f6855713de127c5aa511d9df217b40df8115135307f44d44fd1946a1a4447686589cb31ed43ba903304f6114462ec1151cb125d63208ed710463a6a17ecc1d0eee40b43c04209a2561e5a0eecbb10f0d017662e84f509e612cc10481dd09ae01748b7897480bb317427a82091f923f1c1048c5d09ea13cc00781dd09ae0bf402e90f31dfa31142ab87431cde1dcc3ce879b03f204541778fd080bb135c02e912b1cde1e742ab911ca25737843c3862d1fdd43ce32883f101c2086c736801d1a8140b62518f9480bb1e5c3d487d30f061f1c02e876c9f2b11544a042fd9f922dcc5808bb1188a1e8c82f845105f936ae45889de981f148c24f85e7072236ac31d8f950eea06f46074dab8a4636ac1db4de781661f1c7858de6981f303c4a2502994f21d5a782c0b30ea13b063e987eb1bca1f1a734c18f023936062ab87f29aeb127c64fc0b321b530e62ab87ea963f2a2c0a386dd1ae92ad600e90288fef194415e471b8e361e4a239d12b0edd119e1a7854e84132ad410484b322de13d427981dd09ae119c23981f50bba083c10a8ec1163d11ce10484b3156a174475690f284131fdc27e8ab503ba135c1048545007a45bc7808fe11e0a3c3c5e48d810e91082610984fd03ba08245fd8c9f007a) (q (ReplayFast.packedGroup 6 0x2d82363c1bf048613a60fd86c6816b127c05a84e90ca20a1c7ad805d12e628242ef821b1e0a436a504c49f07e2327a4b9c49f0bce02d42748651050e3d6c02e83ed0bbe07d41078219043637845048bb9041123be1508379004113a63a882871e9e127c27482871eb623bc31580b314121ee481c87c7048206fc26d89731e3923be27488ef050e02d47ad805d1aea0fc460744e989d202d41f682871eb6017479c8d7300123eec766c4891d9a0c827ddc40b081e09ac0138fba9ae7127c2f38d729f770fb40048a8109220c8279cc4e9016a0fb447782871eb60174607c5df043a08546078daa9dbb06fc0ff913a941302cc79b44e9893e13a424f85e711de0a1c7ad8a09042635ca504cefd141113a605a83ed11de0a1c7ad805d0bbe18ac504805d09d2103c20a8489129b09ac18b82cb129928261c885e71bc21c4439483b70a461ee43b68d6f0f2d23be1438f5b0f3e1f3c3e987af0bce136424f85230c7609045044287816a3d6c326828703ea1d2c4778deb041e086410d8de11dba1e943c990350ed13b766f08edd1df61e1c3b9875d0f3a428c3444edd893e179c43e8391133f1aac374887e91df3d6c05a82870e9607d402e88ef0f4a3bec3cd849f1dba0fc410a821d0dde1e1c6f08773133e1e7276ec05d0eba3b743ce83ed1b0d3b761e882ef13fe39fe3668891119923be3a88f5b016a0a1c76e849f0bce1d2c326805d072239fc10a821d1bc21b9c34886f50dde248c1e788ee8ddf19341c286ef092601b46358ecd863e0b1c2374e7f8bce07d4326805d1b0e428c73f8ecc9b0f19341c2849b0926028c42980e3003a006c6c38f238b4e1694295856a9dbb02d4143874b00ba3d6c32683cb07da179c1f88ecd03ea39fe13d81bf0722127c6a44287850e1d12265c049022a31ba143c0b500ba3d6c14384d109951a26103868889a319342ef83f107da00342478edd0bce127c26844cb850e179c2654c25837a179c6124ab1835e04f409f80eb1cfe043416281711561132e02e80b50c9a177c1f883ed001a123c2658edd8f9e1da43e1877f072209ec17790568997017405a864d0bbe0fc41f6800d091e0f2c7ad887d15ce1d2c76684cb1bc242248b2448f835e04f409f80eb023a06440c785a5091e0b0a265c49f072216f438b86e70d321b4c39a827b0092201c0f984cb07893b360df849f0ec20e4422ac45511dd0a1e05a805d0c9a177c1f883ed0e963b343da87690f8609d40ff8391009206fc17782869d9b02d402e874b0c9a177c1f883cb1eb6127c76684e9081e105c2f381bf23153b3624f85e70c9a177c1f883cb1bc239ac3c4875b072228aa735cbbf1c8707dc0fd875e9897312c3f24d83882a0c341a08e6b1c861122613c4db10c52fbe24f8750978f137c3e14b95972a1cda5d9c7e721e21f825c7cf17220902d605a8b011eb62e3c3d587d50fda3c5c6c0849f1ec60e445cfcb550c3d2e3e05a8a78971743ac3e740b5816a1d3a515c1bf0dce1a4460949bd87222f9c49bcb410e6921b634e8b9e89d3398c0eb81d91b0628aa05ac75717de02d2235c40f00f613a205ac46b016a21b2458cfe71e4521b67ad8fe7081e01ec3a28747048223246138a4e89d3178420f87af206e06fc6d28241171511ae05a833d08d607d410c821b09d21f9c3d187911e2221b413d88b1166913a67668757083e13a2235c46b0e9d23be1c8849f0cd220d426d8f151dba129c2a889bc88d7017432785df016a0cf4207840b00f611ac49b83f314ce1d5c20f88ef0f1924de7ad8bef126d11ae03d864f0bbe0f2c2358f3907e606bc533887b058a0b0c04d80bf04de23ec0b7813688d73d6c23589378fda127c35acf630d6911ae2f0846b0c5e2e3c7dd827b126e27625c7d15d0f2511ae3cf878d08d618bc22880cb178d23be82f81bd0bc2107c1218ecd0c5e06bc1618273171d11ae7ad87d50f3e3b342f082430c5e11440d785ff08d60b0c391855104e623ba19ec64f00ba083c2ef840f0816457c5d9885f065e0d0c19e8fbea2bf0fd473181d710be0cbc1a183811f7f0ca42ce85a7030e15aa731c025013200fa5d9c1d700ce3d3405f82be816b02d43a7412f97662322087c5bb073902d6087864f082e18ac05a87451dde3d6c8b58fbe816b043c327915f0e8a043c31580b5042a08747d540b5821e193c315830d082e01746e780b51f5604bc0048c6b063a0dec2cd82f9027e0014086412f96e6463205ac30d1cd601740eb81d5014e11241a78341068e398c20a8f4d003a006c05a8cf700ee145c2b585a1025e06c28afd15f0e8932167b19161037a45f464251618f32461c3c4515f882e46428aed15d0f153e368af8f8d22c13efe8c4879e95bb1eec56e8fbe990b3f9c78b87bb190a1dba8bed075172a1ca2087c417021e45f28c9ca0710fd46467ad8fe723120f2c8c683f322d73f9c8b58f1719db1dbc3dd81bf19d9463e24f8b48a31b3d6c7f39189037e3d8c8c687ed093e1ad28c6d161093e462e1c88b48a3131f543d7918788a237da6fac7e10efa1ecc6fa87e2a2fb1d3c3a28fe71eb61d5c8b5c4511bee1d1a7ddcfbb0f490c463cf87cf093e4542087c4171eb60c4408781f5041e086410d84e922a71f843c8877d0fc61374451410f80ba043c0d7912586364494224431b869e0c6a087c05d0bbe0f2c1888f011646105c7ad810f1bc2) (ReplayFast.packedGroup 6 0x1d2c5809039067a2c043a590890aae201c39b86c321ba1d3a694c0fd1a5143761e68928a1b70e442f08eef21b61e8c3d4875d08a2155c53d861ea1b73bbc2f090890aae201c0df87370d9e1a4c1c88711204a1d9c13d8049078a423e26481f2a11340943f2507f8aae137c86e433d80ba02d404880ef041e0cf46cb8547089241d61a584baa0c70e446b68ca18e2a1d3a5acc9d90cdf243c4ca42098ece2d643b540ef9f92024405a80ef0eae19bc3a2805d12e63ad41c890630eb61e5c1048bad0c5a133440383ed0e6e1e2c3678ca0a0c701744b98de1048609ec653873e9d6b17843c687d318d21d8c31685570ace2694310466f80ba19bc350c9730a4a3c7433284bb07da0e1462b8fed1d6919be02e89731bc21a843cf8efb0f0e1e9c3ae8ccb07a207ec024866f00b11a8602e89730ca21d2c1c885e11bc21a843ca875b04f6332c1e880490d221b340f683c503ea0bbc2ef83ed0f15415e2de868d03951a86121839100ba25cc328827b194e1dac2518ccb0b7a1a443508f3f00f6415c1f68feaa0af177c67381f5105e1d62653c1fb194d03be0778756a0771e7c81cd0250f4503be0778b010e961d3c812c3cd0722107c2288d6d205e1c5270ec3f31c39225e5ac87a681df024405a805d01de1b1e6f0852509763c745ce8fed0d8e1d743cf87a320be3bec3c381fb112d1b1e7e48bb11e863ed431786c70ecd3fb63278ce7035e0c1c2d34fb58f9a1e3463487630c5e0ed44d28566973b0fcc4f340ef9bc23f2407787a31df61e9c3178b5988a22d3a077c05d016a02446f085e10c9e3f24077839116b2086c4f383f310f606bc5d8862f204921ee892840b081e3f1443d84bb1286151c2d28ac7032615aa5accfc9129e2ec43178f430fc61d9c13d8ccb0d22159a4a7c64f035e0864892840b081e21ec5338a23058a12ec04d854681df17843e6878d18d2455c38a862f04861cd44a7869d082e2e72048c0b500ba03bc04887ab0faa1eec1c88b591f6a360477e89ef0e6e1a4c7dfcedd146a1dbc3c282151ced3ed63dd864d116240dc3e4876f08d6312e092878496b3024462587bb0f561e6411f8fc903ee3bf45ac9078989703bc32680910f323f243ea80b500ba22c46258f1d9e3a2f7a625cf630f761eac11f83910fe2312c251876f22aa21b61f884e881231d143a3805d016a03bc0488fb51fda3bf42f08fbf08d606fc13d886d0aa2155c1138691228921b6120886c9fdb3bf42e0846b1a753efe77e8fed0722381e77e85e1179227bc70387370a3606fc6238c0e9f6b017432688b11e7240dc2358fb50d4f11ac13d8c530d4e17047df4c538f5e1d7c3d691670ee91a9e23585e1160640e435386931db91a9e13b863104821a9c3948737052635a431081970a36314a81cc76b0ec21d642519128a06f0fc410a85dea06b0f446ba409181223bf47e487450e8e3fa46f085e104ee1d542ab886d93de41ec39a841710d93fb63e987d122ae147c7034f4f8932418c20640919f9203bc04880b485ff0bbc27182ff13052f7e29284bb097a3f145ef4c4b837a308434186ab09461d4a048c05d11620242274c21d0bbd02466f08f4f1fd62a34013809118961e6c3d7875f0f123fa427440918c9a0fc42ef821d001e01c406e80d70a8e024425d80031f8a23cc2054feb881e10544298fc50a7612ea7dfcf3322a13d3e2928f1d211212ec25e82e31266204266bce4303fe1d6a625cde118961e7c3c38d6f0eb9312e7f4874b07221cfc76e869111ea332c6108794916319341f683850bbe126c2498d8701ba214c097c85b0a8e05a42d340ef8eae03bc5b98fe7116204bc3cf87a320be1e743d48451190d04be02e8cd711623f9c05a812f189611ae1098e76825f03bc2358fe7025d22c602e80b501de335c79c874b0e9e0e4420f85e116e635b44584f398a4a12ec25e8fc5020a03f472645739fce15ca235cfe70bc22dcc3e687bd206e11ac2d6895299af03bc5b9874b0e9e3f247f3841f19ae41da78ec525097612f47e2810101ee39326c1cfc5097504be5b98747083e17040974cd78e521b0c66b4d758d862332607c6930e22128c8a14a4f81fa2162504cfc50a0740c467b851681df1d1402e80b501de140c50482151cee303c03d8d750f661df41208a4f207628d26bacfe71ae70f342b94c0f9b06103a515c6c3021d28267f3805d016a03bc28185c117ba3bbc2f085730f660e44120827b037e3b7451586910d26128c39287e31fd635a22b9c41f072235b41da45039fce17843cf87cd0f5e09dc48187370d26140c10a8e7720fd140e504879e81df3f9c2f08fc90a062ec407786551522303a281cfc91fce17843d1905f20ee114413ac723110e2c3a077cfc91fce02d402e8bb1190a0fcc10e8009152211ac13a85251fda199425e82f902020c7c2c4859b0a2603bc71442759bc23fa47e48fe70bc2327c2b99075083e423c1c887b304ea128c3888502993f1c8c44388b088d73f9c3e69189082e11aa642cfc91fce1784607ceef16d61d3c7f385e1083e32142db8bcc97bb1d9c3af841f230d2dae3e687af0f1a1d8c13b8bdd16d6240a5e6c5c112ca41d25dccedd0ecd282681b87af0ec607fc3e687af0ec62f34377c8df1db911561e78391093e1152143c64d07da177c3778d86816b1d5c14380b51e0a1faa05ac287016a3d3a4b9c65107e2)))) (q (q (ReplayFast.packedGroup 6 0x1f1a035c12b00ba0244035862b0c8a190c104817d179208542cb8f850c1222b42b28e77129a1e8c3d3877308a20454338494d900e1cdc39a86930dfe25322b2c8ad00ba0244095806b0c8a190c0be859716e625bc08180ef0ac925be2058fc50981253610a840b1cee0c8c8a18b150a36296485348ad80ba02440958f8500d618ac3228643041205f45e486090b2e1be45b98bc68df30fcc2058dd11299182610a87a90fa61fbc7ff84a30e6e1cd467086931cee45120bec09100d6190c3158de102fa1e7c3c385c9104905f6095806b0c5602443228643179237841048f8504f6201c39b873d0cc218240be86f9079a0e443f1879109461724388417d80d618ac04886450c860824095827b1792201c39b873d0cc2378430486f902fa165c7c283911792201c39a86ff0d3a1cdc349840f081601ec0138323045208f430a851b117e2c5404b914315022caa37cc6931bc21ebc3c68b0d20fe25e44b787bd008e3732304c7d31e6e1fbc78987970b922d3a104c09100d6190c0958a2b0256024403586431f0a18ac322827b1ec21cdc3678e350d26225c77788ad00ba0e4478381bf158618242d582088c130e4436786930c86191431581bf0e222b0c37c860895873b740248ba90f651826322875f0ec228d43ac8103042607543048ac318cd3c1e7c2827b1ec21cdc349889707221b3c6f08e670b92159c1044e678f221d6c0248ba89c6b3bbc79b876d1e26264a456c09100d6190c78086450c563e140958bc91456201c39b87350d26225c67088ad0f6a3b743b448ad900e22b439b4ce18fd617148974a2b9dde1e8c77d87a90eba1e9c2288a7b142d22b626c85c52325225e3d78edd0ec520963d18efb112d1b2e1a185488b2f024403586430c8a18ac095805d082e208c30586070b2e22b46ac82150d96408c41246cb842a28ac5e488070e6e26843658ce103aa03fc1e68df499c308545158bc9100e1cdc4d086cb0d86075407f89630b8a25aa5e3cce109b22f1a670cfe10ac91b2e3e786cb1eb2295407f800919c128ae5e487e50f521f4c3f58f370f721fbc78985c5079a27bc5a78a2b0e6d22b62cb806b0122181c411805d115a356608284bc97470d7c18f48ad8b2e01ac048812b0c16208c20b86430c8a18ac4568f35104922b65e48eef115a2e8c5dcc8070e6e1b3c3498c0317721eca601c1df17512e8e77787cd0f5e1d8c3e884511ab2285a456c7e50f721db47898d5913dd1a963d481bd1159165e048882300d6181c32186450c5604ac02e86a50b2e31145e48b4b20c22ec43cd87870ee607dc2708f0c96972d2c3cf85c90f0d2d2e13d88070e6e1a4c58685c921292c363d7878d03ee4482352c74502fb2f244598f011bc23e1440387370e222f2440388b31e021cd489783910f9a1f443e784d908a205f22cbc101097901ae048859700d519c627089f48b2f109489689870c1e05cc7838c0304cd01ae048806b13d10c4e39b86711f7101ae048805d085e10c403588bf18c901ae048842f025601741898597042a262403585de8b2f3e1445986a50b2e3e02352c8b31bc23c047c28ffb0d4a2a4445686cb17922c345ca8806961b378445687a51bae2c32365d1570f9e375c7334313812210bc20b812b062626246338f1f22f21b2a571cbc91ecd1b2e7fd8f591dde20944b185c50d95258e3da877f223a1faa412cffb0f4a1ea426c91728d973d645e4839112c6201a189c4170256024402e83130b2e22cc7c28f808b2f208c2c1816d02e210bc452821921f22d2c09b431391663c047c2812b1ff63784777913b23162daa095c09100ba1904365910500c7149c32086111af2208c0b28811084a454c0b58acf05f2167c2b1816f0b2e04ac54883f30236177c18e806300d2145c07884071d7904ae3208d790a4e184441181651022165c4ba88b31bc210948a9816b159e0be40b7823d0862105c3248045227609ec28b840702562ec489a8ba303ee3e92095c59f0aa2169c408831303ea175418e812b01e2001c0148ba315c6209471a8790904b17b441243138bbe0c4c09f46cb812219043658425130e183c60189109747460c89a8fd10c6e2e8c3af46cb812219244ba864100ba1b2c8a89153220a44a68948744a2a710bc2188823122218440b590f0a25322cc5488bb1225218dc3a351299166454a878c5a7159e0e1a365c09112ea37847c286490c82017489d827b220a3bbc32489750c82454420b843110462444308816b02de44a42cf8acf0ad6064409b81f50d9643c48c146cb8c921b2c5b551518c8227a2365c8b30c9210c44118911035618442cf8acf047a05bc2a8856b032204dc0fa88250f221d6c3c4839108a21b2a412c8250c4144ee3cf87a31df61e6c3ae8451191544a64598bb1226a09ec89451358f2218dc3c4512991662ec48c18eef1f4a07dc878c39121e132d665a879695c71f343d7878d0ec6237e57188df0acd43c64598f01177e1d6c3ca90f1106544168a7853718c917c63da87b70f5a17c422a50f18be2318a875c84309a50cf631787cc81df03bc27184df0f0503be3e384e10eed02d66948103027e04ec0d1811c812302d402e809101de083c19e865112e6177c1f690eb10be108c2058fc5068612ea875c1d503ae04147319134a0731e7c3b18c690f7a1de4409804905de386c1de86950b6e410219ec757067a) (q (ReplayFast.packedGroup 6 0x20ac72081bb104920ae3d487a30aae0f341c887ab20be369a0beca0f07221724671844b037a05f441588cf1c82160c7c2851b0e2219a439b8835171e43442258f82971f17248c087eb175625143c1482b8b92112c0e08b0117622eac415417d837a0e442e4817d1c823e1438886e70e6e1b3471a8deb04f618a20bec3910b922c045c7817d16b61f925c7cb011b022e3a507cce3089607043cf87d30f9a17b431985570c3e1cdc39a907f0e4a1ef45078fc91d063fd4732c46117563992507c7d30aae1e7c2f687cd0c66187c39b8a07119e160c51387cf0a36283a741c7d30c6617b40e08fc90faa090c6ce8fcd0a3602ba732c44b0fa61e7c3e68633037a031c05d8e83119e39042c186450f9e1f4428d84d91cca065c5414e8383823ad43ea417d837a17241c885e70d561afc20f817d132a18e43b64e6585860b040fa8219047a1ccc3bc4ce3838219247e4844b19c61eac77d879f0f46417c1e685e119021d7473e91130d9a06ec3734ce3838219247e4844b1cca384c73e882b96e606f44158ce30f9120ae1c881bd0bce20ac4cd82ef0c5e1f0273ec21b07e632ba709c21b0c923f2432787d5067a2ec40d784f915a211840638e129ccb07043248da3037a07047e483911cca1f9c2f6824320ad39961c88eef037a07047e48e650bda1aac35f8c869ccb0e44317817c9c1721245a84da39f6a1f522f8c7450be23fec6d146198fd6375c30c4da380ba17c43a5844b0b920e4449b4bab87e6002427e8b3308c2031405d8a80926f24dc83746198fd61f1c4bc87190c321b32587c98d1756320243fc83510fd17c62f887448c3323b425384170a36183a2f8c05d089607040de874b0b9217c43158fe7161e368c5b986190f5a338e17785ed1d5518665b983911cf217240de861909f2018c7c286e713361cd4177895f0f8118660e0880d19c621f430c4da39cf213dc0319128961f17240de8391161e1d7c2f686ab0d7e316a587c3910b9206f411f8b0f172b2d4c34185ed0d552c3e31b87668be301743a585c9037a399422581c108be2ec427c8b0f137a190473c8a9104f6018c7058da30be21a8c3078613047e244404d841306c215ac51c85a5032e07dc14949bd8b9226f43dd4b0f8b9206f40e08add1cf22ec427c80631f0a2e545874add95ba1f9a671c87d0b92183c671851b0dd212aa671c1c10c1e35e428d8ce321c139e632084ed220939ce1a4838a9ccb1d142e185f5089606f42f38fe70e960e44388817d0e6e2f9c3d9482b8bce06f42e1839102fa20ac4cd4e5189f2167a718c2b70b4d36862e48da09c43109c63b4e1381aa0b0a5adc55716b5382e7c2908c9bfb3c9c7d448a38b92228a02bc5c900ad37e62928ece8bef136c2fb4d478bd6351a653c1bb194d178e31d85e293eb17a44fa460d8c1a2a4a5b1c63516c537de29a8ff69be3136c78a4def89c23e2a62dc5c918b537ae2b68bc88c8f191c76b8a451d352e3e2e48b8e9bc7136c7924dd18b9240d2558c4f31e9511562e284548ca7194c5584acb9596005a6e2c08f1c4126ee25189ba821f16bc087495387a6254a6d7c0112185321e7e4902a8bef16fc2fb48c5840e23124a4c3d9190d0bc617889489b4710948a94ca78b92329a243c4871d9934c62408e9882f313640bc4d1ba0da25ca535c2031e19178e2f18a6a99f70a0481e4cd78c6241ea645c6311bed320e1c88c8a8c1b18347534c218a1a37f2601c64f1bd52f1e3188df89773005473e4b938b8237ba5bbc1151ce52dc63188e12902f055440b4b538b92308258fc5c51bd12c562418e0a94db0a04536411389ba044a382c0150e092c361d490988d130f743444ac38b8238c253dc62f1b5d28ae0de8da294130f54728492f925e2dda4f4c3e51cc925e61e78f6492df3e6441d494d8bce3cfa466c3931d8922b61a78e788df30f4c74146c9870a378a356c28d19ad1a9621583aa8ce70ea46984609859233ea2c5c1731a3505f60de85c9083e179c64189d88257085c6e241278a5a12f2048c45114e901ae292866480bb024402e8643084a27a202ec12b012201ac720812700ba09ac2c58e411ff605f4304867109be2dc2338c7c31bae4612304c79f0f461e7433987a482fb2dcc3d485ed02f9162e7fd858b0b2f22cc5b985570b2e1f3c77c87c30f260e444f687a50b622d6a2cbcdd70d59162e352879684d714b425d8a090979049e035812b012201740938e47041209ac10a86f91046182c30381d703aa00ac0b180f9221d09ae048806b1c8204ac777875504d61e8c77d879b0eba155c2288a7b1ca909ae7fd82058aae201c39b8693112e155c5dc419d8d9e300a093c09100d639040958ffb00ba09ac29684bd0386067462289330a2615445a58bb10f461e6c3b984510332395444381dd0406138433c8126838739047fd8df10386155c2c541c39dde1e7c3d18efb0f361d743c38451040a1724466892d0d92105c34681c317a9162e72085ed16d63bbc40387370d861b3c73385658b922332135c09100d63904095805d04d60674406858b188909ae459809100d639040958ffb17263fec6f0913b0bda09ec5b58f610e6e0e445a942098a5a401c25e419d833a14b425d84bd05ba0404411913c833b08741f980091522390437c842f0862208c3058607033a431487e8b1f064209ac28b417d8fca1ea479b87b92246) (ReplayFast.packedGroup 6 0x18e02e806305361d1422c845b0896186450785b90b5616c424f84a30e96256440689e5147236043e489790d9e1cdc58886289473090c51c862d0f8e25e436688f51542003c3c18bf10eda20c6070821b10612a8627a8973215d28e61218c2f09ea25cc8578a390aae187c39a87250bfa146c6c18fd693cb127c2db85b10fda1fac3e1862d079e27b2406c1c1126e20342768f1d1471203600681c10fda1f0c3b4824312f21b3447a8bf1101a1dfa4acc65107da30bc42ac21909fa177a418c3f11a81186622c844b038218642128643130e183c11e81731486099c05089590c8616e42db85ab0b62127c251883110aa0e2424e83cb154214b43f787b713ca1f12550c49f0b6e16c43da87eb0f86279631a89ec92b339e46bc8f0090ab190c32c88550a5a30bc5488f4090ab30e43da87eb12b21cdc6178687152213c2418cf330a5a1f3a30cc44b0e9616e42d585b10382127c251861910623bf483787370d9e215446dc9790f912156550906e906321542768f1d0fe2236c3db88310f8921563f682310f6a1f0c418c6310c461a8643989788c33112c3a585b90b56116422d83ed0c323bf48378c2f0e6e1a1c3508483176a1eec11f8b530ede087471346a19522374439f4619894616ac5f784e90a3614943f88bc70f6d13a632f8020876f13e4274429b8e8a0174031845908b6112c0de83b7084a190c307861302e61a844678e410c9222945138f85088a1b2c1a6834910620a6c1c886190e2e19a43738deb0da62104381873512f21f1401087c313ca21543148a550eee0504139811119350a6e22c83ed093a0a6c15685df09fa34c420982f900062b12418cf8522ae20c41f683f11c7520c624e8c6901c218a43b1873703f6451a350c643084a183c3098173047a07045218267014202943508b2b16b20e2424e83cb0bda17240de83911062266c1778f0b16b718d43d64b59965617b41c88b2b0b9206f42de86e70d321cd45ad827b16b245125b1c21f0bbd2d6e70e827b215e2d662ab862896571ebc3e985ed04ee155c31487370e7a1a4c4d0866116c61de459587bd1683137c4a04b2b9c3a225a350c643084a184c0e0860f02e6099c05081bd1cf2149c5138f850e9619643504add950a1cda350c3910e2e1b9c369873512f21eb48ac82770c51165e1c887170dce1b4c39a89790b2d19661f68c54876f017403187570382116c22c844b076e1d2c7e481bd0bce1a8456e83910e2e1b4c4bc86590c5a1f1a32cc5e7037a0e4435586e9048619644b9862d215d2b762f381c1076e1d2c7e481bd126e2cac27b8adc9657179c0de89d915bb0e44851871713361b4c1778b97154f01243b046a18bce070422d845908960edc3a586511f921a845538add165620c61c88831079e2d6c3e34b2b952230ba56ec5e7185e13f48518830954f19444b98c2f0432177c23e83ed001a00840d182c311f604f2418c1bd0722266c5ad8f0a8d43179c0e083b70e963f240de893710620e4438b86d312f21a8427684f70f851a864ec839121461c5c373899b0da61cd417791170d4243524ecc3ed070a339c4dec00b1a7924de4b980e104360fc473e84f9001e3502418c83109ee428c61248318bce19440de839108aa1aac39189d91b3a105c28d87490ca20fb41c28d0d1c6232ba406c4f90ca708643298ce6876f07047e4874b07220edc3158efd101a20c43dd87ed0bda09dc5a086cd0e6a25e431487c90aa23bcc1c28df8906318ac1c881bd0486179c38b85bd0da61a644bc893707e218c43da87ad09da2a442ef877504f620c249bc631131a1d7a406cefd0c560e440de880d126e1eec2f68b410d561b34341897913be1f245488784926f0fc431581bd048617dc01086310f5a13dc32f8a910bbe146c3ba81f50e65203677e8391037a20343dd876f047e2e52406c62b072206f412185e70bee1aac34186310f5a0fb40e381f519590ede1c881bd038226f42f387170d561b9c36987230e6a25e41db80210a36165c49b865f8c9a13dc1c2865e8b2f2f9c3d644f18f6a2d4c3b4417d834a3942031c05d02fa018c50787450b6216dc03185ab093e128c27881c116022ec42cb844b101a2eac5b98aad154e2db2556c5b70b622da2553cb73083e22d4831480d9602203486d87e6901b2c043ab8eef083e2d6483186c78aae1db22cbcb0108961f343e985570c3e1cdc39a86cf0e4a40fc7418e6489e3112c0e0859709e239f436344f18c92112c0e084f109da209478e8bb10fe218bc3f144f196e61fb427887e1222e090c3178aa720f91b1e32481c11dde20342768a390d8e1dbc5888993133a159a51cc7f104863d02412c64f043206bc5688461018e2ab2406c7ed09e21f843b4862f16b1165e3248e131b45018e3a281c10b56018c7fd8bb10b6216dc51c84a3093e112c406882517562dcc2cb84f504d62caa2cbcffb0b2e1faa412cffb1dde24d4837480d838216ac2d885b714723fec41240638946127c2db85ab0b62070456e8e791e02203427c806295bb070451c8fe7176213e456e8bab16d63c7464f87b70fe2330c3f14b6b96e63f9c3f684f11f1a1f8256ecfe70382321456e4a398f3e1ebc3e6918317622dac13b8bab12a61ef2507c8cf1c823c02412c7570e9e16dc2d881c1079a107c5e645f18b4a28e42cf417d80ba17c46718a0f0b9205f43d487a30c66))) (q (ReplayFast.packedGroup 6 0x112c18884d112f20f3c73f44d18c323d6c107865100ba116422d87c9004209ec26881a709ae13e466a8b15214a217c16243118622127c3e1897910e62d4214dc29b0e891a9e27b866685371d0c14d86a70c861042353c6b709461a9c02e844b1dfa41bc39b86931056112c77e906f0e6e1b3c34984a30b6e16ac2f6845912f227dc50688c91f7e1eea464c27b089641bc39a87370d9e1a4c4648746941b13cc27a8922919316ac34e87250b7216dc22588c91ad2090420b851b045205447eb84bd00f60cbc08280fd002e001c0178029008e0f242648e1a93ef1f143db87f109e6381a353c05d08b2193427690370cce3ce435387f08d6f1adc02e844b1dfa41bc39b869310563bf483787370d9e1a4c4bc8a0d0b821eec4fb87c8941b0e4477e8b5693ef13cc7df482b8faa225c69d821509ea39da35bc05d08b2193427690370cce3ce4353846b22a9199e32683ed070a17de2ef8d211a790a6e3a1805d08960a6c2fb8975084a190c3098d15047a319c7808f85108e2f241c8827b0c521cd434e86670b5e08a403d84128ccf09ec5aa86288bef17b45f7829b0722017422585f70ccd1ad681087b48ccf3bf47ad8b568bef0a6c02e844b0c9a0e447ad83110bee1eec0df8c830dce1dbc3489037146a13e43c245f78c9a0e4431887b50bee1eb427b90370ebe0f44406431187222d5a14dc05d08961ebc3e785ed04ee0a6c4ba84250c86183c3e9851b0c6a155c4e989f718821cdc17787790d261ef454888968537017422d845900421ebc2258f5b0faa352c5c58bc70c9a158c28d817d0cbe0c42113c1031a5204ee09f813b030604720bcc51d0aa61c0c0bc86670535081644890dc8387070c0318205041e089c50785b70b620174225849f0946117c35b87d50fce1fb43f883cd0d6a2c045858d81155a187c27987371a522b043678b2510be118406380bb05762be44c98bab0edd1ad610786b48d6f018c0e18227040a1adc5078b012076283c58084a30b5629e43a5805d1616083c22590250fc62d4439b86cf12f21f0427990db1582217c0ea810504191ade03181c3044e081424f8a0f0b6e16c402e844b10561e8c82f86b70f4920ae03181c3044e0814415849f0b6e16ac2d8805d0896283402e844b0c9e083c27685df07961d3c20f839d0d7e255451cc1df172d28363f0827b0c5e0f3448189530e6e1f0c3678e7d12cb264c3b4482b893e083c02e8f330f9e1ad6292806b09da12ec2308f3905ba031c42f8d0e840b089c50785b700ba1e1c3c68791040a1e641e6841f1ada2eb438a4227844e186435a896510561e7a4b2c6190eae017435a86191602112c3a583910b82179c8448557173d1ad635a87448d6f18bc3cf83cd0c9e083c27685df1ada024438a86230f4e154413985251e7226a418384ba8d6b186402e86b708c20d6c1b4845f051626a47ad874b08960e444b286b4935313b4327820f0b3a14e47f8854692cb1d2c2e085e707221d3c0df89598e2e227c86e46b78e96193c30c820f00ba031c05d82bf058608f412d885f04b225647ad805d08960e4435b86b58fce1ad41e685ed101a258e73e876e92b313b42a384bb05ba3f141a58bda8d6f06bc35b84d709ee161c7728ae68d6f193c2ef83cb176e17041c8874f083e259483e4619919e39048bc45978dea38f22b9ca0d0bf5089e02e844b0f0e1e343c88391040a1e5c2f685570c66187c39b8735044e233c4598de10dcd089e361878d21ba1e62102c6491f921e647a18bb109f220920e1c7450b2e128c24f85b90b6e16ac2d8805d0896018c2b98ffb0386089c10286b70412419c39b8b6b181d08167fd87eb04621f844a987c3040a258a113c05d16163fec225874b044e1ecc81287ba844f16ac7fd84a30b7209ec30c87e30fce2f9c11387348c3325643ab41c39ff616ac02e878d0c322ec489b87950d6e09ac5d581c292b316ac2d88241083e17fc338c7290d8643722b9c05d089619c44ba874b1fce15cc3d98d730f7515ce2d5849f12b213b47f384a31352311c2b9877d158a2f9a2b9c3cd0ae61d5a4d4c5ab0a3614945e387f092b31fb43da87e1083e322a338c78d0c3239e489b45978e8a018c3a58a3900ba112c33885970f661f943be8f110bda06fc4d4459780c601743a58a3912b2165c7fd844b16961adc1048f851f6206760ce873696db37bc3ba4b4b8ce2018c02e874b147225642cb8b0b1ff6117c22589631696171426c8e5922562db489f851b1a0a44e25b6cdeb1afd19c6031805d0e9628e44ac85970ce22dae109805d08be1adc0818d29023a04dc67c81d48ce3018c02e874b147225642cb8ffb08962d2c1028fe109be19c2102cbab04092d2e2f68fb119c21cd24acc39104f63fec22587910f122eb46f085ed219e254c1e689eb0e6e1e2c3ad871117562d2a2cbca391ff6017422586550c3225642cb821517560fcc2ef84f316d329e47084b598ed22d4e4c9899d1db92cae366810f9122043c3734a3980ba112c51c89751cf244d445985ed219e0e4439b8de10e2128e67f3844b12b2165c5d58a390f761e1459c8ac5934a28d251cc27b1fce06fc2e083910bce1c4439b86228b2f09ec7f385970fce1f241c885ed12a5165e2f385c1037e165a4accfe71dde33b477785e70b822f741c8880d837e44544c946199fce1e443cc8fc9083e458214dc3251a69) (q (ReplayFast.packedGroup 6 0x105c4b78bdc80b716cc0e184490e422f044ba8fe7067e3d6c0038335176e2f6c00e8417061a016c084844b157e0b7c6958ee5069615444bf82ed179a2f763d787cf1afe1de25e6c95b079a1ecc3f08d7f0ef9256e1c8895a8b67070c2248721178225d47f3833f1eb6084c85a85b3011e199400e804b16fe3bbc5d58f1f1a5a029411e8529065e3b948418551082e25bc3e687af0faa17844e0895e92df3f9c4b586bf0d86221c394907d172919960478289004225bc11a858b0cc92dfe047801d00962eac0e98d5f157e2dfa5d5c08f00522c746e2404b8056012c01445b3838611243908bc112ea3f9c19f8f5b000e0cd45db8bab003a2f6c2d9839100b6105c3e687af0faa2afc4af823d13812f062b181531dc52eae19a84490e4225d40e18bb7003a2f6c02d844b157e34ac773834b0aa225fc17682f717563bbc1e086cf0e6e32845cacfe7172a1eea5dbc02105122f4c00990a8976b084c27e81b4973f023c69581cf065e00a458e8414959741c4084816f1abd2a0e1298a83157743ec0034721867e070c2248abb02aa2b2c5cf8c1701e21c8408d818f03222472390cb8b0a363c7c11e8bb30eae17843904b9f8386112419f8abb1596055407a80f921ce38b4233834310ae2c2c40a4acb82aa00041298d371d3a08e4043880b210232948734abb8386112455d8b9f176a07540ed82151cc608e411a814d02a60a24565801d000e38bc2b4802f1dce005a5dacd2b049e0cbc5658007011e2e5c20a80af1fad2e7e0e18b9f021241c40b8816f194a08ca5cfc1c3042603fc5658007011e2e5c85d8b7f015e11847eb8abf065e34aa5cbc54f08ce212a5bfc08f102a289420a822b065e42f40eb4acb866a2b2c2a78467069a358c5ed8ae196421182565c335212633448188d051b9d2aee1298e4715762b062e781d495772b040848171194a2aea560c0ff1507208c6ca853315951a8e29c8a588823004c008854a86df0dbc3d6433f83861124351841109da290419f800501fa216c00982df04a2021c7168235029e0a2400e83391ead0cfe520833f13a92906008810510b527566958017010e057a427cd2b1a5a075c0828e6302bd0cfe29c833e8d8f0bbc71e44778e6a043e2e0810e867f12ec19f86c688231a8c5cf81c30892104423584770f9a1ebc3e987d10ef21f54228851f09c20664541447788ee1d3a41ed0491bde1d6223bcf2708a2412c39b86cf179211dc22883911dde20f44c98ac10ebd11de32a8f27042a22e45b98f0f08ee29043e9447797920e442e084770f661f943f187c1094609e417784df13aa3e5223bc5c107222f2438a8477083e1cd43f784a3021d11de2e0871508a2107c39a8d5108ed1a8e0e1844908221a8c276806b162a14944d884bd01fa041442790a91a56005c5388289157e001c0178dc4909f0cbc363c2d706963e4a351c449038611ac2088b9f064e42a41398a8f109e07d43a786c70f5e1f4c3bc876308a22ff46b086a28d8f20f41e683910d8e1ee43dd85571b4d1b1e1e6839108a22b044ee86c6909f34ac69681d7020a398c7168017014e00bc4278412951f085454743278a5e0cbc8188fd7212634141938415011e413a235c4f508d52b061e6839108a22dfc4ee8735040a1dba547cd2b1a5a075c0828035002d22e62798a8e907b0f341c88655083e1eec6c08f17172a1cdc3678cc920161dbc2798215151d12fe2978e2c8823104412988b9107a181c2178431104637748408d2d011e357c2ec88d5028a3f7425f483d84a6365445f85410a86021c71688d51892053c41e8288917314b46ee8671898600f425e446989be331214bc41705260a5c11e846911721852224c74f0e8e19c45cf874b079a112420f83cd072211442f08d6d115d11260e1867115c22e5c2a8874b07221e646c08f1709da3bcc5608b150a4a01ac4d884bd0ffa144c01082e3126611245d581bb13d61dba5cbc5511cf22f242968bb50a22144c7e2814d02aa209a570c74b0ce2070c5708737172e1ecc5db87150f752ede3d983cd1cf21ee45cf8a1708a21edc30f85b1176a1eb426f8b66976b14b4279812709760b74701881f20052e5e5cb874e975f31340ac4b978ce22e5c5cfcfe71cf23fea5cbcae10e6e2dfa5cacf171ca52e3e33a8bc096ff11447294565879a15925b5c11116ab006c0da4b4b8ede01246de4ae195c21d0a58ac4ed17c52b9e043823a95c31d2c3a785c915c1271e0dd871081d3044402381b51502006c074487fa29e207a338c6710ea10a3e39b870b0dc611c4313828f0aed154e621894486df154c1b78dc309be271a338c6710e9e1d2c459875509b22dfc43f86c495c30f346ba4ac58c1e3dac3084a79866a016a507c6ed000d19c60e186710c82345c2178431103e2eba338c7430eae1d2c338874e941b188c30f827313ef154459849a9866642dc5e946718e8e107c33888a091931ebc3e791570f7a09e426d915a8893006c046840f082a0d04570830d089208e40538dc5109e0ce400281588d6f0fb427985de88fb017422d8459041e194427686a70bbe3ce423e847b0d6e069c16181930b491ade2b5828b13510c4602e844b0622186413d81bf17163d6c2f6839110560e4449c86b690571fb46c0849f1c091ade5f78b5686230c443a544d1834e158c58a82c510be4294557431180ba116435386191eb6) (ReplayFast.packedGroup 6 0x2d2e8408b39810e2bce871823895d31e643dd8d090f092b861a38acb8b4e16740c381b094e329c43e149318efa138c4984a71a2b235fc3bb410d821a04ea537c7ed0f921fc426d8863124324844bd468b9422228434585210f2521767e487630faa1e34122885c87b30f643de83db0ec10f661ec83df0ec529ae79386211b821a2c7794a39a28a1ea24e0c7b5146a1dfa4d4c79b0ee635fc3d249a7a05e269a14ac2950eb5269e59c901b0c4d089e27a8213044d260e3d788fd0f1925d620a8ddf081d25c613c895892af2f243da87eb0f8609e426f895692c72f243368737134237524accfd31305255e3f48983134627f24a7c87b12de2f244a78d7f1ba5253e4b78bc90b8a3c04336894f0bd21cdc5038c091625253e6bf8780924b1e243ba88a30f6d24160fb81fd0ee123f60fb897088e311c447e8a74808b0294022466d8cda29d47ba48c5822a231244ec7970f0629ac3f7487b8eea1edc08a89f48beb17d42f089c11c9519960b982708c930d341754431a2122b1220fd09308ee104a19fc88317050b5e4d386208387308c5c34109a0e208ca025c74b083e012c10781c3048e075c19f864f14da2bac32482d702121f843f3849f086224143f182390ab614847318b1f1cfa1f02218c2d70fc2070c1c8804b083e0cfc218887b10fa2dcc8bd41098722107c025820f0386091c0eb833f0c9e29b457582d70c923d6c1e68109120a08e41198e6304e639f444e862f0cc9241657490708213091c575830d086204242959110913b1fb441e87c890f7083c12381d715d639f47318239086241c241ec49f09b6227220fc74b0e9e0cfc16b804b0c921d5c3a88451083e1c6424f83910c923d6c3a48e7d107a17840dd8958907b399c412c2050d991c864e387368863192432781af09f2086441291251ac626a440a840f0a5609240469018867f0b5c025833f0c322e2c5d983cd1eb610c420f896b0d7e1b144438955106a160c4928f13079a28e22c1cc390e2910c6025833f0c321d5a19fc2d7067e10c45d98b8b16021d5c793894e88631d3c3a5804b038619146dc8583104605b419f82d70c8a36e420b88b308a210c410d860d04e620f43198720907b1e5c587876c8e43086c10c8451079a0e4439087370d9e26845ff883d1c6910c61e686451b72105c12682bd058a09cc065890508a2278c390433f85ae012c720902885af012c0e188cf08622bac123820f01fa041443d84ed0c9e29b419f815f13aa023c29c84bb05ae001a19fc10501fa01ac58a8525067e001c5bf802090f7012c218820f0386091c0eb8aeb020a29bc4678b0110f6255c3e687d30fa21de42708451102627d24abc04b119e070c2188aeb020a083c12381d710f61d5c7938b010e9e253e2e083cd083e25ac35f888708a23e0a43dc247064e3a2400b87f505060a040538449004119962e085e1083e1144600862288930ccc2094431809610c44678fc90386112443d86650f9a1e343e887d50ef20cf440981bb012207e42288737169e1a4c4d08af311c919962768fc9072219943c887e30fce1df478881bb199607e434886f51b2224c402484e30ece2e743e046659f920f34332862f129e39f420f83cd072208146b686cd08a20244824494f883e0f341c882051ada1b342288e5b21a921ee025864f09da233c0d78219104a253c5ce887a8ccb0e4479387991e2e1fc40dd84a30e2e1b4c8058cc912c51126276806b162a14944d884bd08922f7c49986a305a63a546af8021000e0a0c85844498c9e13b40d78fed1286169a218c74b0096233c21884490e9d15ce6be8a7488932c0479383cd1f922f24228895688631d2c3a7804b119e2c0421884490ae609cc0e18327219915ce20f83cd072235b47b04477810e31da224c5e10863012c46787568207040c78f433f85ae29c4854404b8e961124218897500960cfc7ad874f1e4e3f9c1e684770eae107c2b94477879a11dc53b875688ef3c9c1c88f010fc21fb478d841f08ee1c522d9ca3b000d10c6025833f1ff62b842d981c30892094c33280010862208c07c90808ccb0cfc2d984490386094c74e8acb08a23fec0258f59079a25bc2e2800500023c046ca851b149a420407c80ed1c5a1b2c69b834d069209cc7ab82890e42007c39b82f9140e1b3c33284a909ae347c18b45b39ff6012c19f85b315c33d6c7aa8bb317163c9c5708e11083e17ec391888717292b865c58bb31ff63c045708b4b172b11447254b4b87220f3479386550e6e1cd4367810f16962a447874ae197162ecc20f87568e4311443364665872217141e084a909b23c2a2d9c1c30892094c02585b3011e357c0af8c4902c62b0430845b3838611241298ffb00960cfc2d98f590cca021c8409071021234dc0b882731b2a105c4b785c515960f34228872095973fec8b887e492df1fac3bf84e11ed11c864b586bf110e19b65e486268ccb057c11c8015002241c478c45b38386094c78f80ff104627540af8d95069a0d0c046840b15c2001a025c1c308921c84025830d82aa2f0477185610042023411c90e91a55016e7f3861f0bc22e5202cc66d00b1012e224872112ea0cfc0e18bc10b66016c0478665159600740258bab005e0c342e78b9f0ba643ec11a81b1218238ba186cbc10cca0074047804b175600bc7778fe71eb634b40ea8015065e08f47728d530aa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf6145856915f20af2175c85f04b20cbc2978e4c825b012c175845908b604b432882fd08f2108c4298021033f067c86b42fd80960bac22c845b025a19442258db905fa00845c5828114da1d5c1c88353136e332436688ed1122316c38d43538ca225cc10d80e107e2350427f813305850bf6025812d0ca236e4175845b08960d4c6fd8a6d050219dc71d8bc91e4e19447e487030bf219fc0778cb30c5a274c39b89a11e7a0e4417e467f8432407a33bc973043603841f88d4109ea003a2fcc23d0bf21d2c27a89730cee18b455087968cef3e0c39b873513421c9479e8a9d1e82147c85745f9801e20c471d8391102d139604f82c486a704b417583270096116c22c8bcd219905de328821b229904b602582eb08b61164225812d082e10142128efd02ee00847ad87570bea0c9611e8af282ef012c096842510a60bac21384230806101422d84590896050c2fc8d2b15e600820a1c14d18ee145a096c04b05d6116422d844b04420fdc413887f1e022f2409680211dfa3d6c7938f5502ee19b439b8735140e1b3c37f884f0a0a141c0a1867f0d723c041928353095e255a096c2eb089621fc22288270096116417b845b0c86184c307823d04ae094c40f851b0686354c582804309ca0fc433b8413045a08bc09680ef13ca1ebc3e986351eb127965e48f0113ca3e3c4b8412d843a177c03a8133025a39724f2c445000e00844f280ef129d279610e8f970bbe04cc03a44e5979238ec7a884e50e6e19b458f897089cb38ec50389a11e7a3d0485784e5131a1d8243fc82700960bac22d84590896236c0108efd1eb62e2c0a987571c96279439b83910d9e33244db821510fe34ac7168d2d02e2349243fc015065e42ec28c851b197a2a5c43f49e597163d6c77e8e4b0bc21cdc1c88a070e3606ec4f2871092e32d6c3e348db8c8610c2413c2eb0896012c1988efd104e3c9c4b88bc91c9617e439b873908d61b3c4d0870d01de2c4c666884f0a3e26443bc89790eed213e3e889790f8917e67e489711e4e3bf472589f30bf2213a413c04b06620bac22d844b064e107c7e28409104e0a247af8af30a3608f46958fc910ff3bf472587370e6a1b3c3928a9d11b61f52427cf830e6e1cd44d0872518a90cc6321887f0c250bae025898706621d5c175884e94c3194407083f1092d213e5e48f551eb6379c3a8433185d6012c1988651130e3044211885314c2003c879884f14c2105c62e82731859298610c84f5035204044b98a6098bb3a543288aa31f5a08cc0b089330fee174c25e4c11881e102c0438fc51032174460848199882206425d4073843603841f88072909f083c6db884e985b3c9c7e4870318ba2f2479b862d185a3cdc4f083910fa131767938fc9102f2f2407782fd1e7a1e2c3ad86fb05de323a17ec1bb05fa205c3f7902d0f8d205e0dd88ab0ea51c0e7e4879903763c9c3f987f11de6128c64242eb8662012c4c3881705d6103c046870285d71d5c20b842310a63a541758283050200841398f5b194a207428d85511d82312e3168c478bc22a62175c85321f629cc1754c17837636824dbc76d01661da240bc04b0662194419388171ac60b8c23b83330712126424980df0ba2310400b44779ac620ec82784770819205e193842710a631dc0a68ca51fee101c11b43318096261c77e8c4706623d6c3ab88171e4e3d547808bc9193e326c74787350bf61bfc20b840b064614143f780b30fd1205e381842310a605343958cbd051232946218c2115e11cae7448d230b16101c28b47039076102c826881505d6008440b88dd02de305a198cc470096261c65683310006023c512883b082a0a24211801f06710cc60258987188e32b4662840b1f8a0cc4381800501fa3dbc42c4703864625c47938efd1f9227cc3818c5d193617e62fc873718961a1c4d089b71e791c0e5e48e751eea128c28f85050e021c0c4d0872b18ab315466643318096261c6238cad198a014c1988006998b012c20b8423084e214c4f98cc3820a3c624f9c9711e4e3bf47e489f3193639d47ba8e8f13c10cc6207840b1f9628ec0438331188213d44388f6f0ba6174400780e3151a01d24b8cefd0fe61f243dd89710fe132b60258cad05123d7c29890c2995b0c9c0258a251d1242a465080070dda021c63b812917e5328619a8d6310a6162c7fb4c9f9cea09e464f42eb800e0cd46b1842305d62bc44bf8f7d05ed327e05987b499372f2431049f38e6e1cd44d08725199a3f644f98f3c990b1f543e4839109be3e5262ecbc90c421cdc39a89a10e4a33347ec8c5590a23cf2625c7af0f721edc2e08e8f156d25c617784df12e1209e37690a9189a08ec2868826988f012c4c38efd003a02342078415082e108c4298d231f8a02e44388c411eb61d5c6218f271eaa3a3c2fd4c43994a05342c58238988313040b884ba984f02347fe4c25811a103a562c7c918961dba507ca79011a28945074a798036007453c49878c8610944c38ac51b72095c40f8349108e12642498e6107e2038a611c7850fda36045888c5c981f1e64604ce0f0f25300600980110a9d2ffe4d089ae97fb1e1408a8f0897e3023c010802915e602946ae4bdd869e152a5e6c281004107360fd81cc976f047409e4bab8c8a2e7e3068db8973b04543ba4b958f461ecc51a877c970f1eac3dd8a350f092dfe3f6849f184d) (q (ReplayFast.packedGroup 6 0x1934649849b0b46105c1e583f10a36165462982e708aa27943188b9a8193012c0968d1905fe05f46fd81a509ae3d6c32680c90b0a0d4c2fc8417111a1784010856105ce11544f28f2d0de2227c7ef40c9809604b468c82ff02fa0324381895693cb1ed43188f6892db3dd413c8a1892af012c4ab837d0041255e0258dfb0c9a168c2ca8c710cca232411945f98bf20fc424948c9957221340028021060b0bd418245959b5e2af2064c12d009634646fd8a25034a0234064804b011a0fc406b85950b67108c69144558f5e18c446442e78f5a18c453841a582fa0bfc096804b1a3219340d284550512007404685b30ad629e418682e71c5e001c84f88531a5643ea2d9cebb070634ac11c8e0d02ce25b222ac04b025a19340d2903702fa0bfc68c8a250e0611541a9802106fa2b3c2b085f918e2214c01f870488ab2abc2cf8d2b215215346388171210106960be812d0096346432685b316c60694144801d011a103c20a8853090a3aec791856b0a1e05ac11c41a58e0606941a9802106fa2b3c22a85f890ff1f543f687c90f321e14344876e909f1f543f68b1f0f911a261c886888b6705f4007812d0096346417f8f5b0c9a0fc444685b304e60a2400e808d01ae030c2078071082e108c213885300861aa487d8abd047a05ac2cf8551102e18c43d687b5108b2e4c3d748178bc2362a2d9c5b30e071c0c0d845b3834a0d4c010837d159e124c22ac8530b163aa21a9c01d141e15aa0d2cebb155e0df4422885c82fb04b4025864d09f221b4006835308b2116c01081a502fa084c2ef813d08f606442d2417d825a012c68c864d09f221b41a9844b08b2116c01081a5001a0bfc2d98273197a3b7c0c5817d0b4a2abc09c851b06da05c400b8087047208f422a87af0faa1e3435cca7d1401115623c90a30722205c2f086b90f5a11543da45b39a3219340d284f9109e05f4557887f189e08ec0a98c7086a7012c096864d09f221b40068d1906a6006c0d28957042604f409f8edf022e03fc51285b292af04b41a981a50036012c32684f910da003417f8d1912ae32f476f817d155e04e40b8896d90a620542a64957825a0d4c025864d09f221b40068d19034a13e4427817d155e217443fc087002e199486c485d9a46103a427c01b003e06346a6823b046604e4043812886a7012c096864d09f221b468c83530426177c4278289144a28f407f80f50b67214c2d9484f803a02342078853090a06ac7914353809604b432684f910da34641a9828900420df42fc842710a606ac56781670cbb19941194353825a012c00e83530ad6023427c8d190c9a309c21388530356167c0b3866504710d4e025812d06a614ac71c4353809604b41a98273011a007432684f910da003417f8d19081e38e420b81ab029a3c8c2cf823906da12142a8823d02de177c09c81f5022211e42f0865d0f5e1e3453e88278c62281232ed0a3072219742f081bb194e0b5c318875e902f06ec32ec75b0f161e4c02482ef09b62fb223cc7d50f32329c3b74353811a193427c886d1a320c9651280c9809e03240698c4e85ff012c096864d09da0bfc22c845b064a11e401083530cba32f40c2818b122a167c29d8e2c8cbb205c0438e630a8e1c1400b83830cba245240bc235047634ac0c0891486a7116c276864d16c611ec1a98cbd0fef06142d24479864a012c17f845b08b204b4276864d206e2f7c0108353197a06142d289150b3e11d42a3808708263f1419c800517050d4e68c8353010e216c0948dac86a7313c11d8427029e104c7e28b82864b012c17f845b08b204b4276864d10da003401081a5122a11e40438325025a012c68c82ff08961934276886d001a089c22d845900420d4c33f87f70e9606ec3c4875b0f2a18c402483d10ae51fde793867f0fee1ebc318885d115d1fde35c875f131a1e2235ccc830e7d19fe3dd82791bf90d4e29289b085ff04b4276804b0c9a0bfc1a9801f06fa0a2435c867f0bf2109c4298547159e1c0e0b08c3e8d730df4276864d10da17e421388530a8e06ac56745f9893241a42074353809604b417f83530bf219fc35c80210e06108c21388530d52330a381c64d10761c0c5a580fd020a16ca38dc83b029e05142d947039a5609441c1896c8d7319fc2768d190c9a00845b18feb010e151c42d84bb025224cc7e2823308161214648467f801e13b468c864d07e240dc7f58087004e2a342a3885b00e212ec09489331f8a08cc2058cbd0512061424585a48bf3012c276864d10da003401081a5122a11e42138087081d11e60d284ed0a8e005c0be81011a9a04e21a9c64d162a14947e290b911e60b8c1c1849307e23d3a17fc4ed009602347f5415d8f921fc417f8784825b012c096806305361d0c0ae83110c320bae3d287a901661eaa0aec04b00c60a6c3a1820f0ca2017422d84590896233c33b800d1b6e089c077903905d63e145e48dfb1ee605741a981970fee09cc31487370d9e26841c8884f19922e043ac435397920e448518c7d0c5a274c39b87390d9e1c34832884e82bb40e42e08bc9088a3e140778119047a09640ae8353032e065413986290e6e1cd436787250722428c4278c7d0c5a2ada1a9c5c117920e448518c7d0c5a274c52d87370a3e0bf6367884e85d70bac17e8353030a3d7c16280df18ed0d4e15f82bd01be061c0c08c770a25) (ReplayFast.packedGroup 6 0x846fd845506fa069c2b0859505ea013a0d3d0e51e4e0a74715855b00ae1daa0bec04b0c9a13b40108459009e0d8c0be8acf0a76151c42980df1135013e1be84590b4a06b4152885309310136096804b1a323f24021804f003624dc026815d10fe11540d385510ac63c9c872829d9e020c142a68f2d0dd221a44a041a7825a010c027804d0096057400d89371a32115443f81a71f92193417e84d70cba3c9c14e851b0a420af40fa84750ab60d4c247811102820652290c51b047a3a542c58343045e0654088840b08960d4c2908e2a86a70c1478083530a9a248479645218ab63d021a9cb1f0fd108be1178412853b069c7ae838305390bf60d3864d155e169414ece9521ae1204245871b046501360d3804b0c9a13b40268915031a426a027c12d009634647e480430c9a013c2a8829d02ba003c44682ff1bf60d4c010837d06c6158479382fd09ae15ec2c3803d210e3a5415e81f508ea08cc0a0848f08ab1e340dd8454891f3c0424783050e02141c78085210a9b1e4c1c881bb1f290bf6096804b1a32013c021829d0c9a057400782ff1bf60d4c01085611e4e3c041b1888d0aa205f4567851b05fa0af40fa8475091e1c0428381410465123e78089a1090a21f479744858f861b1c3bf4475a1561fa2182c3050f150bf62c5840a853b012c32684ed12e600340648bdf0ad611641b1817d122a2b3c74a8a9f0a8d05f60d688530815013e096804b1a32010c026815d001e05f417e82ff1bf628940278a6500420bd463888c9053a426a22ac7bd1bc61f3a182c7c511461dda14ec01508460a7217ac37d0c9a30c401e88531476126417a80df21be005a17fcd1b08b620c217ed0a5219905f6025804d1a3219344b98dfb144a05f40278a6500420df42d2859d035a214c2a6829d94760ca4182417d9bf6283c010837d0b2a16720aec64d09f2194c436800c809b012c32684ed12e60034064804d07063a540ae8dad16c905761c18e950a76151c2c9885301be021c67a80aa809b16942ce81ad0a72151c4298e9501be021c0558499093a0afc7fe8041009a11645f840c98c9a08642478ce6808704b40258d190c9a0bfc7ad817d0192010c0ae8563031a064c0c38f011e4e08cc11e8d2b0706108c2fc844b053a135c17e429d9eb619342d3851b053a12120aec04b025a193417f817d0086032468c8f5b02ba06140c5847509ae2f04793868b1e022794173845510c61bc444f86c08d173c043ea8785022a29ba242cef3109d11d6557859f1a5638b46af8011109905767ad804b034a08f4695838313e6112c0ae84d70cba3c0479382fda12e27946ff8ded0ffe0bf439b415d8096069469583830c9a40dc0ae41a5846a08cc043808f20e242020aecf5b009619340d285a50b3a112c0c081a1090a31c41198853047a21841e5815d053b0b9c14e887d21a50a764f28dff0ffe1d4a021c0c902fa04b40258d1905fe010c2a885631e4e2234173845521ca279479789250e6e18c4310896d163d010e064817d025a012c68c82ff1eb60a74225847504e606140c5888d0bc2010c26b8dff0c4611ee4df87368087012c68c888d0896003c7ad864d0b4a167c240847b0a362d8c0218d5f047a16643188dff11d61dd22ccc5e10c46212454e4475853a112c064817d001e04b40258d1905fe3d6c326859909020e0c23a847b0d16007c5b18dcb0086000c7c44043960a01c45468043014a2bca2ccc29d089603240be812d0096346417f8f5b0c9a1664345c4d70cba3c9c4468dff214119760a984850a2516662d2859d030212142c6cc710cb912165738abc853b03240be812d0096346417f864d090a135c14e8273031622342f085990b1a144c22a89e514ee255a2ccc5e104e6324428d85950d52115214ec48509ae032400f82f702fa04b40258d1905fe3d6c51289f30b320e0c7bc829d1e4e223422a8f2f0e5224943188a05082e1a2a502c01f0e36065408c80050672102a4f9c64d0bf2214c0a281a10b46162c1194485819205f4007812d0096346417f864d111a17842428273030a167c28d859508aa255e3a8887d0d533cbc49287370e52178431888051c561882242c04b034a0e0c00d8d190c9a289402986a9084e122c242804300e22d8a354c71b081e021c00b81a10b3e06543328a8702310a76598897f000d069632685a50342214c2fc4109810e1992064c17d05fe04b40258d190c9a37ec0d280c9053a16143548289144a17e421184271a56042478c46a98af600f42c2801d06a60bdc2b580b9061a42944bf8c931a56001c87d8852853b012c09682ff02fa03246fd81a5053a0e0c1be80211a5602346138239084e214c838814d0d52420214ecd190c9a255c14e8289144a1c0c2fc85a30846109c429884d82e23c6214ec64d003a213405c8c930936108c213885307e217743548f1901f20a72426c08d0e0608d4626823b0b460944429884d1cc1255e18690a50b2a34ac2d190b9157606c2064c04b025a37ec0d2864d0192255c2c282890172174424d4957819209cc025812d1a320bfc0be8dfb034a2234144808d017227cc649895710a605ac0b0823893e705f417f812d009634646fd81a5111a032414480b90186007413984d7001e0e0c2c68c27082e109c429848513e61aa402180711e5e314c39487370c6229aa4f9c14d0a25255e2f084d70096))) (q (ReplayFast.packedGroup 6 0x1cd439c870d0dfe069c3db81790f01069e251850682f313844c841779e4e3bf43f987bb0f0a1fc450a814f934637ba0a1c32721510136014804b00860fb41fb84fd0426177c235862b0c862e2c0268273034e050c793814f1e023d6c4db8c9b07220f4439b87350d9e1c940878cc91efe105c225823d081e398c0eb414f9e4e1fb43f9876f072201241e887f119360bc42b9873908ae05e20a1c10b0286064c0c2818f031604dc28c80ff065e153a0a1c28908b602346128c431c71042e7af8ca50512214c22d8814809b00a4025804307da11ac27e82130bbe190c7ad804d021613f41f682130bbe190c793846b0a8a3d543158c9f19361cd43928f7f142208f420b8f1f046a3a7407f808f000e2754167837f022f0cac1a8410b80960fb423584fd0426177c3218f5b009a18ac854804f002a108c1978815209a3f5c209844b0286146c73181d7047a042664f8598809b0fb427e8213122e177a014c0430096013413980291166045c0d3810b029e3bf4084414f8c861094309860f103e08b4425410b8096010c0268117034e00a4459827311b63bf402285e1021625843a8410b82162eb481981bb120a351208bc0290086012c0a7875702ee3dec81082451c1d00a602682730096010c1f684f3053a3bf47e48029008a178408b82fd1936105c39a8fe5184e1c94144801f031645b42fe823d1abe0cfc0028f7105f22bcc07d8087002e0dfc16e8316822f09cc17a81b6808b3bf43f987bb0f322ba43c28d81120a06ec34a84e1022a210426785b105ad00a6025829d1f923bf402184f3009a09cc0d38757045e3c9c17e8417184e0a24028818b022e023c6af804500510bf664d87350e4a2602117c04b009a09cc14e87571f923bf411782f59ebe146c2988c7710a6021c207844b15e608f42cc422f809601340dbc28908b606dc2988e38836f32944298c26834f0fb4004821d1bb60a2400f814282133d545e481090217178431087350e721c943868a9d1ef640841228a510f2d04263f687f30f761e642a98784809b013402580430216053c5c58efd11660e440848f271e02069c4db8c9f07a224d464d41a79e4e1eec3cc87211429042602580430216053c0848153009a2a5c0bbcb8b034e26dc64f8ca71811042e084801b003e013445980430096042c77e8b8b0286384464f85e1072208bc2258177036d08be77e8e111c963c147f2417782a608cc0a9817708461caa0bbca251ac6001c0bb8b291661050e1f684fd001221b410e8d3d09223502085c109003e0134025804307da190c21289870c26183c2188a910896095440f84450d9606e41bf834d045e065408c800505f20c5c26b810b028624943d741438c6a2272085c94f1eb1042602580430216053c02683ed021211140a1802108b20de4512817d000e0bd411a823320d20524429849485eb08f475b8495082e3bf44598bc9034e327c40b41a78f7609e423c417d86f20bcc25b90048287053c0d341098096010c085814f009e008422c8333144a050c0038a730dda04246974143809611646b18ca108463a22085c04d1166010c02581431dfa2e2c0be811b1c22327c2f08391021606de7808f551792326c39b87391fca1c4438681bb14a1042e0db8efd009e008422c8a25021629cc0aa817701e1042e1bc84590bc2001c08582f31ac61c3c650841710a615440a681750c42146c440417d809613f4004886d090e37ec7dd414f87da190c212861304ae207c1bf8860828737ec4c3404d8096010c1f684f3053a013417e800b16c6050c00f8d3d091211fc41d814e82870bf4026804b053a010c279814302360bd40108459144a05f20a1c04b053a050a17ec04d00960a7402184f305fa006c02882ff022e023c014804515e5045e00d801f0662001c08b80f71acd0cc616984bb1882146c4298a3b08963bf4725867f0e6e1cd436787250e960c9442883050eb50c963af83058722332217fc15305fe0c1448f8006860b0cd41698cd11c42107a17fce3716610bf6021804b009a0a74279814305ea008422c8a2505fa0c1407b841105fe130454382dd1d96005a182ca3105f90bfe208866485fb220c40142f5853a069e22d808d0649050e027802108b2050a027c45b141d0136025829d008613cc026804f034e007c17a814f0006023c5798c4d047609c40098853067208ba0a7c33f029e08cc11d8177010e199425e42f5803e054c6e5819105ea247c19f42f594e605dc6b341a789e60a74027811b034d0a762128330834f008422c8a2502fa050e1998477084e050c429417d834e0a7415282d305ba12e40be8006854b36b4260429d9b5a12f20d3c1a7098212ec2088128834f0b4c16e800702ee12f40bececb0a9505de4998ae7025104b608a80c98aae0b5a027c08d0b66309a026c4f300960fb4004886d043a190c026801b1a82120c51280531e7501360da811d01ee2a1c67c813e8087012c096864d0086018c02e829b0e86112c22c845b041e11f4188879f0f3a00843d283cf09b6127c268905316cd010e025812d008601345758247041e075c0278177001a398c11c907109f203220bbc97302ee13e4007404f8c9a083c0278283048e2bac33b80fd020a398c429815f08263f1458a404f848e202415f80e11cc50136021812d009634643268fc9009a09cc141828102fa0574007888d05fe) (q (ReplayFast.packedGroup 6 0x7c00d81a3027a23ec15d42b59c3a085c0eb82b515212266001805290ff0d741b4849a90fb083c597487b89e6218e1f38aec80f300ec10a83eb1d0201e2427c1b103020614119418790ba12ec00f8187109e167242ec4bb159e169c427c3071285213632088649097097432286109007190c308860f0fff10e4633456f83ae34b401d856e8fef09140cc863b19820a4a0bdcc770986041407e817b1c991cae05288be8e3744cc75c44a189421474529470f8eba305c3c3470189421ed2378c2df21011bbe36983c48d972b5c09546c7908226ba360c841096109be15e82c31d2a217c0b980a104dd1aa65a987588d4f06fc4cd468b8b8a1d4233fc3cd0f45124630984910c1d19de3e98c8d0f7919be3e689790f81199e4b587cc80cb0b0403282bc8ccb1a446c8465d93821e92329d0451f3908c611887928c33162c73d45f992161fb22d9c2f9062d165610b8ade8b1b03340ff8cea850f1fcc3cb82430f5108c611882868b0f004c16d8586855f0abc15a8d408b0f0eac67e83b08ae706e485645538f92241c3f6454d97ee103a290c42b0a6a095430a44f1835603fc09f44e9801a04e2268c0fb097912de3e286c70f0112465268c18891f3184309408b811625d2244c7f30f0a26443dd4487a03a1e8a242c0331f82093c0b1823888e71fcc23987b8890711fc6a0448198ae1fea23fc0e7013e028c1d6447d893e295c71e44799f3a3a148804477805a0eba239c76d0fca1ea43778bd088af1eac3dd87e70ede237c3cc44558b1605c449f44318426431a1b7c7b906de1eda213c3310b76049220fcc5f0d491016215910d0c26317c68383b086df0dbc3d943f78b8627321a9c605002d0cfe19882ef0b6e27fa198c2ef022a08040248d991c790c9e42c8b83020e005417143258f3e3bec664875c86230c943d7422d845a1e4a17fd11912b50bf61a3838a85eb1a4c47e42a5908e354a150c2790f750a765d7823a85371e4c143c5670ed108be036800a845b1f3c08584f0837305342958512836f1f541e687e6834b17a42828ff913f905f63228db8821706ec3c9410984f20b5a039c4a9090901ae27e821d1ac9018e1778ca880bb0a0c010404f9d2a0afa026c64d09f221b2021d0211ef500a602580430052018c02e829b0e861164328820f0c321a9c35b831105d500a6025804307da00a40278caf1cfa13dc1c2820f13b2116460182a10099013e02580290ca2010c1f68855009e2bac123820f14da3ac435b82c503ae41c40708e630471013e02580290ca22b5402183ed10aa013c141828100d6008422c83790926126c150841710a603842ef84d700e6146c6528f5480e70424607406b850219441f686b71c4a0a0414188ee809f012c014865100860fb442a8bab00d6013c2a2807308b2116c010810b028600f42e98cfb1d2a108c1a8849d21ea34c20a1c65107da21544b989bc82170dfc2408e95033e2ce400b40738052012c328804307da2eac035804f0a8a111451290ed1d2a2174119808d010e2a2c00b89fb2116001c0be8020809f00a40258bab00d6303c5c5804f0216112c22c802102a6247c0298233047608f45468073131a04c64db876e823330a4675410b8096010c01483ed0ca243b4866410997163f24084810b136e18b41e8839112ba1faa085c7ed0f0a22642394109911a26dc3378a1080d7012c014865100860fb442a84f312e6002c026845908b634f41bf84811d2a0b041198181004101361f6865109e621548768e9510ba0a94119808705a624cc00b8fad17e500a6025804307da00a432684f7070a177c035804d0cce40dc22c8d8680d7042c22d80b909350136026804b00860fb401484f70c9a177c68c838500d60a1c22c845b1a7a042427b8131004216942d3818d0b1901ae27b864d1162116422d84e90a76151c42980870cb2028411a404d8096010c01484f70c9a0e14035804d050e116c085ccbd0fee0a22026c4f71162116c026406b8096010c1f6802909ee19342ef8d19070a013c026828708b234f4035810996c601b432c8423080a348a035c4f7026200842b185a4809b01ac29284e88053012c014804d0212042c08c81431dfa06560bb896f179240840598d7f0f05050e321842504a6184a08cc0290212042c021804b053a050c20881191a56152c66181671abd0466025804300520134084810b0286146c14e81771e4e3bf4279827307da108c1bf82dd06860c5c176840b089604620a1c4f3032904665e48c9b0e6e1cd439c86cf13421c3408c85ab0b82204c26a41199792046408a814311ca1fba0a1c4e102f221ea08ccc1d0f020f2447281e71995042e02588db0232042c0a18d2b0a9e004487d884c8287108c1978e61197a0a240c5851882330c9c085853110a638b40a9850d1cc20a22084c04d0052012c08c81a5047a094c695824f1dfa38447ad810912de3c9c7bf8723110e2854810410988463bf4708832f1aa6050c28d8efd0bc2327c08485fd08961c8c51d8887000e27dc3104143865e354c85f8151000d046602680290096010c1f684f3053a3bf40a184451e4e06540db837f05ba0c8408c800a836f34ac754854a832b12f425d80fd020a0b744ea4119979213cc0258a8f042a004c00a842305ba34a40dc881909760464205851b089637ec30f81950e6a050437f81b7034e1fba0dbcbc90c3e) (ReplayFast.packedGroup 6 0x40e2b7803f000600044e286410c8a190c015825302061bc400588d515e608d441d8bd50a5a172c2e682890976007424088f291ab2714129803f004a297a41dc2530472057c008801502ce110c6ca46f1807e271412980331366075c08285db148e0eb22b7c03f000600040148a651076354c80a8a83172104f601f800104a62354012870519dd00fe4e286410c8600ac129813d007e22142b781d71cc608d413980290c56079e59b8eef0e9e079c2ebc7cb0fa629f42f585571479079e51287690eca1db42e28d8d093e17ac6a3855703ce28f22b7c5cf138915062f585570fb900fe2a0803f1b2a150c2968253027a27140158e6302be173c6db454184a6297c4e2413d807e36544e28253027a22fc2a0803b0ade333c2ed83b389720eca09ec6f1007e3654538813d138a365432085d70a9229de1a683aa8baf202c01d83ac831300ec405413d938a190432286dd0056094c2ed85d707ce07542b7800d01da41c42998159031204f2538c9c5007e36541298d37047202fc2e781d70ade342c1a68a6f8b9a1a92535c3ab075a0d343fa46f1807e36544e28253002a173c2b7403f938a00ac129860714ca33c401f8a4702c62b0201fc6f101da058c01f80a714bf173c0eb403f807e005c0eb8cef0696176425d49c584a6184c52f89c514cb10ac0144a5f84a61844309834f137e000452d8a4b002e31240128bb894b700440538cee938b094c3088613069e26fc6788167148e005c37880a701da33ba015c253042a31cc0ea81d7005200d40158a5b02c6005c4e28611069e184a4e2c253042a075c01a8c73005200ac52d81d501da058c3228a5f003605644058007002e0074320832d1389297e0498af3051208d252dc2531d2e34da4dfc2530c22184c43b88bf0a86027416f80fd02bd249e10787ad0ebe1ebc1ee81f506222e3c36a46398f3a1d844df87bc8a4718e42df852314fd15762278be686ab249c2ae835509a529662f78c0a94af14b45f04821901618521c0c01908d90bfe17f88210701294e36983c294a3045431082d70e6e16e45ff4a4d89ea14b417f826a918706f44614a1b9436134a51eccdf08a62dba518c3950bd6114c4f64a25809228246bb8ba8884f13dc2cd4125884e16dc09248a789f2229a19fc11503f206ec024833f143326746c849fb87da27ea50ac49f170a1bd2502c453191127ee27b8c5893ef10d41d649f392e619445ec820f0bbd1bae26e86ea923f3f9c3f38349123d1c4e1778d430e25166e1f5800915220874241801d003634f42cd8ad91c510466232876f07aa3f9c08c49e38152111a4ecc03b1a2521c64b980e11a3620c400e8870939b1cdc31446a9837e1aa44e683d10ef22e343e949cd939a1d62354c1bf13d61aa44e6cb8d0ed926fe1e88b5281c734f400e8b330926126c05180e2937b0d9c18f44c38ca20fb442a42c98b1602a4261834b059235ac00b49878bc2155c31c84df07a6259422885b713d92606259916e92eb031403b496d89da279a4b2cd5b128125861f18c1492bb113c3ef411982321dba4abc5ad0b7e25924a7c7b30ece3b743d141198f763c5c5048943115d0336066811908ed250e39b86930d9e24da49fc7370d262d7249bca951825249620d87d911ca16fc2cc49219fce1ecc3f087e70b7e09e42cc491f8ede1eec3ea87df019a0f6c22789e30d09245e2298bea8e033dd413c8700921708e411980bf1979241e139823311f709ec80d48ef966a3f6c0f848eb883a2a62472c2790f61237e1c88a5e91b71eec20e87ae91931ebc066876291670904300407d80fa3ef2458ce4f1b02187a451ca2b2086272a44ecc4d1b9208d2433c45906f2124a17ac8af04f20bd439b47fb900e406c31046cb8f221ecc13c88fc8cd717a42f587da8b2b408c00b45158b8e071a23bc04907aa3362238c3eb08ed0e06309853514890dd608a8d9086932acc3ef87e708321f5218cc3d90f820f743b342ff8c860ae6308860f04aa2912157cc731a7e162c7504217883228fa0d1c5bf1ad104ae4c88731100d02f60628460816b005c45f8a5880470fcc0114065842e0024365813c8047008c10b800910ce19ac157806509fa34f418e87fb068a13c400b406589fa008c2ca8009042e01d401588670cd600e405e82af01aa04ac00382cb009600840d182ed019634f409d813d016a0db407f81d311f635340c48f5b002e01941a483810c56145459b8bb317160f3423882fe855f007c011859501aa085c00484fd15220abc15c8e9d176d0b3e3ec813581661f72095c0f5026a008205ec12b0046002410b8075005600e433580bd000e165406a82f30042068c16788fb00d50b3e01185950012085c03a802b007219ac05e800701aa0bcc01081a304ba1914032412b8012085c0118075005600e433580bd000e097443382cf002e03fc0d484fd02550b3e167831d063213ec1ba8e73068e1852011c4fd004519ae10b803501b62b3215ac39111460e7205ec0f504ba3bd2011c3f3042e002415a801d01aa02d46c98023000a371a011c3f3042e0ad406a8acd006a364c00480b5003a34f405e80c30046227409d831d01fe074c17682cb002e19ac1bf83470692417411a85030c2a3c045918f5b166e2e2c5d983cd0722256c353905e856b0ad40158052913b008c167885f002e06a444e48a3956610643ef489d976e)))) (q (q (ReplayFast.packedGroup 6 0xa662c0857d017221e212dc1bf18c62cd2128c0b9018e16042be857b0aa2146c2c58f571136393c11e82730eae09447d086251d2a0a642ef867507d60f9c59b88d519622ec412d86df0c06106c3f08de90f811b7e45b87228ceb0f2c7d08e4f0692205c301833d0e521b0c516825b8c5e1f5a128c25104b60a12312cfe71f4209cc59b89210eae249440b43c58e4222ba1e0c3c1078a113457e460786960eba2f7c03701520eb2280c81f0c8210f468b43db87d6085401c80748387114c3a640e98f8e1f2405987c2819b00a422080cd0c56070c0158417166e237c0748eef07b614043d787cd13ba1d8a280cb370c4a1d3c2e4893519b609e443743db8f1a1d6c3c88a250f1103a601488df0882033459b86410c56070c015841701d21e343cb87910f1e1e241e686850e6e1cec36786e5078631e423680471b9a1e2a074c3db0052110406686410c56070c20b80e90a02237c59b89d68a8308e411980bf05110bf617e8d3c81d3087459b87af0f961f4c0fb85ef0376150450282f509fa00241f980e88b1b155c67f43db843a00a446f8441019a2cdc30386410c56070c015841707b61ebc3e687cb0fa61f442f5868505ea1cd439d80470dae1b941fe8c7906461ef46978df709fa00241f98a81021a01d404f80b48acb36fc39b43db80521d3401484170386033431584410c82237c3a78b3707b61b343708735079a0f0c236804701962a0434286df0f710f6e44885650e9d033601484410056105c1ed892d09f2237c2c680cd0fae1e442e481bb105a2a443e0866f0e321b343f08a5905ca1f8a066c58d03860f6c33a841700521104015886f0052110401586ad1dde25243ad80cd0f1d2526014844100561ab477785c903762efa437c78919021d7a33ac58d0052105c220802b03860f6c49688df09f22a445b986750f5a1e243d88d710b9206ec38c86cd14b21ed417287b68ceb18dc33a878f0f7e17240dd8719169e1f6417287da8ceb1a1439b86c30d9e2a242e4886e8b1b00a40e183db11be1ebc3e687cb0b1a2a4481f86cf0e6e1a122c6c7cd1dde1d8c4c986d50cea1632496c74b07b6070c01484410056105c4968a9116e6237c4dd89970f2e32d44a4878a932f2a443a485c9132d275e0dd85c9169e1d4a4ddc7d70f221f943e085c903760bbc38c84df13761f843f184f5125d24b63a583db038600a4220802b082e237c777882d0e7e24b45878cb4925b2c3c4ee8788905b1e443b38995105a3322312c78f0f621f5c49687648a831ef43e587cd11be2dcc64c89d712cd11a63e6841715221d8c77788df13b90f6e0148b36838700a4220802b082e1d2c10c824d152619141a78aa3088609cc05182c5032e06bc0e1878f0fae2cdc3ee86330aae150439c870d08d21efc5488c810ec9070e3a7844f0e9618940148417088200ac3228a93069e093455182730432110c05182c5035e0f6c39b83930bd62a2c31490f7093e2eb40dd81c287b70f6c1c986cf132518963a5839300521104015864515260d3c1268aa304e6086422180a3058a06bc541876d0eb6155c31981bb0b9217ac2278625169e1cdc3b5871110ee127c3b44a838e9600a420b84410c8a2a4c1a7824d154609cc10c844301460b140d78a9116e62cdc5418737150e1c64545c5eb0c5230e443b8bc8950f1f1c3198540950700ac3678a83150e2a264bc878a950f0e4c0dd85c90bd61c42541c645093e128c88b88770df21f1253cc62f089e3852538c42d0051298e11a8fad013a005a52fc3e313660eb45dd9012839b06ec0e64043848a010a513cf271f05277e546889c856b1b3c36188df16e619bc15a903e921f2b0c4878cc69393055411c49c596a21e8a4d9ce5f1d65234625e84bb020a23424d4c03b086e0eb24d3c7e1089e1f62255c4ab0ea1165657d85fc83170a0c119405d9c92062c02e420b84162cbc42f859492c700ec1d848d589f20fac56d488b88a61f7a442ca2703763bbc735487389ce1e1241ec16103650226107808890770f845de46f199b621cc66f43e99d0a0fa2358ce852215197621a861282ff187c0bf86228bb70e547ca45d9857222fc21d82570c25121622986b0887f083c32885de871740dc83580391116397a172c52d04a7183c25d834b18c904f6309843b1495040e3d8877b13be1f6204ac6930e22127c32e40898f6a2d643d2403f805600fc04a801d1e9a022204ac03f0076025400a8c750716040c0ea902302e2002c30885cb1a79040e01f803b012a00541c58d210ba634f2044c03f007602540198c75005602240038e9d001603e40ea820f1ff604f421583a9166e040c2e786108207146c29a896f12c6298c081413d9ff6184c30a8c7b0bb2146c29a8b3712de258c5448103934e2f2439b873913521a4c386914509b215c204aca47002e29dc30a4089807e00ec63a82d105e60eac523808903aa408c0b8800b0c22172c18e408985a200ac10782131a423fec18e8b0709ae17641b686111496146c7c28ae31bd627243fd403f98ea00ac0eb81db17ea0eb41d78d21148e10fc1688bb901f217640038481003a02548b1402b84a6271432186450c8200fc0008003020604f4015803303ae33bc69085d90bb600541d7848505ca022424081e7803e0a22015c103027a09cc4e288850ade1904321862b0056079a2e2c5c51079150631385410c45) (q (ReplayFast.packedGroup 6 0x18e2217c1830a7e291c41188df04a6149c4898b371e022444053809d0b16146c320837b0636109c52d86ef03ae001400585d505f20c72213c8df166e00d4185823504722bcc139814100420a0c3358f01076e1cdc39a87110dfe06ec3ca8e2b0a0d0ede59b86290ab61edc3f186850fb50c2e78080351f0a378438887170b7a1cdc3698699061639f447d8b950c52188c31b8f9a86173e14777830a868f09ec7db431b806a03345488f851dde0c1c6f087110e2e1cdc369830b864a09ec7db9048860f084c0eb42ab91be244c59b8f01014e028c04e858b082e1924447830706f60c2c00180050bbe296c18d82ab019a0edc777888512410c6e01a82c11cfa017477782391bc23e144928b4910190aae7808035043e01c402380530186348c6f088fb1f0a025438b87370da618a42ad91748307190430786110306005418d8439085e10f41a3859d0556212c56582130bbe0f2c01586410c1e10bc59d8439166e212c47d85510c521cdc36786c31096183c21e8035085e237c21c8b37082e259c4b591830f7a11a43d742ab8c8216742a888df166e105c129842715260aac0d785df167613a43c9877f0f4a07e408a827b1f4e2cd2274c3cb1bc200d424f86e70e6a18a45a48c68884f02a456580cd04cd060e320860f0c2202a411e8253002e319c452881f02ca05bc0b588fb1bc2169c2cf8acf0aa2109c21a8425070a00d446f8b3b030613a404a87370c52145424f85bd0dce1a6437a8df11245145622987d8812b378404a44e9809a13a20c1c183023a15ac0028894884f19042cf85511bc223ec12990f10a6e110c59b83e70bbe07d459d86290e6e1a1c349892d084e08c428a875b18261e22496cde1105e1dc428a877e8a6f1904768804a84a714dc276864104a5203601a879f1e662032492c0350ec62de43b549218eb61e243c7878708a62d4a0c1c1910306167a432c85d10ca12f2385c4e70a3a2644615870a8d4739b400980a31c2d13be27786a2923f0d3c2c58a62917722ec52247f981c234343fc48bb84be388a1f7c0e107de127245bc2010fff045416b45c98c8a097459f868f1495095668a87ff027900d612a874b0b9200d43a148af809208044c9899d16b914ce321886c859314cc164426b809228f201ac0351175089e0028a4e82f7113c47f403582f600d41358226806b085412e81d7006a22fc425422782f6067434582270ada3fec3d988af0f590676279819c915f16b43a583cd08a216a44f6822684d700ac47d868b044e15b47fd874b0b5200a47b08b370e6e1cec34986cf0dca09ac27984f516e619bc8898923135a106451a877a84d71a2c113856d1ff616a401588fb1ec21cdc3498029166e05ec457819d04d62f2423582270ada1d2c2d580ef16ce248a457cb73033b211c05a82650ddd05ee345802b044e15b43a585a902f63fec47d88af033a240a457c8fb0ada3fec2d4894f0d261cdc7b0417b8d163bbc01582270ada16b42d48645119e05ec59b88af174a1d9c3d1827b10ea264a457cb37044e15b43a58633033a416244dc0c708c11aa658186a8909b001442c468b8c86200c43c8265117d089e3aa822704a9139612e89110b1e13940eb42558d161d2a113c2551f9213b4113884d0c9a1adc1c283ed206e083c69080e2909b089c3a585c11f9200a43ef85af0fce213473e846b0ede1e14024847704020454584484d8e9617043dd87e7044e3f2401487df09da247c342873708d61a4c3518a8f170d089e3a585c10f92089c315864d0c9e1f9c3a585c10f7616b42d4827912a5089e3a585c10f923f2401484ed0b5e16ac426876f001a089c1988784909b40dc2358b3712f20bbc3c290410da10956426825490ef183c5ba861084ab13b432085370c1e184412a90751149095629b86410c22183c27688771a32095440f80cd15c121de29b864109da290c6324865830e05a40d8484d8a6e13b442684ba82f726fc2968d1510ee2194054817a90f318443098543148921be0178006908f150c6ac473386d2118238fc4530c511bbe10a8ea48dbf14945b2469b857e0b140c281b28d1f083c6cb42c98a5a21dc30780a9002e05bc1648bf28a6714cc30788470696295a33ac7310c3d02d627980b48c4b1be43e646038dde1c5a2fbc4bb097a140c499857d8c120d8c289457b8c86183a1fdc76d00920f4437841e7803a079a14cc78f0f121e34229841d16e10a1657e8a010f6109460fc857a817f14942948abd0a4e146c2b1850b0ac215f42c08509004202fc05c825105320a141fd87990fda02e413982c503ea15ec10c87848af706ec4a2868f105d0a1611c887905090a662938abd0a5214942b185090ac2008412880b9017e15fc2be857b0a5609cc14c85a90b5a16fc7788e8d007602ac72f87e10c5e254c3e183e70bed0a662938abd0a4a14242b18561004214a412880bf0a160a641fdc23905090a662f080b9018e02fc2c0857d0aa2146c1398283058a07d414c8de10c4a180c39487230d26221c34d86290cea127c3888415043220bc3b8877b07f6253233ac1f5105e08643bf46038bc2146c33a879304863674301862f082e226c3f0467583ea08642a8851b0dbe137433a46df8bc2146c3b882431b3a180c317841711361df233ac49f0cea263c12187328ceb2d0c37e462583ea1e943c382190ee613744a281150e3d) (ReplayFast.packedGroup 6 0x1cc27c84f705560edc091849f072e0c1c13b85eb030600d432086e7084e1bd420b8419167e24c43e04123876e0c1c12989a70245109e129807309ee0aac1db84f9072e0c1c13b85eb1dde109a1dbc07303061904107825d09ca184219dc53d0b1e2294359418380e613dc3a482ab060e0cec01583b70f62060c59d8647085e1f5a1dbc33b076e00ac155830700e613dc26b864108ea191c59b839716e611742344475872e00d43cd81bf093e2cec22983cf1f0d11a624f82ef0e32121420b8d150fc511761cb8035083228bc31b86bf110e25542ae9112876f00ac183807309f2094c1db442f8c6e254a1dbc7a50fb21ed44e086930e6e1a1432387e086770c1c03984f909ae018c081c4530ef61ec43c781bb022a040a155c3070556237a081c1fd0206325218dc3950e990aae183807309ee13e400784d704a622f41558223072a018c3ec87bf0ef61e3c1dd847c85570c1c03984f709f207ae2dd85b7072a1efc3bd83310ec906c603188bd00e606ec09185c700c60c1c27b84f909ae094c18d81b111963c04155830b0dea1cd46998347096d06c603181bb00e60c6c19d81230b8e0c1c27b84f904a619040d883b7082e2cfc18581ea876f094c03984f7060e048c0dd8063063606c419d84f9076d06c65b98b3b04f606c21dbc1bb076e2d7c3bc43b796e6282c0f5cb7303761b345af81ea86370c1c03984f709f2094c68c817d1526183428d852704e60c6a19dc1230b8e01cc7bb869086173c0415586e683d7259c3bb412380c6094c3c9810b04a601cc27c877f03f2045409181eb04e609ec5d587a48247094c03984d709f21dfc08a81f902461f8418387d909ee1f0c34b86d30df1048e68c88cb0f4a1fa413d8b35108625ea081c6950cfa04540914063860e01cc27b84f904a6018c14f8de102061f0c3c5879d0f7e248c2e383950be6127c631410380c60a7c183807309f2094c32081030efe1e943da87d913820bbc34b91270da63c0437c8d79086a1f82081c64104a601cc27c830700c60a7c08182ef093e38f43a041038dea23d418583950f1e040c3d0430b90821ce437e86990df61b4c24f8de11cb62e5421a8d79055619a447d85c71c5618a2031c073060e13dc27c84d704a6237c0318d1906161f3c3de8779207e045417786c10da10c2e32080631a2e105c03984f71a322dcc01a896b0d8a20d401a894700e5018e47d830711be01cc27b84f904a62cec185833b079e018c3bf87a50f6a445c4ce8a3480c7094c03984f9060e237c59d84f706760c2c01a80630ee21e1c3c4913703fa32fa031c3cf00c50cee3e1878b0f3a1ddc46187ac86171f3c3cf87790f1a230c3d743078c823b44014429f8c8214044a842958d9a11da13bc7d90f7e1dec3c787650d121f2a130c27b106508c63d38781115e1daa10fc01d003615aa0c1c7b104ee1e82086c7910f0e0a543c440898f023ca43bb4073821a060c48886410112184c0508a1d04c23a6c68b85270a36094c7c288fb00e63b441d683e707c60fac8728cb1076e1cdc34981a7150901ce6f08f0111f63e1401a802911be1c4437386690e6e1bd441a83b70cb24394039410d8306244432080890c26028450e82611d36345c29f852704a637847c288fb1e02043401a802911be1c4439b821f0cb20eda10fc1830a4e19040448d171f0a3a6c6f082530a7e184c50e810d006a3c0401488df0e221cdc488826111f6087c29983b6843f060c29386410112345c7c28e9b1bc2094c29f8613143a043401a8f010052237c2de86990d1a2444130823d019a225c85188df043e24843568c170ebd04361d683e7076217541f5800d1a020014086421f806a378447841b18f0e1e943d187a10f3a113403141a78462171c3c48edd0eb50336387879e8113087c0c18911014e14fc523882304a6149c489858b011206bc06688fb0556237c01a8253060e3c04217408984a6060c293853f1226208c59b8a4711be087c2c985811222029c04e858b082e14f428d8641034e075c690820f0baa06c400f8d3d0111069e7808b3711be00d40d3829f05560c2c5b990e51742427214fcf0108ba2cdc46f80351a46213c5798239053e0a0c0ac85df004200141e5833b06d60bb4335899a834f378411a823904e605040d38752884f00d45a4431b8cd6439478080350dce1cd418d8f1b134e18a218dc03517410aae75187a70be61f6a10fc1831222029c29f8a471046094c29389130b16105c29e851b166e237c155821f14b61bbc0eb83070112001400585d505d231aa10fc641055616942a881830a7e291c41188df04a6149c4898b371222029c051809d0b1614f428d831b043e109c185801f06ce08d411c81e702b20b1400285d505d20c5a10fc8df1e0200d410f856b0326063457982c1120e3e14217cde108d10c6e46f8b3704a63c0401a8641019a0c6c7c28de116e61c4438b87370da618a413d91128557060c29f8a471046237c129852712262cdc78080351222029c051809d0b16105c29e851b0c820aac2178387003e022410f80cd1f0a378477b815b0e220b044838737076d087e46f8f01006a087c1628474843f237c59b8f01006a087c10d847583ce348c7c28de111f611a659e83b6843f07d410f8475058209cc77b82390282069e2f4855b0c523fe40d3408996e600ac37781d7060e40e404489270e4e))) (q (ReplayFast.packedGroup 6 0xa4019821d0426045c0e9c96122de108487f411780be00cc1098c0f043a04c410c8f5502320124500833a806700a416a805f00663e841958bb30a8a09c47aa8405022e0f9c2ef865503a6105c23a85fa8657017c22e87ec83a70eac1d682db1daa0b443fa802517b2001c0d4800901e703cc09f411780be2ecc7aa8f0f179203a44c38de90fd500ce02f802905aa074c74e80330bbe0fac1f381168067074c02f802905aa00cc32a4117801a151409d80ff1d0a0eec80a83b10c0a001c00b832b022e2c6c1c68a3b212210321ddc3a703ad00ce74e85cd03ae082c01984291182001a16ac1d300520f8c4b0916f0842177c5868ed5004a0eec8118e9d13aa0b5400343bb805245bc2108ed500be19444b083e30a8a09c47aa84051f42303c5ec81bb077610bc205844b0087327c0218598885f2fec511835900122e8a1ddcf551e021fc43f687f31de613642508a2107762e82138c62b16023bf41f1916f043200f42ef41d380be1514014842f07c645bc01e81d30c563bf410c85de83a7017c7aa8f01080a074c3f887ed0fe63bcc26c82711f42303c2508a2107763d12138c029085e017c8b7842112c23f0c1098b0d218e34ac74382db08963dca0e9c05f0a8a00a4217916f007a25842108b0d1daa023401282711f86084c0e990c71a563a1c16d82d508b20034003848d004109c6014842f07c6017c2a2916f007a258421084051eaa08f476a89f3014a3e846078bd9025209c42fe81bb043a05ac39489cb027e26840fb8009199910be11e805f1eaa10145d98b01085e129c7d0847c894f10bc02f8b01176608f47aa8f010052101410984a70fd61fa478d8583130e1cd43e187250dfe0f9c27e86010a0a177c20b83230caa091c18144a78b7e11f62fe84758e4611964438451144d117602f8b011e2e1fcc26c84a10fe110be02f82a58fe61fb426c87f117663d548bf8a16823304643f3428f84f21e22045c08b082a3ecc761408b8006007404540e7858a0af405c8cf280bf017c014408f99724022030c0a502de074c133405f80be24040308b0d0b9a2fd2042c085000d018602f8a6f1201017e1528a6f085605f402f87b7054a190c3d980630f72285c39b8a070ade1e2476a808708ca11d43da405f8ade017c3ca842b00c20fac1d58bf5006e11943f485c7005a0a9432187e300c61fbc315840508a23c047c1873709b21c4c50384a70f8a146c2c3845c80c30a94321805f0fc618ac2b7806300c20f2c1f3828e80bf018c02f875480c310ac881405f854a173415286430c5610ac0be856f00c610141d58bf51daa021c047808d17b2039c232842f00be01845408bfb0816112c7c18737140e268479084758b8e11a628e88d880c325bc2e3851d04f2236448c8c9a80bf2fd42b7842b07563b545ec805f00c20a94321808d02fa021c0738d40885f155403187930e161dc42348f48880b19ac7938f8500c600a4532817d054a18ac321874f085e10141e583eb07ce17a4147c7ef0ed61f145bd8bc908a2137c602828e880b19ac7938f8514ca05f4217802b054a190c3a7802900c60eac5fa8ed5010e023c0468bd901ce119420285e90fde1fa438987c508d3014c5404405880a16d42d885a90bd21fbc3f4878109ce12b41018b8888cb0b8445f845d903e1852217c5e90f6d10162f48794854b2994014841f0c260fac40f82a50809109e32185d887ef1dc4455879485571e240dd83f6831f063c08d417b806a11945d88c4505561e740bd87a087ef1dd445587b68213155c08443df8f121dc45d6827914a10f7613d8bca83bb00d46f081dd07ee18bc19e87a3063228a20eecf4303b90ede31687d2873f18b43ee87c70eda1e5c3d483dd14510ab676d82ad13c63afa19dc6b50f750c1e36183a0855700d47fa429f8eca1aec3b442778efa1f8c71f87e480ff01fc11d4253a08e1daa118c0350fa61de445587d0840f00d41cf41838d5a390c3c44123889e29d2081c75d07be1e8a044c7710ee61dd43be85c70c6e2ec2039c2ef18da259a031c183011201cc27c825309ee003c091822300c60c1c26b81028363114c3bd408983060224183807309ee13e412987cf0f7a1f2c3bc87af093e0bbc71e91270df61e7c3698d190c49060e04482ab060e01cc27b84f904a622f401a87cf0f7a1f2c3bc849f05de38f437a86fb0da61be43e68d191196191c6f0830a8247048c0c186411279060e091802b011201cc27b84f904a61f3c3de87790ec61e7c24f81bf0661048e044807309f2135c091829f0ef21d8c3c68813040e06ec53e88e8824701cc27b8123093e3784155830709f2060c3bd87770ee21d643b982ef07ae01242e385f30c05060e03984f70246127c6f082ab060e04540c187bf0f3a1e2c3b080490be6171c0fc8c6303dd060e091849f1bc2060c198875a8307048c24f8de105560c1c0d8833108a61d92091c07309ee13e412987930efe1f0c19f876881130aac183807309ee13e426b8253072e00d40c183b7024634644658de106161bd419d82770112428c2298b8104610cee091818300e613dc27c800f0c82038410d883107e2346c45d80c50ff1048e1db807303060e5c01a82ab060e13dc3208123084e086c5b9833b1526183c6f084171676463a213c123076e060c1cb82ab00e613dc77784271bc206ec0be8a930f16105c704442784a6) (q (ReplayFast.packedGroup 6 0xf04139812b005e00c4296852508e231a458884150c5a18743cb876d050e263220acde11fde10543c387a108e71074331447198ee14bc74a8a73046a2e0c0418882878321ec292852f18ee04ac217802f006214b428d83c0885f194421b83e307b3037c60643c181de393c58083c10fe61f7c6c087c907b21f9a1e0cb0101de393c1e087970f1e2eb43c5879107b3113c33a897c87831d542e1874f0633261c3df8557033504ae296851b0a4a00c4017812b01de0c6473a8efd11ca155c13c87750f5a045467f82ef13a10c6677e8e4f008a0c6481987890eea0ece0dd81f90ffd0c663aa890507be2144391888711cd04ae09582790e8d04ae292852d10f61d5477e80311c9e146c09542cd87b20c643e642b58f1e28ac3d04291958a1eea144c03707d601c2106c3c312ce2a9a055c43714bd01be055802700dd01f6581875f04021dd202ec0fd01e1012e57d85fa805f00bc025846b0a5e2a3c0188c770a5a149428d805d00fa0554472845302aa39d42ab8efd1c9e3ec439b87350e721b3c392870d062205e406141559dfa393c1fd812b8aae188439a87390e4a1c3406184e102f212243d88ac30f5d030e3c2877915861dea04ec4e10af101f601d843707c60ecc7e0405d805e14bc0258a8f0a5a34ac02e81190062149477e8e4f0a6231dc28d807d046a08cc04e87f5010614344ec8fc1000e00d41a488df1dde12e42fd82cd0e521d3c17686cf078101f6025802f0a5e2a3c2968d2b00ba04642928efd0062393c63b851b04e6079c09581530a1a0a24061807d000e05547e0803b044d055629681190062149477e8e4f0a3612e425a82cd05ee218c113412b805e09cc297804b151e14b469581190a4a3bf40188e4f18ee146c11c809d13b2089a02ec15501fa29cc7b88540805f012c235852f151e34ac29680311c9e14c463b85250a3621f41078aeb006a43bc6db81d709720a4401787f50c5619440038239046a0d24286805d059a2cdc17982b50e521cdc2fd88b081a71eac3c2876f162206fc6c088b6819300d472781f5041e3bf447d846501a6032420e87dd0ef6138409540c990260322095c7dd0ef61e843d885570255034e2fd8a990e521a4c2ab8a38809714b40188e4f18ee149428d846b0096105c2c580a705be075c25c820f0baa3bf447d8aff0eaa119401a85571531012e018853118ee14bc29685250a36012c69384b912c643bc23588df01a6217c10682910ca22cdc777862b064a0f6e3d58785115e1dba192c349166e237c727822720b635b46344291858a0f6c15f4227806a3d841a4888081a700d47278efd11f61194069844b166e089c1b68755085e155c3fd87350e721c9438685fd0ae215d427082910ee9089e24c85cd0929034e01a905b0b321cdc39a823d0d9e1c9437783251ad20c42025c46b0a5a00c47278c770a4a146c0fa8215041e34842ea85d30b9e3bf447d804b13520fec232842f06da038c249849d044e2c94069846288cb2e1c4d2907887f71f4c1fd87dc885f155c3fd87370e6a1ce434987250e1a44842b88ac3085b13843bd404b8a5a149477e88fb0062393c28d811908e63d8439b87350d261c945ca89871b12248c4319120806331dc0208031009629c4302803b09720eb42ea81d8820709cc15f40318a4a1d5463b803100520fac15440318a5a14940208b0100623d8c298851b00523a1421783cb08f22ef4225905b0e6e1a4c081842d08bb2c44681410382061e72224c55716021f9c78b8448885f14c4742852d0a4a01045808be5085e1f9c78b8d8108931f245568d431681110e13d8ec8885f14c40188e8517ca14b429280411602146c216879d130e1e8a216c55717ca201c39a87390e4a1c346ce84871aaa1e2a064c79f0fa631a42f681bf019110563ad8e6f0eb9010629888530082000452f8028808331dc20a8041005200ec4b044158a6214bc3fa896100510106298885318ee103c225802913d2258463b809f0a62214c82680310a5e14b4292851b00822f941f18389093a18ac32888fb015e3d4c3cc8789178e1e1a057cf6320b606ec47d81830e6e228c3498d02806314c463b8087015e00a4742841513d2258452f80311a0e272220ac41518ee021c2988e85082631ec286889b0475105663b80870a623e7401440af98ee021c298842d0a1a105463b80870a5e34ac5798abf004202bc3478448885b12fc85d40af815e14bc0f390a8881b097448d8611014e262445f817110160d3c48988ad08850f6e0c28eb0859310145a382c886ab114c3508cda855300dc21683ac816f086c070883112ea21c203cc039042a003c03c80b704460b8463982a903b102de1ed821507d6270c05b847100a5044e5fd81128337106c53c411395ee340428840b189ba045433d86910dea1cd409080b102260d540cd43c58b923a7a1ddc247127629b475882c4871b04745da43818bd60f121abc3eb00be10ac5fa8037104105fe228862f0d7e224444383570dc229240bf838086573a141d583ad1daa0b6c3fa41d3806613e401483e30c9a177c014821d0426074a16ac4f90432339c32781af07ce235400f85f084e3156c3a9421184260fac01c8d3f04221c240ec40338052017c7aa854504e200cc26b84fd007a45bc5d982d513722f24074897d08ca1c1a16ac05f22de2ecc19581179e022f244b280e88067) (ReplayFast.packedGroup 6 0x87402f835708561a945fa830310160184133803d02d6049c09f800917f50c061088028859b16e426481ee8583080c0dd8279022a20bc16b86950b621b1a15ac0a510150ace63b88d0852f18fc14b42ad9cfa166a037cefd00dd0a6603183c4844300d414c41a78442069a084c63502110a9e2288da8850f128c24242858bd20d1a137c2030fed098601a8666846f06fc13042278bce22ca103c5c11aad024e22d8e388107170c2f140539c82017a003c083000d00b60168006804b009400340038006024a000c00100a507861c88397040d055e3bd841d0ef1033646d87b080df393c6c082a10c41015e0188c770a5e14b4292851b005e012c0378157009e393c02b87990fbe1f546c0845319fe1cdc36789790f92130c3dd82a105ea028402380dd1501015e01a84f500ae1d544b982991c9e00d42ab80cd0f62236c069c4531c29033640287290d0e36ca02bce4f006a015c2618755053203342ab80d30ebe1ec446d866281a72014391888703c1033635c87ae80af393c46f80c300ae194406940c38ec61ef41eb85d680af428c02b827311be00d4069821901be0afc11e8e950b2a1ca4343827b0199015e1fd80c300ae1d841aa876480af243c3df8057037607ec41984df05de0db45548694809f146c292852d18ee00c4017804b00de055c27a852f0c5621b43158efd0432037c0ee804f044e0eda027c0a104e6013c5884227883a18b43cb86630ed907763ee862d0fbd055e580815682f71f7c22687e682af0d2401a8e4f0eae17ec3a5874f0e521b0c1a4812d806a28fa095c95d116101be025806f09ea00bc018853118ee14b4292812b0eaa0fac01b821d075a3abc2ef8e4f16022cdc32a84cd025a1f243f383d3089104b620b851b0b862844391888720b63d84139891e8257012c037802f006214c463b852f0a5a149428d812b085e10dc1f180ab075a29ac05289c90306393c77e80d1056a0e54069412b82560f2c025806f006214b42928b01025a1f943eb8a310f8104b6292852d0062012c0378b0101a22cdc727812b079600bc28d813b025a1ca439186cf110e012c037802f0062149428d861f175a170c18c8d710f8d04ee3ee89870f7d04b653f85c30f2e28c43c5412b809601bc00684f5005e00c463b852d0a4a146c57f84b90256086426685df027604fc7278b01166e0acc15380d114e6170c82d87350e4a234a095c74f0a4a14b4018802f0c7a012c037851b1c9e046459b80d31f6216b439a872514fe04aa069c0d308a604ae142878e81a73ec439b87350d9e1c9410680d307ae1e2c40287ac81a71d6c402875e81a31fcc3ef87c90ede032e1eb8a3080df13d4431404b80de21ec28d8525006200bc2968e4f0256012c03780d10196089c279865112e61adc0fa887b0eaa030c0dd80d301b704b43bd40d399b61cdc39a86930e4a2b0c88f40d189e62c044b9887b014218b43cb876d0fa611cc3ee40a191be1f7c3ea8d030ede1a5c02483d108a6294a037c04b025614b40188e4f005e31dc29785250a3603bc050806f12721e643c28d81037607e408a882f0d2a1a4c420873709a63a44314406f9c9e032c217806f018700d43c78bad11d61e32037c8b5085e393c31087370e6a1a4c392806f01850286025852d0062393c017852516020284065c7990f0a36041d940a18a5a149458080ef009600c4727802f014216ac2e18bad1a9e263a050c52d0a4a2c04077804b0062393c017851b0142188c39b87350e721a4c392870d01961e44037877c819729fc3ee8be90f7d02860188b3680df06ec5af404b825614b4018802f0a6231dc297852504e60f04143806f0096034c16680db1d2a29cc0508b83064e3f1416380cb03ba173c15d40cb871e0d2458080351c9e146c065809701a208dc0a9850b00420dac225815714221fcc3ea87c911fe1f9a0abc72d0dca11b43a740d3809601bc14383c104e604ac017803118ee14b4292865101be077463480d302ae162c55281f502f5055e292852d006200bc1e0806f0256012c13982870ca231dc06f81dd18d214c429783d9079609bc156844b09320e241ac835d02ae1462069ce4f082a034a0abccf7109a055a156c8df19660f6c316841484df007c00d838913090776298852f0a4a3a5453982c1170606cc64e81811f8a1462025c06f050e0f04139812b005e00c42988c770a5e14b4292851b00963a540508af5012e08d2050c1b3030208ca025c27318d2110405080db01be1a6c57a81f50bba06cc00f83890d4612742258417009605ee1cf8b10809700d472780d320b6212402540db806a393c580817a8143110401a8e4f047a278c05080db058607d42ee826f16020d245d880d303ba1e82137c2ad093a0d6c24b40db81de393c0cb81b3003e006c1c480db08c6324a06dc0351602311418080d280df149414380ef078200d4139812b005e00c42988c770a5e14b428d875501b6086c0378325088209bc15f8197047a0c047e34441806a393c315865102f70d245d8817b0f450c9610d8e950b961a6a037c12b043631dc06d8287001e0f04139852d0062393c01785310a5e14944b9844106922cdc46f8b73064a3a5403782bb151a06cc0c08236864b2c0401a8c691f8e35b482d4287878200d4139812b005e00c429685250a3613cc2388c69050e25cc5808bb11f8e19fc192428789e6))))) (q (q (q (ReplayFast.packedGroup 6 0x68c38689b9013a1dfa017c58b001601b41bc837f07da177c0fa806916c600bc18e82f90596038c620804b10f22f72071c0050b16105c28d8a5b1212005c0ed816717ae241c21a8efd0a8a25dc485874508ca0cec1498226805f162c1bf819b01c61114017813d05d21154233419b8b16001416982d114b624245eb81da81c7038c293868b111d038e1bc837f01c621ec02580290822111a071c54508ce11bc19b897680db0fb40cd80690eaa40dc0718203082e01b4022822f00ae303c2f0833b016609e4137877e845f020c2a2420387da080c2ef406d87da177c036820389261274117820280db0fb42ef903700d2038c0fa858b148a109421a843b149621e40b388df006a2f2448382770a82007c00d814f08c601b424d42779e0210143a2827704b604540d840e387da177c034834b06c2124c24d84170146005c1178321063e0b1c0a7835f06ce038c4bb90370eaa10141c8843518ca223a1c8cefd087201121b0c3ed0bbe0e440058d2100da127403483610572109421a8b3b0e8a00d461783de86c301a477e84170eaa0fb4022842308b20d8443f8e4f087314441ef85c30969108e0228efd082e112c72585e10e6a0f7c39285c320ee17fc25a823d11ba2afc010439187da080a1a5c3ed0bbe01a41a58321001634840368755093a126c20b84390866108c1a0844b1dfa00d472784ad008a00542fa84b507be0914697833b020e2b921a5c01307da177c1a58ed90926218403682039666053e1f68d3c80d313dc3268385029e01a400a834d159501a60a7806904060fb427b864d0bbe0e141c88659092601b406b80dd166627ec01082c70cbe151c1744391829e01a41f684f70c9a080c81b838500c600a44f1844700220374565849b072214942168ebb10fe15aa1c8c0111596393c1748c7107220014592801f15a2079c3814391889600d446f846300362afc75d855104ed0d3e00a834f1595053e364864d070a0fb427b85df040631ac036849b06ca112c24e8069006a40dc03180291632393c46f8463000a006c06380c117063aec2a8856b04ee053c2948d2284ef23ec04a89cc80d3080c1f684f70c9a177c1c28277075e01a463542778c9a13dc10183ed0bbe0e1416882db04ee27ec034806d12c23abc24d8391085b007c00d846287233aec43f83371e4615ac2c081610a2d09de62b801f06ce3aea101c3850c9a13dc1f6819b8016038a0a7c3850c9a197c38185a6825b1e243c7828f0ee218c466d89a5105d020e0a78397025a066c0a7812d01060e5c279897300521f5c228820281071d540a78397025a2f2404182079dfa1014014842d0349020e23580290f1e1f6c04187b0833700a43ef414f829e21ec3ea414f89e6053c0cd897310f6081a041c62d04f2020c42489fc840f1d543168bc90fa21ebc28f827913fa0e4439a419b90f61f320a7c755179221ec01480350faa1f2c3e8851f033504b63aa8397072600d40a78633089e04b410187f103762d3a101c7550c6636d4513414f872e00d43aa814f0eae18b420e89e10e46221c672414f872e00d43aa8bc909e610143f187f10c5a25cc20e87b71eea205c122879508d612d2096c397006a0e4c3aa8bc90c66113c20c814f025a289c3f883cd1ad9053e3cc8e33033504b63aa863308d6289c39b873513421c94103878509c23f3a06dc11f00be1014096862b0c8a053c3d8820311ca06ec06d414f825a18ac322874f089e053c336412d823e0e5c01a805f080a04b43eb839304ed04b6319805f080a1244227812d0d7e221c4c54491823e1efc45c81bb03f2086c47280da825b10641cb812c891f10d4321831922d2123c2484527886a190c8b4865d10060d34633451d80561d12286c7250bc911fe1f5847f005a01c2285c04907ae1bc2255ca070955141e32182fe8a0b1414579840f106e104a282c08d107d13ae1eb8d70822f13ac08b450183b2041461e81d689d316344d18a5489cf0bbc1eb8b2c89cb0bbc3d644c9837e1ffa25fc5eb07bf1e243b887970c6a13841ef43f98fda18b43f541a5806a2f2425a8157019a066425f841d1e66204c3e8827913ea147c1fc81a4897f1f6c83286f3170112d625a82791eea273c5b644b59792326c62587370a3e1a4c4d087b70f0207f41c443df8f1224141ef404585420112084c7890ee2241408a8108895b1d147e38c2f1fd22d12253cefd1c961cdc34981ef03da09e45ce4345802e397c24983450755128611e824304661d12149c2410e521cbc3498661147218ec149819909421d62198c78b0eb60cc43b844a1837e20ca24cc0630edd078644881e0892b1fa46e187ea891b1efc2f9911a89131f443de84df0ced121e0fc82010eb5121666387d888fb00a43c68ac30f1d11e63988cfe88eb3c0478d87c312ca1f82238c64d07c6177a224c4f7070a0fb42d385df0883387c071442f80260e0c1a58860882b00f48b743d98222229a1e2c3e7195d0f061b584f900f102c60dd86eb01610ede01481d305a90ece2cf8acf0ad50e7e37a88ed1405043e08786cc872300a401a872514221d3420e874a871f12f4468810501fa02aa1c4c4e1105e16e44d742c18aae138431a82c086d70fac4f34359883611344ed86f886af0f8c6738e7d001e02da1a3cd91064f1bac34843259412257c1ea845112850c66321843507c63912133c3eb0552) (q (ReplayFast.packedGroup 6 0x1d141978119031606947378743020a03f40cc41a581ee04040ccc017010a3e720c5c6710a060ccc22f8cf70ad2144a0a3c5630a26051c772414184ea0c3a071c0e3062104d630f81790c41034e28a83050ed1023e0039028805f001c01a820f005e19440bb80290532237c084808f0e8a034c06dc51508a604d43ef40d3837e09ec3aa882b0c5a2d447a38736805f001c017808f00521d545c58bb3079a2cdc58089d30692237c39a87250e6e1b0c01a839d04c21f543e585230f9d023e0148e4e805f083c3228298800f13cc0178007011e101404180d3041e00a40a08177166e0d2446f80db1dde00d47c187370e6a1b3c3928e3513c241220bbc3ed087d050631586b71601036e3c287f30faa1fc43b787df08a60c144fc8dee81a700a40a0802f011e020c5e4803501b605dc3c6878f1c66107406941778eaa237c5e48405006a06ec11882530376101401a804907a228f43bd88ab0fb505060478405005e00d446f89390f0a1fcc3cc8e3f0fe1023e0148007011e13cc1078d29009612f425d810505ba0b4c42f818b002d023e279808e81b71f7c3f987d50ede1fc467283d10e6e1b0c6434007800e13cc01480db011f015c04740db805e393c01a8bc901b5001e0148006824f1db476e87b881b7049c06d8177040e1f72093c1771dfa1f4c3bc84e10349036e0bb8efd0726107425a8e750c420c1c39b4007800e2f24202802f01b63bf409387df0faa1dbc1e8826a824f00bc77e80db0282070c093417988a623920a0ce7507f5049e003802f1dfa036c202904b0e6e1b3c39a87250622049c0a081570e721c345e4851f02f105063ed841d0fa1049e01a827907f627843e883050ed5001e02584f3097a12ec08280fd02820b7400b82d303ce049c69580070469049e06d807d005e012c27984bb028200a4727800b1dfa1d14093846511f6066428980350aa20d9c1ae8cd7063e0fb45594141805218247eb41278e8a00a47278efd028201f423288fb033209040938a390fa61f74286869083331dd481984c8824f393c01a8241024e055c2ab8cd6824f06644cc40db805e13cc04180db009600a425e84bb05ba0b4c547806d0a0633dc00f860881b700bc04184f3009600a4047c4bd097624cc16e82d300d900be279808f0052049c5e48405005e08bc0d180db04de1d3c46b874a81b700a40178b3709e6023c0938bc9080a08bc0d182fb0eaa412c39c873d0e1a198413b829301b61ebc3bc878d04f207e40cc829681b71d5420c877b0fb6036c3c7429385261d5213bc02f09e6023c01481270eaa0bec13b82938e961f8c3be80db0f21049e093852d126612ec2be851684ef00a40178b37045e068c01a840520961cdc3618a3f0e9509be59b88df04de1f5c3e687670f2233fc414899484df187c4148eef006a187c39d86e508da0e64464422f845e00bc014808f09e619145498bab049a05f417282c90a8622fc139841701462f2459b86290d361cdc10d86c30d263bbc137878d0ace1d8a137c03512d5099641687cc845f00bc014808f006a1d141178bb111be2cdc77782650c661df4457876684cb1e0c457876c805f13cc321871d005d08be27983f3041225cc321802e84132ec43158b610345023e279802b011e082402f408f89e6211c05a8265011e075416f85cf0c25023e2798847016a0994137868b09e600ac117819d011d09be1078645081a075a047c745034601f447d85ed07f63bbc189808e845f049c29685030976182416e82d3003e33dc0364227807231cc1d782db1a55080e10a802907d200e44a58c7283473f9c0318ffa831721bc7d741558dd61bd2084c3ed041e2bac5368247077641c47d78239031603847318d0b0042108443340a992e6086c07082c3057e3b6c0b580170152029424e8c37062a003a04ec1c11cde4032036c5130a2e0d8c19b402f80d201b41bf802f013a0ae44018c650c1e1d146f08dab086a17b40aa810881c7114c3d8409d80d23bf404e802910f62da2064cb290ad1027603487550aae393c0348efd00da0db404e87b10ef623940cc84e113e102760348efd00da0db406487bb0f0a0664270809c8193393c03483ed005e01b41bc837f0bbe07d406483df042a348407188df042a01a477e845319fe1cdc3678311042a1aa43a28d2b034612f425d80fd020a07441698017000e376457982a31d79068e4db83051715038e0348efd07da21ec4d489b7002e114c67f839500921cdc2538a070d9e16bc0df83c90e8a0bb418e86091fee0e6c46c896e819301a477e83ed005e177c0fa80c910f60cec60f8cfe8193170c0e08efd08a633fc39b86931342307c19d80cd0eea12f42fa8389126608f4483409d88f215da017c069005e0fb42ef90370a3601b41bf81f5019202740228c0f0676077c500409d8eaa066c0718507103e10147808549091e0f7c0b3803511be241c04e87211935066e20f802881c71d142f683df01c604f440585ef02ab00d461740e391f62f24247803511be09da064c06910f6012c01a840501060f7c2138c2f0e89027631a82aa805f146c036837f06da0fb42ef81f500d200bc5b190b3000621ec02580290a9603240aa816702e625a2001c51b0a8a153c008817102ce05cc0ed8907013a08cc485854104723dc44bb801b004a3084001409d82623bf43a28465046e0cec14986951ad2) (ReplayFast.packedGroup 6 0x2f3c13b874504f6201c5d887350b5602446d8809d1ea502463a2915506d206f40c681fd0f11016e0148263022e0244175856105ee0c0400a852b070e016c1358ff70a2e405c3a2850314d205940b08137001e3eac11181db0ce625fc7cf413789f2169c2e7813680b70c0408b809105d63a2c2a882630a1e05ac04682df047608e413980c7047a093c2078fa1082e205c78b87ed0f92016c4d18df082d70244175850f17f60cd408b8561060200541c3852b0ac6154413180290e8a09ec40387350e4a05ac1d583af082e06ac7d08fab0776084483b8456835700a47cf80f901e2046c109829282d717342e885d50b4e06ac0b4816b03aa3eaa180c11701220bac745855104c600a47428bdb065e2fec28783b3002e194c30280371dd2112c3a2831316a21e2c1f0873685d7024408b802903d20bac742830104d6102c28886b1073a2c92180c091022e0bac77280291d0a07a43a2827b04c62f3c5fd83b315fe181401b85cd0ba23eac7d08cdd0b3a0eec225851b08ae3fa42cc42eb8a5625dc2898bcf02c2168c2e585a083d300a42b981b915de3b9404384130a0a02941d940918e9e098c22880910fda1f2477987f11eda0f4c26d83c713ea07a44ac409188a23c04202811704c600a41cd809121ca0edc6f687370e6a281c367872505d60c047d08a9d095e3dea175c3e507a60bac1e843e58f5a0c943b043e193421b3c2738df10ed10f4626d876885d7114419284e5165902461cd8451080a045c01484750b7e024417583b789f2339c1db8219035e0dac46a800d0d5d0246048847485d72b746f640919e020b2417586e910d2024425b42eb8b7e0e6c25442c98b7e0e6c56e42a797b2141208bc26317660a9c01981171e1d0a9e1318bb301d20f4c01483d105920fac098832500920cec14182eb1ec609ec17782a6850700a41418015065e395c40a909304d62c2c1b2834d10ae0ec4400802485074334140828300422074199905087a31144014841708520f441da87451c96433413986270c4617846c043d18e761b944d587548593098c01483ab02262fec82842638052018c02f842b048217343528bfb2126104c29a8a6a807f00fc1f3826318ce291c470403f87ce00fa12bc25714ca0b2205fc521002d01fe28b8519157a02fc03f8e8a87770b546738219035e158c1f388d487670ec41d683e717f50e760028d00834b069408080f7017a102400b90131d7904b625d82e105b2024c25e864d07c6087c1748e5f13660eb4774809f02590ba60b78169121608cc14083b2812701b4289837f1d160ba42688092803b0074745439397f206e472f9168872313b42a388d086f33e7c58683718a823dc4119434f809a39f403441039cfa193c27b81771dda083c2f084ef148235b442f80170c463ebc04f8102831b378447d874506d206343c5834f0f590da63b88775069f307c31889ee831b138c177829881831e1406087c8825f0da4231412d90fe118c24b40d78c9a13b45b1801d025a21fc23180d6825b122c051834f025e005a06bc64d09da2d8c00e85df00c621fc24d80210afe063425d84bd01ae0a5c6dd88f281af1d240fa800f0aa2397c1d4816f00e2242c48380471bc21d1403b878501833db4271829880ef07d409681bd0d2207b200ec3f1001e02dc32680630aa2007410f80d706f201dc2e980c10936125c2bf837f1c9e0dc436f84bb1266182428b437f884200a21b8c0630ea21d242a88fa121ca0bbc6f888410e7204d4062863104f2222c31440c5893e1e24435877481830fc400780b701ae112c22d80c7018a03047278071113a23ec3a286290e6e1a4c4d0892306e2012c2fb43719be2270203bc0d70c9a0fc403b83710bbd0de606b864d07e2085481b807706e31614062849a80e7439446f83710c621e143f687c911161f5408a849f079e01ca1b8c7b50f7621143d64363848e33ea0c0c18110790aee140823303020aea1b0c31509350d7e063846286bb177c22085a48697193402b8b150b3a0df43048510833700a41f1864303350cde3268029084225841f183850cb2219c04f814310c10c861fb8796863f021475e431d89f634e2189c745100e1cdc39a8693037a1172188c1bd0e6905ee5b98349006a05ec4ad87d4860f11341ea8aaa85fb10cc61942b987ca3abc01b89b2849b192c12682b9123e184a17cc0391b3e03fc757425d84ba224a09ec64302790ba68138ffc85bf0a0c046823a85b700c45cb814d04710b2e1f088e28593021c28242c79cbe005c16d9168815712ec25e82e101ee0404055801684d303dc0808a5e81e713f410e82a9001200b407980168423339c0318211055200b41348abd002e06ac862424184822402151c5470a76415214cc82f022a43aa121c1c1090e07ec3ac41cb83f624fc5a841bd837a23d412185c303950a5e00a8011088d019627e800900ca007c17e429389f2084400684f084ef3e4411c4275811a20e2137c28120620cbc86641a5834a19c2135cbdb08c2102a120c2411d261a02120d1070c1d08be2108c26840f10ac30a40618e8a3c0c5d885af040e018402f8f490b863c3a103c745119e06667f7900c831705bc1b840618ce206640c5865508562fd40308614831719c428181991e060cbc48082071d0a0eb40c587f51f39081e3a28101020a24320ccc5cd120219c4281871b07d6))) (q (ReplayFast.packedGroup 6 0x18c03a87451bc223ec13385ed1ec2060c39b86870d26069c478407f80a600c4014802710f601fc5d9865506762a44042c325026101fe01480270062014c27e82ad00cb1d1c3a783250e7d014e0188029004e21ec029842b0ea201945198e1080cb00a40298e85003e009c43d842b1f561d140a68fa114e2105c0188abd037201fc4d888110aa23a2c4858403080e046c770823d0252283c76582731d7a00b440b811880a700c4014802707ce00cc00f887b00a6019403a874511f617b47b083df0e8a1cdc39a869313821bac04440758052095c05f40659766303c708833b08a23f8a030c1df05e9014e014802707ce0eb4018801f10f6018c7d5874503d23a2c0468e2f113900c6014802707ce00cc00f887b00a600c40308fab0e8a3a5403283ad050614145ec84f706d5019600f8029004e0f9c019803100a621ec0308fab0e8a3a5413a8e890502008419982731f42105c5388e8517a644c47fb8c0f0aa2146c62387ed04a21e12030c03100a600a401383e70066007c43d83bb099a2ecc22880611d0a06a403281310092072c3a28e9504ea3a2413982810ace008434991310e6e1544313406180a600a4013887b003e0eec5d9845107ce00c426684fd07560eb414190110e8a3d8c82d833304f61cdc39a84810d2606f40048d02806300a401383e70066082c018403388522382018c0530052009c43d83e7041e32bc5d98451040604c400f80330e8a01847b1803080c3308c3f688730fe500c601887370d2608dc100805b8efe02cc3c1403380520f9c1078caf00a621ec1238aeb05063ebc8388e85075208e40b880f919a23e42018c4511ec2416c38a827315d61544838891c803f00a401383e70062007c0198027003e080c014887b00b60e6c1f3832b080a018420b8075042610c4811823d0c021c8c44382710ff501d61cd807d00ea1cdc39a86930e4a17ec2df87b50ed2012473840759bda01d46d28df480c300a41f3832b002a0eac1d68ed505a22c340128d2b029203e41b8401f8052009c43d805b006213dc1f3832b00be10147d08061055a39f41048745003e021420b8117075502167d0839b0bf61c8c4438ded08a237d200fc4f700520f9c00f837b03ce046c3818c4d010a0c5c1688f9102923804765408586f60bcc1b38f910b4205c47654061804e00c427b802907ce0cac008801500be21ec03081ad0c9e339c0058fab0e8a3a5413a80e5033e00841bd89bd0b49018602f8029004e21ec7d0805b073610141f380610e46221c6f6807504f209c4310407588a21eca030c5fb0bfa105c11e9073054e0eb202dc027006213dc02f840500520f9c43d8f170fda3bcc30f873500a21e643758785055a339c08c405184060464019c20f195d00c602f8029004e21ec152840500be00a4013887b176611447c187370d0e281c7aa803317923c040188fa1181e06ec0e484af03f21dfa018c40500be00a443d84511f061cdc3678f5507ce0cac00a820302620c941ea833b12ae083c42f8e1503ae075420b80f907560b447cf40278052016c018805f010a009c28d853b02e6059c0b8816d1e1e01440ea81db0ba6083c62082d906f101465e48f4900a208e43a28311100d01467a4807b00a2110c3a240519e92170c5e48405046609cc7698c470e46105c402836f00a22f6453383ad0b9a175416240518b86101464d87370d262f24623841703760fac1d68bbb004a3b2c08881df03e5009e042803100be016c3388101020a058c0b78091082e009c25d84ed17922ac47a48f0f046606ec2e182730eaa3b4c62386830a3e07240fc8780804f0244042805b0ce20404007816f01f6058c0b48105002a00c402f802909660b641d283a9004e08e475e874500c243c42e78075163a022c02840759c320dac2414061813a3d22013c09100520ea41d2805b05b212cc04286710202003c07d8169020a0054018805f004e409c7c887451762018423f821b00e9018603090f10c9e231c08c4091810a016c33880fb02d20414080803100be00a404884b31daa0b640128f91075a1d146f085cd07d621740cc40858062017c02d80291d0a025c07e8671012212cc76a82e105b2005c3fa8085010e02041d680f70e8a37842e685d507d606640c3886505162b1a07ec05b0062025c0148e8500be146c07e8ed505c20b6425c8a6b002e17342ea83eb010a021c0868117944609aa086c74504f6378403d8405003e3bdc0ad8ac701e204640c181111d9238ac16b40fd8a36016c018809700523a1402f840507620eac2e685d10baa0fac260854d17b2112c22f841318f600841a18339018e02ec0c58005053a0afc3a288fb08ae419c0c190730e7a28ac330810c812f00a4742809701fa104c76a834306a503f60148e8514d617442ea8d29017a18141d88819004a09ac590840a817b0b8425c8d26812f00a433880fd012212cc76a82d9010a2342048cd7b097500c602d8029006219c40488e8502a2334c135832f002e025c01d80fd063e021405e8f9c812f00a402d803101223a14669826b065e054433881a5001e005c49981070a26045c3a28de1026e3e74329913d004e025c7458289033104de3a28bb10b5637842a8800f1616118405e80bb00c60a241898330822f42b4043889b0dd9024602d8029006219c4080810502d2058c07d816f0a26145c40882070aa2) (q (ReplayFast.packedGroup 6 0x139c19f86d10f32210443e83910aa500ee00f862b005200c41208115160221ec1f380510fda0d1c3cc4031803e00a402f803106fe2c040d1803b19ce014c3f38f171de61fc43c284a3022a01fc3b783d500ea21ec02887ed0f3213743758c5080eb1f24271807480ff339c3c2811506d639f426b84ed00f2133c3f681550f31014e02f801f00620dfc58081a30076339c014862f0efa3c4402986f50dfa1a6403f861d010a1d9c1b58e7d09ae13b423a83c10dd61e42042c049040207c203fc05310821ce4018837f003e18bc3f18ba700be2c040148e85034606b42148a71080a18ac314828504e61d14691808d04924212029c01f0c5e00c41bf805f1602068c01d8ce70efa00a460d893109ba1f0443d87e08077017c00f803106fe2c040148e85034606b4214862b0ba217541f583e721e2162c073403180be101400f862b005200c401d8fe71dfa25848b783e303a62c3476a8069011a2fec872840b0896116401080531f8610bc3fa8145034201fc69589070a360204314873713422a147e785bf1e55020677986311f3501fe01e85df03a2073c0ba4053a1ca3e8444682e70c622794020c2ef018900ee00f862b005200ec1d583ad1daa010401e85df041e086c5ec4041805200ec1d583ad161a3b54018805f003e146c2a28a6b19ce05c45758fa117b222341ab8e7d008100ee018805f003e18ac01483e30ba217541f38b0100760ec40298c7b081e104c22f84610176031c5e7856b057e1674052881a80a700a400f862b00be00c41f185d107ce2c0401d83b107d61754533805317b201fc040808d048e0aec01082c5035a005c194837706a10206014801f0c56017c01883e30ba20f9c580803b076240447a68bcf043e167203fc02907d6007c315805f00620f8c2e883e7160200ec1d88bd90baa01fc00a81711a4d01fe28d802907d6007c315805f00620f8c1f38b010baa299c02983b721ca0f2c00b83430816112c03a84750b7e010203ac7c91de61fc43b78049078d01068728f0108ea287c60d403b97f609ac5ed840b06b61ccc568859d02da4322018c05f003e18ac014887b00622c040d184ed06d600ec2ea804107623b541708a6700a6151c42d801702d243c2029c09b010e020456382c5030a0a2a020c03b0baa017c00f8031160213b401481a306d618ac1d384bb1882130429c8547012e062c3fa809f0a9a31ec44d82be8077017c00f8031160213b401481a306d618ac1d583ad0bbe3b541078bd88063017c00f802912c245bc1f189811daa27cc02080990a8e3bf200fc029003e0dfc4b0916f07c600c476a8b0d011a00ec28d8a6b02e605c40b3823300a626045dd89f3004a3b7c0784053880a45bc0cd81d3031e3b2c7c88fcb05a237ec22590e5050237b45fe8f6900a61cda01dc029003e45bc1bf80311daa10141f18961033610544f9804103a600ec0348bfb21ca102c7b4844b1bda0b245fe40538b7e2a12020c099177626cc2688024807700c400f819b03a60652018c029003e45bc1bf819b004e00c401d80411f42303c0dd8053212600cc5fd874509860cec0fb869f047e196a029c031003e009c1bf904d00520f8c8b7819b069a153c0b980530ad214240c98e890605014e00f8027033600c4014916f069a153c0b681730a3600ec0208c0f12c20f8c1bf811315ee130c0798bd91152141422580ae808300a41f1916f1352084c020834d15a6349a020c21300520f8c4d4802706fe41344b0819b082a0544849843f1f3e0cbc07a8e9d1a5a0324136403b8062007c013837f209a00a41f1916f12c2066c01d89a91f86000c0a890931f3e0cbc00b80f901922e62001c34d002e05cc0b881d503ea173c107800306da218201dc031003e009c1bf904d005245bc4b0819b1f42303c6178745045e00840a98ee900660d3400b817305b63a24610819315e100ce1bf904d005208bc0108153004e25840cd815121263d7c46e826f0a260cbc44e818b01920092018c01f004e0dfc826802907c645bc4b0819b10f601044c082e1015619c41c7800f1266062c289856911ba1d146f08f63201a39bc0cc80b707bd009e01483e322de0dfc013804113022eec17086df01560e3c4998092804f00a41f18027009a13e423883370426284a013c02907c645bc01382a9069e00745fc4027805245bc1bf904d18ae0f8c00589fb14262fec4d48bdb1d162c9a00fc029004e21ec1f3801f006600c4029820300ea01fc0428089082e0eac1d682d100763e7c00b8abd029603e40a38efe8113009c01880530e8e00a443d820307ce007c0198075010a01fc08c80890ece1da43ac84510b7e35fc645855103d21d12044c0490052009c43d803100a6080c1f3801f006601d4042807f00fa046413c83250fc21df478885bf1afe07c42a8869103d21c942ac40859766021419d407f8052009c1f3801f0066014c03a803109fa084c2ef865500fe29c47428bd3157a10c481180ff04da05940ec858910220ea42d9407f8052009c1f384fd00a6084c2ef8031003e00cc03a8655040604642f0887b07560eb4168803b1f3e005c55e814b061a3a745cc900f0e8a23ec11e8551022206fc40382d70e6e1cd434989a10d3a07cc114807b081e112c3a381ff0ed216fc24f84d5077e2d5a03ac42b214e06245fa4053806200a401383e70066007c43d805300fe) (ReplayFast.packedGroup 6 0xd1a01ec44b08a6344424b84930f62038406f83831b1d00a60e1827900c6077c010863105ea1d0a010cfa10fda1f7c3cc849f072a06ec63188fc803f3e843f687df0f32127c1ca89c68007004400f80210052393c77e80db0676000c0308c0e800700f400f80291dfa004401080db1c961cdc3678693067609e41f189a900060eb4112813100923b740ff893703e21d141eb811101d20b1c1688f9f01f23b2a001c03d0006007c0148efd0022008406d8e4b0e6a1c9439b86930676393c20b8e5f075201140988c131dba16bc3a2804308623842022c43307c60be410a8079044e30ea021c011061e2dc4382839b03ce18247fb403d8006007c0148efd0022008406d8e4b0e6a1c9439b869306760f8c8b483af082e397c01e80390262012476e81ff1ce21d14218824f1c222dc41cd814d11ba150201ec279181e3e840dd88a10fda1f7c24f8d468007007c0148efd0022008406d8e4b0e6e1a4c1f1851b180200c40b881730006105c02183af007a0cec77e80391e3e01f40988e11009239c45b840438a36004406d83a90c3200f2001c3e3004200a4600803102e605c428d801101b6007c1d5803d044a3c7c001403d9dfa392c39b8a07181e3e84021875511b21fb2018ce5f14ee005a014c02107c627dc3218527086a183c30982b5091d00861f1802113ee190c21a88790e56183a010c87b003e00447278efd004213d423580ab0a36015c5e48fa30269008643d80ef003e3bf40088e4f004200a41ef87550aae04d439b869313420e8c6cd84e509a500a600f8efd0022393c43d83e3135201e428089b300fa0054756810505b202f469681d51f3e1d1447d816500ba06fc036811117920b5a010c87b01de007c77e80111c9e0f8c2e785d3004226a481b82b300522f240138115006100860fa8efd0022393c1ef80450376170c3aa855716fa04d200fc319003e083c10c821b0042004443d8029007624e4019c8b5006500ee3e4876f067e1e62019c01110f600a408a80ef1c9e00c40134029807a014a010c01f04320c64010877f0f0602cc3c24021803e086418c820f181e07d410d8131009200840dd8011022a07bc34886930dd61cdc3ec858d0fd500860dd803d022a00840f7401f80220c64727865107c6177c26b801f179200a478080db0066077401d8395007a215407482ef1282347437d884102621b4c39c82f9079218a47d081e51f2900ce014801f06323d541f186510bbe135c0088e4f01b63e0c25587368053007c1f186510bbe004418c887b09ea003c05b8033127200a4029c7770f061dec06587588053004418c83e30ca2177c43d84f5003e003c05b80331272393c014403391163dca00fc3e30ca2177c26b83190022007c08f803303ba045401d887b001e02dc49c888b1b021f247b6876f072a0f5c50d403b823e135c18c84ff07f20c6400880db022a393c01d88b5009f40046c2403b8632045408f86510c3609ec6c287450dea04243758c0e8067007c08f83e30ca2177c18c8011006613fc165804f15e200ec16787de80770c8c45a8319072a045400880db023e13fc26b8e4f0ca20f8c30f87370e6a1a4c4d086d71b0a133c26983fd0fda00ec20b89b707560c241f7404f822a036c08f84ff09ae393c3288551156a187c09787370d2626846c284cf09a61fb401d89b701c20d84418403b809208041664033803e047c00883191c9e19441f1887b001e02dc014c87b023e177c26b8011022a00a4018c1eb08a63a443df87dd0eca27fc2ab8ff2805321ec45a8027822a187c39b86930d9e268426784d30b6e16e408a82ef041a1d841dc9148803f0c641f18011003e1e0c3c2803d0ef606c4059858d0efe1cdc43d86cf001e1ddc27380b70eb1007e1f186510bbe135c008831910aa13d400f80db116a0f8c32888550632177c27a80e905de004426b8e4f0c3e1cdc34386cf13420f844a084d305f2038405b85b7226e04cc1e482c503c608f40e2401f81d2004472781dd08a60e5417787550c5a155c3f685f9093e1bec4208d1d0da61ce43b783c90c520be40f28fa10bb50046014801f0c5600c4120803b07c6009c77e8011007a215410c80330bbd00f63c1862d0f0900ce00f862b005200c4120803b004e3bf41bf904d07c645bc4c084150ba6044c5fd834d0a9e15a4181817319f50046018803b004e00a408f80110066260427f4033806200ec013801f0c5600a4120811f002203bc1bf8efd007a0f8c4b085df13e610fc0fa88a91426112c0278cb3006618b42ab8de116223db414c40118052007c315803b06fe00c401382411dfa047c01e8115107604c40248201002205dc6078d9100431a4437583f8802300a400f862b00760dfc018802704823bf408f803d107604c410080490596045482683e322de10542e98fd50a36153c22d801102e605b40108003057a33ec60782730e8a36441288691037a1fb201ec3e322de25cc070898109fe0c2424e403b803e18ac014803104822c040d183bb00a200ec1f5821b06d639f4154800f17a62af40a3803d00420eac06a8ddb17863a12028c7850c5e1df201dc029003e18ac01882411602068c1dd803b0c5e3c443b38049040201443e0887b07ce32bc3f0820f068e1e42028c20100920bbc1eb8b7700b100ee00f81a30c5600a4018824116023c5c3b781150092080401d87c909c6)))) (q (q (ReplayFast.packedGroup 6 0x1d943b087550c6a0d52000c0030e96000402687550aae004400188df006a00c43d687bf12e209e42298cff0e6a010c27a846b0a661e2c65d800480871efc07487c3093e0e04246851d0f1500c6000804d0eaa155c001801109be00c413c8179008a1ed424f8f8e80630f3c177804d0eaa155c008874d0bd6114c43a891680030fc4001801100020854018864d0bbe13b40318011008609e40bc87ad0f5e033438c87b48087004403184ed00e6004401a874d08f6336a018c75501de155c02182790061010e46f87b10eea1eb43d78453022a0bbc1e78a1a806318d4018801d8c6a155c08a81fd0dee3a4472a87370d2626841c4400180060044000875501de011c00e81bb0aae011402187750f5a0bbc0fc8298808b09e447d88e50f5a1ebc21383cf1dfa28c200ec8df006a008402288e50bd60072022c49f0089011e25f878e808b155c01a81bb00861ec43d685eb0bb5010e31a82c100631dec3bb83550ef100863da877f05821e4a000c0110006237c01a80631c9e00048728073003a1d443a480210f1e0d543c640218376237c01a849f133d007613c828f0f6a1dd43d681bb0089001615087df0f920d543ea40018c9a018c00783f10006004427685df03ea000442c885b0dbe12f428d800511f600746f08020800b037403183f1000600440028071014e277c2c881e706bd0016002889900362ae4770401d844206ec727907300620632000c3f10c9a13b42ef81f50022018c72780031266007428d80570a7200040c58a8d120e08e46f0802120e6063411080318102272a00ec4ed0c9a000c25d801d02d22b2c0838383000a0b8a000c93307e2193427685df03ea018c007801100ae151c29d80dd020e01c402380011dc21d146f088fb00ee008677980c0803b1934276891512660fc42ef81f500c6000c25d859f05c6154400e8005020e05bc17489071bc20634060400380220f8c001864d004221ec27680310086014c02682a3057212ec25e84d105b205a4016859f01ae0eb2029c0430062000c01084ed08e207d443d864d00c60f8c008800d16c602ac02b8547086e0eb413480a5013e12742c8837d0b26112c2318139157e04443a288fb11de37f43488697037a1b4c02f40438062008443d800300c60f8c008835719ce00ec0298059022a010c3ad878b03d60bbc1de40438022008443d803100060d5c1f18ce700c600ec029805909da11c40fa8e4f0376170c41786910d2606f439b87450086012c3df91590e3d01660d887710eb21ddc2b3899d09cd00ee01d878480a70044010887b0062000c1ab83e319ce09ec3a2804300b2018c72780530daa017c2e1804b0f8a07ac25185bc80bf1e3c3ad84eb0f1501662dc85bb03761e3c3ad878b0ee238ac22984e31a39014e1f1800319ce09ec3a2804306ae00c4010887b00a61e54251833080a71a641f1800319ce0d5c01084ed08e207d443d85c300a61d843bb804906e9014e1f1800319ce09ec3a2804306ae008443d801100c6393c025c1eb05de012c19f914b09461daa025c2ef0eb21e0402483d70946180a021c0310006008427680110696012c36f8933025900c6010800307c626a41c8402180060084029864d071600440318e4f07c6010c21f820f09ae13dc02c811500623ebc0ea907100be1f0c3e4876103d6127c2df820100c204840cb82bd058a09cc05c825b1a1608e43a24061802219ec33c848d101e1d144b4808480bf000c0108053008601641f1843f09ee135c326838b00c6017a018c3e31352000c326801110be096417e8345006203641588df308c5017e08a801103d60bbc02e876f0ed216fc1cf84b080bb0bbc08a804907ae08044ff8c6f0daa16e46514059800600841f18053008610fc27b84d70c9a0e2c4d4801100c6393c3bd81b10efe1e143ac877703d6127c2df83d705de347435382870aa21d141c9878080a713e410984708087000c32680210716018c008806900861dd43bd87850eee1d6413c86310a15010e00180690c9a00841c580430f6a1da409287c28087000c03490e50c9a00841c5801100c61d2424f81eb05de0a4471e85bf1429008600180631f4200840268357069e1d443a4874305de127c00880290eea1dec0d887850c620e541c04029893e1bac2cb40218052397c00180631f42004472783e300420a3467381ad0086002c2298395007a4394020878b226e1d6c3b882ef07ae132a020c1bb048601043b087690eb20116177849f229501060dd80490082127c2de86e70d321b340f784e7022a1dda020c77f067e1f0a01ec4f7070a27ec52e8367029d00865f781830052397c20b800300c63e840088e4f0042010c3c4875f08a60e540dd8d490e2209cc47d86d9136a3132010c0630e8609e47d081bb0042012457e876f0c62351a010c279104e0082014c0110006018c72780291f4200f40268357069e1ed487280410f5900f6008800300c6393c1f183ad0052010c1ca8fa117b200f43c487b503061d7c0dd849f009201142de403d87c60eb45ec80110006018c72783ab0052010c326803d1f42339c3a18395048606ec005801100c6393c02980490ed2127c61a4053837600440318e4f008a1b542de83c9093e0bb417789fb0f8501160dd868d0d32071c0f68b5d047a09cc11a87448087000c1f180110fb21ec43c7835719ce090c57e877b022a) (q (ReplayFast.packedGroup 6 0x1cdc36786450022000459b800b10ee004c00a80b50aca19ba005c0630eaa191445f80570a86028c00582190436094a005c58b0d861a6c27a85df07960e62001c64500023c0459f8417093e15943f040018022000c01a88df0002002c03188cb0e3a10145e48f01001e130c01780270cd208c400e88410eaa094c4b984d7007a38144d781b0807b002c000827304f609343a240278016018c0018001001e130c01788cb1792101438e80110376042c6f0878f0ee21e5c26c824d08a60454139804e803b3c042de83210d1a0732007c00100161c744658f01080a018c32880110006237c01a800f082e291412f86110a3605c4760825d1bca06ec38b8669113e21041d08488801f0004005871d11963c040318bc9080a1944008800311be00d464b857b02fa246c11e851b0e8a3784185827b0b7a381437a868d08962b2428a8f3d14c2375c60b829e8017004400188df003a013408f805b0016003c022803b007a06ec02084e3004d01063df84730ec100f63c580530eb5009e008801d009a002c08f800f008a000c727805b007a009c08a88df006a23143b090a300820bbc02584ed143615441a54027823e00ec7278939004d00f608f8068804f047c0778cb30aae009a005c04d022a047c00e80111c9e0004328800311be00d41f6800b043625cc0708e7d11721d5426b80db181e155c0dd88ab007a0c541f7849b052e10b434d81b308ce278c1618edb068209cc115804f0a2e1fa201ec001001639f4070821b07da013408f801d0ca2000c4188c371bb62a3405482c3030208ea005c05b009a045408f801d0002000c008800b090e00f400380db181e04c40248a19060900f61f6865109ee0e1467489fb007a050c1b282b70935016e026811f003a004472780010ca2000c46f803515921e3402e81bb03f2016c53e800b223e1a4434b86e70da6127c1e487cf05da27ec003405b843639f445c8b8a809b000c3a5801d0002004400188df009a1f7c3bd878f09861efc177805b09ea25cc3b289ff0d9a23d40e6405b89861f640ae8a32809b007400086510006004402684c30ee21e140ab86630eb2086c73e88b900b5013600e87430002017c3e48777083a198c3b08973009a13d4074405f88a625e4021c6cd079e078200ec00300020074030800f008a017c851801111be010c0018001003a01840078045002201a646f845303621efc02987648087010c1064045808a0002030c46b00be000c000801d0022237c0308ce701d2036c1e7806912f10186235805f0006000400e801111be0f2c2e883f1001a018407480db041a01a636688ed11222dfc23580110b8a1212030c20f0ca206bc453813f01d639a408e90cb03222aba02fc0030e95017600180010022237c0078059008b0fc405b401d841e130c674808e8003000c3a58001000b00443a640018002000c01a80110bd60014139827902f223ec02282a1019a00743c486630ebe0d3c819833b1dfa17d470a84f3000e020c11e84a10a36002410e88dd14d206d2022c27911be00d403186430056141c21387b90f121c0415581bb0dce2a4436680e2800b00143a3401d8002000c022833b08d6023a002c5eb0002000c01a8011000a00740228efd011e11ac3ab80db0eaa163420e80b30e6e05045b885f50d9e146c7aa823d01a63a7446e8009071901161f6864d09ee01a410985de803b00142f580010006004400e80450142007c1a7873700dd011600e800500020fb40018035083a01142a885570eaa193427b8385069e0d72022c631188e205c28d8245181e19341a78448803b00140008003006a0044022864d069e1124050851b00ae18c420e801d0ab6311a022c4f30bd61d5477e80070aae188439b87350d9e1c9402281bb1bc21e6423e84530bca146c7198305047a12f43ad88dd01ee0874004811d036901163aa85570bd63bf431087350e6e1a1c00384f30022237c01a8a59003a015c25d82dd05a601b453486dd00d6060c478401d8fe232ec3ca40058bd60004008800311be00d40318643000a1d542ab8635003a18842798007084e1adc39b873505ca2a446f081f50d2629648a0401d800a190c2f580010022000c46f80350aae18d431087370d0e007417f813d1bc2025411e87111522127c116401d8aae17ac31a86210e6e237c01a8f0112561c42002c64300c617ac008800311be00d4345802b04aa1d145e48f01037e114c70240018002004400188df000a01640228115003a1eb43df8761214609e42298085133a0832022c01111be01643bd87592146011200ec0030022237c000800500b2138c029875f0eca09e400e83550eaa18c424c40598ef21d8c3de805389c60172002c0010022000c46f80050e8e09e402987630f9629f456487bd07ae1bc44f58b530c6206ec3a287d500561e32029c2790022000c46f90a300a61d943b487610bd6114c17783550e3232a431586310c6a105c3ad876f1d361d52029d0a300221d34022c04919be010e0f086cc80631fac03187ec800b0004008800311be00d4235800501c61ec43af87af0f121b342298663037629644c68417019a1edc11e8bd4800b11ac0008003002209e400280a10e96428c018875b19761d92018c63104f201246b786f10f1d001623580010022000c46f80630c86109c43c8a4d047a00145648e3a800b09e48518921194e) (ReplayFast.packedGroup 6 0x4c3f38e5b08ee1f243b7802307e6005404740138022000c727800100162c0459b861f0e6e1b3c00983cb0042006c23b83d7176621ec3e0402196e63bbc011808e803700040018b01041e00544db846b0065005669f86170072181c61d40138022000c727800100162c04010400788d621ec003400b841e00440018e4f001632bc1e580150036004c010c1df1479006e00a80010022000c005820f195e0f9c1a483cb1cfa0e543f3876f009211dc37886cd0d9e2c4436b8737048e32aa009c01500020044001800b041e32bc1f38349006a393c59b8013047a091c2ff8e0b0e89004e00d8551002a002c1078caf07ce0f2c32781d50042004c487851b063a41c42894013802a002c1078caf07ce39f41ca80010f9a1d8c009829480430e6c48791568037005400080110006002c1078caf07ce0d241e58e7d09ee193c1ca8b3709de34a4520885f002e3ebc877886f057e0b4c1398be30de23bcc0818a7c802b002c27b820f072a000c000801b09de34a4520801510be005c7d7886f05a62f8c7988ef28037000400880030016083c65783e7069200d41e58e7d0ada0e5472780210fce1dbc3ea8031003611da010c0010022000c1a480351c9e2cdc317833d0ece1f84182801b893e2caa00ac0010022000c1078caf07ce0d241e58e7d09ee193c7278b3708d613bc6948a4110be005c7d790ef10de026415f82d304e62f8c314815f0e6e0f6c361862f04c1002e327820f072a00440018e4f00022cdc00580150c5e1f2472d86d10d9e210439b801b1be218a43f68273162213b412382350bbe3ebc15f806714cd006e0088001166e000c00a862f0f92396c36888410c9e083c2a88ef300360144271811500a6154c3b784ed162a015c1e085df0ffa3bac2ce401b80063db40008011077605ea00ac0010e9d002e00880031c9e000459b800b0f82005430f87370d9e139c33783c10ecd0056327820f0022000c7278001166e15445d380150d9e1cdc4e28623048e06e450682731f5e08d415f809f0fea00941968b26802b1f04273866f0ece0eec03c400b872a00440018e4f00022cdc005861f0e6e1b3c72d87488017193c10783950022000c7278001166e154400587c922b2106c00986cd0dc21cd423b83b512061d843a282730c2e091c15f8b7318fd004e20d80110006393c0008b370e4a1b5c1fe8323164e144443e851b006a29fa005c64f041e0e5400880031c9e000459b8e5b12a61b34139827b0dae1d1440483631276091c03d8ac704661004076816302b20c8c5934009872a00440018e4f00022cdc3cc87911e86106c004800b0f16396c4a986cd0d9e09ec36b87370e8a0ff4091871519560c8c3ca855104962c9a005c56d072a0bec73e875b009211dc1ea86cf147a1bc417886e30abe09fc32b8a7b0d7a0dca004c00100061e643c88c0f175a1e5c38a89870e6a1e2c43d82050f19000e0088001166e018c00185b50b7216ec0dd81bf0e8a00ac3c88bad0f1e1e5c319861f0e6e1b3c4d08e5b08ee1e2c3ad83f30012191410d84cd0bbe135c4c74009800606fc3a2802b037600043c880110f1e16d40318bad166e1e5c319861f0e6e1b0c2d78009042e1e32004c003037e1d1401581bb0022000459b87910b7616d40318bad0f2e18cc30f87370d9e396c3c5804709fa1e3c23b875b001208741f9887b09061e4c00d84e9022206d2001c0111112018c0088001166e000c0d18fb10e6e1a4c367800b006a237c388801303be005200ec9670f7d00561e186cb079a1ebc13c89828027018c01580130002068c00888fb11be2cdc7d887370d26127c3a8846b033a2e544a9892280271d1400888df00022cdc0d18fb10e6e1b3c34980e3112e1aa424f846b01a5002e03180030022000459b81a31f621cdc349800b005600544a787370d9e018c349802b0e8a005409389a10002004459b80130aae0f9426f8c06802b0fac10a822518ea182c157401380c6000443d803e8017018c001801100022cdc0d18fb10e6e1b3c00585ad002a09e414787b31cb6004a00ac0010e9e000c00580630022000459b81a31f621cdc36780150f621e2437c80138b8e004a00ac0030016018c0088001166e068c7d887370d26304c3aa85ad0d9e396c00a801d07ce0084023878f0eb61e4c10e800909fa13a45b5848280430f9c00087550b8e366c010829b0222087400484fd16aa120a00ec7c30b8e3d4a00ac0110002018c59b800303463ec439b86cf001616b472d887b0e91002e03180030015004e3da887b0f59002e0088001166e068c7d8873706361d3c38886cf0002068c0088b370016077c17a8746801f423c1e4400b8022000459b913710f6396c3c5400380c600440008b370c8a003c00a800311be2d34005801d179218a439b8a070d2626843aa88df00260e5423487da802b003c32280630022000459b8035169a002c5e486290e6e1a4c4d0801d002a1d5200ec64500162d340319176802b2f2401a85ab0026171c7a483e710aa13644c7401385361fa424a83eb043637bc3e185df09fa1dfa001c063001e22d4001400f8c8a09cc13d8b9f0e89000e0088001166e381431487370d9e003c1828002801f003c7808b4d1535003e322801100022cdc005903f1e6613cc497400b801e10f452388a50a861842001c6450006003c20b800a801f3b1c307400b872e))) (q (ReplayFast.packedGroup 5 0x23343ea887b1f42033c3f6400f8fce0e540e08e4f166e0bec1e982ef0df232a436787ed0e6e004c01d821919ce003c09540138fce086c007896d0255003e3158b0109da177a005c007000600040058013178a003c580862f19ce1d9c3be8e7d06d61f0427682ef0029003e0ef800e802b00a43f0400f800e170c0088001166e06ec0048395169e00543a785c3072a06ec00880031c9e0f743a2800f0dce1c5c38887350db61ca465b400f872a00440008b37001e1b3439a84c50791003e1ca80110006393c0008b370e4a1b5c2ff83ff047a01ec65582350e6e09cc34986cf001d0056009800b000e170c0048395037600440018e4f0002105c58b841b075a0eac3b38037002a1f8402b8bbb05c201b4016814b002d0056252849f17661aac67386e914061df2009c013000e07ec024800b0b8600241ca81bb000600440008b37160218bc00a83c30d9a1b5466586990fc607bc1dd8f10802b18bc00080031602001c0fd804900160f2c1eb8ce70f820144788887b1b220c9c3f04013800e07ec024800b0b8600241ca81bb0022000c7278001166e2d3c00987e3002a0f5c3e0887b17661f841dd849f1e221b9c3324015872a0f0c51e86cd0daa1b9c34c84c703dd004e2e181bb03f601541ea8bbe8017001c00480110006393c000834900160a3459b8013002a18bc19e866f00861f0200acb73072a0bc400a87cd207e1ef4367835912a61cdc056827d003100565b9874f072a05fc4944013872a015433183f5067a016467380c28017000400880030692001c2e18009072a07041468b37001639f4132801319021d2a009c0011dde004400183491c9e05fc4b587628017001c00887550002000c58083490b8600242c6874b0aca1d3a004c007051a00440018e4f00022cdc3eb87df0b86002446f83490f960f34640817f12d5002600180110fbe00043eb8007166e00243df813b07a60bbc00587d909da0dac3b2800d067e2aac1ec877a8017004400487bf05de00043eb80030fbe04ec003849f09b625942a882d500521dea004c007000600443ef80010fae18bc1468e4f07ce21ec3ec80b30fba39f4673824301621dea003c0030022000459b80090fbe1e3c1078007001621f41c887d9078a127c3eb87bf07820f4c17784db0eca2cb44b286d10aa2210416a8e3d0ef5002e001801100121f7c00087d7166e237c3e583cd0016209400e400b8002004400487d70f960f34001834911be1e3c00387df0c5e393c59b8e7d02061d943ec8305093e043a003c00300221f7c00087d70fba04ec05980070fb10026004800b116a0004001800b1602083c1ca80111c9e2cdc30f87370d9e) (q (ReplayFast.packedGroup 3 0xd41a481b712d61f52004c003000a00043f380110fbe0e540038fe71c9e0a844a987c90f76257c39b800910f6007a002c0010e9e001c3a380030022393c6d287350e4a002c0048005083628dc3a1400980120fac47c400b9b4a00040018011069200d446f87370d8623da004c00100ca001e008800300022cdc00381c10012002c3f3800f002a1dbc0098f6d001a00ec1838111114e2c04068401587960fac1f9803506921f547b6895a801f0004001800b0fce002400381c10022393c00787c900261dbc73e8b0102561cdc361801f10f600d41a48a3f0fa9004e00080030fce0e540dd81c10022393c23b86cd1122) (ReplayFast.packedGroup 0 0x4400080031c9e001c00287e70f76257c39b86c30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1473399 : (runProg 6 (evenMask 217) (s1473399,get4 s1473399 0) p1473399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  intro h2 h60 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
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
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R u2 Z3909 2) u91 91)
  have u43 := (R (R u2 Z3919 2) u107 107)
  have u51 := (R (R u2 Z3927 2) u115 115)
  have u63 := (R (R u2 Z3937 2) u127 127)
  have good : Claims4 f s1473399 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R u27 Z1383 27),Z2302,Z3182⟩,⟨Z610,Z1562,Z2470,Z3545⟩,⟨Z884,(R Z1824 u4 4),Z2700,Z3805⟩,⟨(R u71 Z1139 71),Z2049,Z2889,Z4043⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1428,Z2356,(R u63 (R Z3233 u59 59) 63)⟩,⟨(R u70 Z673 70),Z1619,(R u57 Z2493 57),Z3596⟩,⟨(R Z973 u18 18),Z1851,Z2758,Z3868⟩,⟨Z1193,(R (R Z2142 u10 10) u34 34),Z2908,Z4081⟩⟩,⟨⟨(R Z471 u66 66),Z1485,Z2376,(R u124 Z3301 124)⟩,⟨(R u71 Z727 71),Z1637,(R (R Z2591 u113 113) u122 122),Z3708⟩,⟨Z1004,(R u70 Z1940 70),Z2796,(R u2 Z3905 2)⟩,⟨Z1269,(R (R u43 Z2191 43) u59 59),(R u57 Z2952 57),Z4105⟩⟩,⟨⟨Z556,Z1523,(R (R Z2433 u107 107) u127 127),Z3339⟩,⟨Z784,Z1736,(R u51 Z2654 51),Z3759⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),Z2835,Z4020⟩,⟨(R u27 Z1328 27),Z2260,(R u63 (R u57 Z3106 57) 63),Z4140⟩⟩⟩,⟨⟨⟨Z187,Z1392,Z2317,Z3199⟩,⟨Z618,(R (R Z1585 u91 91) u127 127),Z2475,Z3568⟩,⟨(R Z894 u66 66),Z1837,Z2729,Z3827⟩,⟨(R u71 Z1148 71),(R Z2060 u72 72),Z2893,Z4050⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1451,Z2360,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u70 Z679 70),Z1623,(R Z2563 u18 18),Z3619⟩,⟨Z981,Z1880,Z2782,Z3876⟩,⟨Z1200,Z2161,(R u57 Z2915 57),Z4086⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z1509,Z2381,Z3305⟩,⟨Z735,(R u65 Z1673 65),(R u51 Z2610 51),Z3715⟩,⟨Z1035,(R u70 Z1947 70),Z2802,(R u2 Z3915 2)⟩,⟨(R (R Z1293 u10 10) u18 18),(R (R u43 Z2196 43) u59 59),(R u57 Z2956 57),Z4111⟩⟩,⟨⟨Z567,Z1529,Z2450,Z3386⟩,⟨(R Z790 u72 72),(R Z1744 u66 66),Z2663,Z3775⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),(R (R Z2857 u115 115) u127 127),Z4025⟩,⟨(R u27 Z1339 27),Z2264,(R u63 (R u57 Z3116 57) 63),Z4148⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1415,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z627 u69 69),Z1598,Z2481,Z3574⟩,⟨Z898,Z1842,(R (R Z2747 u113 113) u125 125),Z3833⟩,⟨(R u71 Z1155 71),(R u57 (R u43 Z2067 43) 57),Z2899,Z4055⟩⟩,⟨⟨Z454,Z1468,Z2365,(R u63 Z3268 63)⟩,⟨(R u7 Z704 7),Z1627,(R (R Z2567 u18 18) u34 34),Z3654⟩,⟨Z994,Z1889,Z2786,Z3880⟩,⟨(R Z1210 u72 72),(R (R Z2168 u105 105) u122 122),(R u57 Z2923 57),Z4093⟩⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1513,(R u63 (R u43 Z2388 43) 63),(R u124 Z3309 124)⟩,⟨Z768,Z1721,(R (R u51 Z2618 51) u59 59),Z3721⟩,⟨Z1043,Z1952,Z2806,(R u2 Z3925 2)⟩,⟨Z1309,(R u43 Z2227 43),(R u124 (R u123 Z3086 123) 124),Z4118⟩⟩,⟨⟨Z575,Z1533,Z2460,Z3434⟩,⟨(R (R Z840 u89 89) u113 113),(R u51 (R u43 Z1763 43) 51),Z2686,Z3782⟩,⟨(R u70 Z1102 70),(R (R Z2033 u8 8) u38 38),Z2880,Z4032⟩,⟨(R (R u27 Z1347 27) u59 59),(R u124 Z2268 124),(R u57 Z3123 57),Z4160⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u124 Z1419 124),Z2330,(R u63 Z3219 63)⟩,⟨(R u70 Z664 70),Z1614,Z2485,Z3579⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1847,(R (R Z2752 u113 113) u125 125),Z3840⟩,⟨Z1181,(R Z2138 u34 34),Z2904,Z4061⟩⟩,⟨⟨Z463,(R (R Z1479 u89 89) u125 125),Z2369,Z3278⟩,⟨(R u71 Z720 71),Z1633,Z2586,Z3668⟩,⟨Z1000,(R Z1901 u69 69),Z2791,Z3884⟩,⟨(R Z1215 u72 72),(R u43 Z2179 43),(R u57 Z2927 57),Z4098⟩⟩,⟨⟨(R (R Z551 u4 4) u10 10),Z1518,Z2410,Z3331⟩,⟨Z775,Z1727,(R u51 Z2648 51),Z3737⟩,⟨(R Z1053 u69 69),(R u71 Z1988 71),(R u51 Z2813 51),Z4015⟩,⟨(R (R Z1319 u89 89) u122 122),Z2234,(R u124 Z3096 124),Z4133⟩⟩,⟨⟨Z579,(R u63 (R u27 Z1541 27) 63),Z2465,Z3508⟩,⟨Z876,(R (R (R Z1798 u67 67) u107 107) u115 115),(R u124 Z2691 124),Z3789⟩,⟨(R u7 Z1116 7),Z2042,Z2885,Z4037⟩,⟨(R u27 Z1377 27),Z2278,Z3178,(R u27 Z1377 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1386,Z2304,Z3183⟩,⟨Z612,Z1563,Z2471,Z3563⟩,⟨Z886,(R (R Z1825 u4 4) u34 34),Z2704,Z3806⟩,⟨(R u71 Z1142 71),Z2051,Z2890,Z4044⟩⟩,⟨⟨(R u65 Z396 65),Z1429,Z2357,(R u63 (R Z3234 u59 59) 63)⟩,⟨(R u70 Z674 70),Z1620,(R u57 (R u51 Z2499 51) 57),Z3614⟩,⟨(R (R Z975 u4 4) u18 18),Z1852,Z2764,Z3873⟩,⟨Z1194,(R (R Z2143 u10 10) u34 34),Z2909,Z4082⟩⟩,⟨⟨(R Z472 u66 66),Z1488,Z2377,(R u124 Z3302 124)⟩,⟨(R u71 Z729 71),Z1638,(R (R Z2592 u113 113) u122 122),Z3710⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),(R u70 Z1941 70),Z2797,(R u2 Z3907 2)⟩,⟨(R (R Z1290 u10 10) u18 18),(R (R u43 Z2193 43) u59 59),(R u57 Z2953 57),Z4106⟩⟩,⟨⟨Z561,Z1525,(R (R Z2434 u107 107) u127 127),Z3341⟩,⟨(R Z786 u72 72),(R Z1741 u66 66),(R u51 Z2657 51),Z3760⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),Z2836,Z4021⟩,⟨(R u27 Z1330 27),(R u124 Z2261 124),(R u57 Z3110 57),Z4142⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1412,(R (R Z2323 u105 105) u125 125),Z3200⟩,⟨Z619,(R (R Z1586 u91 91) u127 127),Z2476,Z3569⟩,⟨(R Z895 u66 66),Z1838,Z2730,Z3828⟩,⟨(R u71 Z1150 71),(R Z2061 u72 72),Z2896,Z4051⟩⟩,⟨⟨Z450,Z1456,Z2361,Z3264⟩,⟨Z682,Z1624,(R (R Z2564 u18 18) u34 34),Z3620⟩,⟨Z985,Z1883,Z2783,Z3877⟩,⟨Z1202,(R (R Z2164 u105 105) u122 122),(R u57 Z2916 57),Z4088⟩⟩,⟨⟨Z501,Z1510,Z2382,Z3306⟩,⟨Z739,(R u65 Z1679 65),(R u51 Z2613 51),Z3716⟩,⟨Z1037,(R u70 Z1949 70),Z2803,(R u2 Z3917 2)⟩,⟨(R (R Z1294 u10 10) u18 18),Z2223,(R u124 (R u123 Z3083 123) 124),Z4114⟩⟩,⟨⟨Z569,Z1530,Z2456,Z3390⟩,⟨(R u65 Z821 65),(R Z1745 u66 66),Z2666,Z3776⟩,⟨(R u70 Z1097 70),Z2005,(R (R Z2858 u115 115) u127 127),Z4027⟩,⟨(R (R u27 Z1344 27) u59 59),(R u124 Z2265 124),(R u63 (R u57 Z3117 57) 63),Z4149⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u124 Z1416 124),(R (R Z2327 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z628 u69 69),Z1609,Z2482,Z3575⟩,⟨(R u51 Z905 51),Z1843,(R (R Z2748 u113 113) u125 125),Z3835⟩,⟨(R u71 Z1156 71),(R u57 Z2070 57),Z2901,Z4056⟩⟩,⟨⟨Z457,(R (R Z1476 u89 89) u125 125),Z2366,(R u63 Z3272 63)⟩,⟨(R u7 Z706 7),Z1628,Z2579,Z3656⟩,⟨Z996,Z1892,Z2787,Z3881⟩,⟨(R Z1212 u72 72),(R Z2169 u122 122),(R u57 Z2924 57),Z4094⟩⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1514,(R u63 (R u43 Z2394 43) 63),Z3310⟩,⟨Z769,Z1722,(R (R u51 Z2619 51) u59 59),Z3722⟩,⟨Z1045,(R u7 Z1971 7),(R u51 Z2807 51),(R u2 Z3929 2)⟩,⟨Z1312,(R u43 Z2228 43),(R u124 (R u123 Z3087 123) 124),Z4119⟩⟩,⟨⟨Z576,Z1534,Z2462,Z3437⟩,⟨Z872,Z1773,(R u124 Z2687 124),Z3784⟩,⟨(R u70 Z1103 70),(R (R Z2034 u8 8) u38 38),Z2881,Z4034⟩,⟨(R (R u27 Z1348 27) u59 59),(R u124 Z2269 124),(R u57 Z3124 57),Z4163⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u124 Z1420 124),Z2332,(R u63 Z3220 63)⟩,⟨(R u70 Z667 70),Z1616,Z2486,Z3589⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1848,Z2753,Z3841⟩,⟨(R (R Z1187 u8 8) u22 22),(R (R Z2139 u10 10) u34 34),Z2905,Z4077⟩⟩,⟨⟨Z466,(R (R Z1480 u89 89) u125 125),Z2371,Z3279⟩,⟨(R u71 Z721 71),Z1634,(R (R Z2588 u113 113) u122 122),Z3689⟩,⟨Z1001,(R Z1903 u69 69),Z2792,Z3885⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u43 Z2181 43),(R u57 Z2928 57),Z4100⟩⟩,⟨⟨(R Z552 u4 4),Z1519,Z2412,Z3333⟩,⟨Z777,Z1730,(R u51 Z2650 51),Z3739⟩,⟨(R Z1054 u69 69),(R u71 Z1993 71),(R u63 (R u51 Z2817 51) 63),Z4016⟩,⟨(R (R Z1320 u89 89) u122 122),Z2236,(R u124 Z3097 124),Z4135⟩⟩,⟨⟨Z580,(R u63 (R u27 Z1547 27) 63),Z2466,Z3509⟩,⟨Z878,Z1799,Z2692,Z3791⟩,⟨(R u7 Z1118 7),Z2043,Z2886,Z4039⟩,⟨(R u27 Z1378 27),Z2289,Z3179,(R u27 Z1378 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1387,Z2306,Z3184⟩,⟨Z613,(R (R Z1582 u91 91) u127 127),Z2472,Z3564⟩,⟨Z889,Z1828,Z2721,Z3823⟩,⟨(R u71 Z1144 71),Z2054,Z2891,Z4046⟩⟩,⟨⟨(R u65 Z399 65),Z1430,Z2358,(R u63 Z3235 63)⟩,⟨(R u70 Z676 70),Z1621,Z2541,Z3615⟩,⟨(R Z976 u4 4),(R (R (R Z1874 u5 5) u33 33) u38 38),Z2780,Z3874⟩,⟨Z1196,Z2154,Z2910,Z4083⟩⟩,⟨⟨(R Z473 u66 66),Z1494,Z2378,(R u124 Z3303 124)⟩,⟨(R u71 Z730 71),Z1639,(R u51 Z2606 51),Z3712⟩,⟨Z1032,(R u70 Z1944 70),Z2800,(R u2 Z3911 2)⟩,⟨(R Z1291 u18 18),(R (R u43 Z2194 43) u59 59),(R u57 Z2954 57),Z4108⟩⟩,⟨⟨Z565,Z1526,Z2435,Z3382⟩,⟨(R Z787 u72 72),(R Z1742 u66 66),Z2659,Z3762⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),(R (R Z2853 u115 115) u127 127),Z4023⟩,⟨(R u27 Z1334 27),Z2262,(R u57 Z3111 57),Z4143⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1413,(R Z2324 u105 105),Z3204⟩,⟨Z622,Z1587,Z2477,Z3570⟩,⟨(R Z896 u66 66),Z1839,Z2736,Z3829⟩,⟨(R u71 Z1152 71),(R Z2062 u72 72),Z2897,Z4052⟩⟩,⟨⟨Z451,Z1457,Z2362,(R u63 Z3266 63)⟩,⟨(R u7 Z694 7),Z1625,(R (R Z2565 u18 18) u34 34),Z3652⟩,⟨Z987,Z1884,Z2784,Z3878⟩,⟨Z1204,(R (R Z2166 u105 105) u122 122),(R u57 Z2917 57),Z4090⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1511,(R u43 Z2383 43),(R u124 Z3307 124)⟩,⟨Z758,(R (R Z1687 u105 105) u113 113),(R (R u51 Z2615 51) u59 59),Z3718⟩,⟨Z1039,(R u70 Z1950 70),Z2804,(R u2 Z3921 2)⟩,⟨(R (R Z1295 u10 10) u18 18),(R u43 Z2224 43),(R u124 (R u123 Z3084 123) 124),Z4115⟩⟩,⟨⟨Z570,Z1531,Z2458,Z3432⟩,⟨(R u65 Z824 65),Z1746,(R u124 Z2684 124),Z3778⟩,⟨(R u70 Z1099 70),Z2011,Z2859,Z4028⟩,⟨(R (R u27 Z1345 27) u59 59),(R u124 Z2266 124),(R u63 (R u57 Z3118 57) 63),Z4151⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u124 Z1417 124),(R (R Z2328 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z630 u69 69),Z1610,Z2483,Z3577⟩,⟨(R u51 (R u27 Z907 27) 51),Z1844,(R Z2750 u125 125),Z3837⟩,⟨Z1158,(R u57 (R u43 Z2076 43) 57),Z2902,Z4058⟩⟩,⟨⟨Z459,(R (R Z1477 u89 89) u125 125),Z2367,(R u63 Z3273 63)⟩,⟨(R u71 Z714 71),Z1629,Z2580,Z3658⟩,⟨Z998,Z1895,Z2788,Z3882⟩,⟨(R Z1213 u72 72),(R u43 Z2174 43),(R u57 Z2925 57),Z4095⟩⟩,⟨⟨Z527,Z1516,(R u63 (R u43 Z2399 43) 63),(R Z3314 u127 127)⟩,⟨Z771,Z1724,(R (R u51 Z2620 51) u59 59),Z3724⟩,⟨Z1048,(R u7 Z1976 7),(R u63 Z2808 63),(R u2 Z3931 2)⟩,⟨(R (R Z1317 u89 89) u122 122),(R u43 Z2230 43),(R u124 (R u123 Z3088 123) 124),Z4121⟩⟩,⟨⟨Z577,(R u27 Z1535 27),Z2463,Z3439⟩,⟨Z873,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u124 Z2688 124),Z3786⟩,⟨Z1105,Z2038,Z2883,Z4035⟩,⟨Z1375,(R Z2271 u107 107),Z3158,Z1375⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u124 Z1421 124),Z2335,(R u63 Z3221 63)⟩,⟨(R u70 Z668 70),Z1617,Z2487,Z3591⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1849,Z2754,Z3861⟩,⟨Z1190,(R Z2140 u10 10),Z2906,Z4078⟩⟩,⟨⟨(R Z468 u66 66),Z1481,Z2372,Z3280⟩,⟨(R u71 Z723 71),Z1635,(R (R Z2589 u113 113) u122 122),Z3696⟩,⟨Z1002,(R u70 Z1935 70),Z2793,Z3886⟩,⟨(R u57 Z1223 57),(R u43 Z2183 43),(R (R u57 Z2929 57) u59 59),Z4102⟩⟩,⟨⟨(R (R Z553 u4 4) u10 10),Z1520,(R (R Z2429 u107 107) u127 127),Z3335⟩,⟨Z778,Z1731,(R u51 Z2651 51),Z3756⟩,⟨(R Z1055 u69 69),(R u71 Z1994 71),(R u63 (R u51 Z2823 51) 63),Z4018⟩,⟨(R Z1321 u122 122),Z2238,(R u124 Z3098 124),Z4136⟩⟩,⟨⟨Z607,(R u63 (R u27 Z1552 27) 63),Z2468,Z3512⟩,⟨Z880,(R Z1820 u34 34),(R u124 Z2693 124),Z3792⟩,⟨(R u7 Z1127 7),Z2045,Z2887,Z4040⟩,⟨(R u27 Z1380 27),Z2297,Z3180,(R u27 Z1380 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1389,Z2311,Z3198⟩,⟨Z616,(R (R Z1583 u91 91) u127 127),Z2473,Z3566⟩,⟨(R Z892 u66 66),Z1836,Z2722,Z3826⟩,⟨(R u71 Z1146 71),(R Z2059 u72 72),Z2892,Z4049⟩⟩,⟨⟨(R u65 Z405 65),Z1450,Z2359,(R u63 (R Z3236 u59 59) 63)⟩,⟨(R u70 Z677 70),Z1622,(R Z2562 u34 34),Z3616⟩,⟨(R (R Z977 u4 4) u18 18),Z1879,Z2781,Z3875⟩,⟨Z1198,Z2158,Z2911,Z4085⟩⟩,⟨⟨Z474,Z1508,Z2380,Z3304⟩,⟨(R u71 Z732 71),(R u65 Z1670 65),(R u51 Z2607 51),Z3713⟩,⟨Z1034,(R u70 Z1946 70),Z2801,(R u2 Z3913 2)⟩,⟨(R Z1292 u10 10),(R (R u43 Z2195 43) u59 59),(R u57 Z2955 57),Z4109⟩⟩,⟨⟨Z566,Z1528,Z2437,Z3384⟩,⟨(R Z789 u72 72),(R Z1743 u66 66),Z2660,Z3763⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),(R (R Z2854 u115 115) u127 127),Z4024⟩,⟨(R u27 Z1336 27),(R u124 Z2263 124),(R u57 Z3112 57),Z4145⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u124 Z1414 124),(R (R Z2325 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨Z625,Z1595,Z2479,Z3572⟩,⟨(R Z897 u66 66),Z1841,Z2742,Z3830⟩,⟨(R u71 Z1153 71),(R Z2063 u72 72),Z2898,Z4054⟩⟩,⟨⟨Z453,Z1462,Z2363,(R u63 Z3267 63)⟩,⟨(R u7 Z695 7),Z1626,(R (R Z2566 u18 18) u34 34),Z3653⟩,⟨Z989,Z1886,Z2785,Z3879⟩,⟨Z1207,(R (R Z2167 u105 105) u122 122),(R u57 Z2918 57),Z4091⟩⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z1512,(R u63 Z2385 63),(R u124 Z3308 124)⟩,⟨(R (R Z760 u8 8) u14 14),Z1720,(R (R u51 Z2616 51) u59 59),Z3719⟩,⟨Z1041,(R u70 Z1951 70),Z2805,(R u2 Z3923 2)⟩,⟨Z1307,(R u43 Z2225 43),(R u124 (R u123 Z3085 123) 124),Z4116⟩⟩,⟨⟨Z574,Z1532,Z2459,Z3433⟩,⟨(R u65 Z830 65),(R u51 (R u43 Z1754 43) 51),Z2685,Z3780⟩,⟨(R u70 Z1100 70),Z2028,Z2863,Z4030⟩,⟨(R (R u27 Z1346 27) u59 59),Z2267,(R u57 Z3122 57),Z4158⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1418,Z2329,(R Z3210 u122 122)⟩,⟨(R u70 Z661 70),Z1612,Z2484,Z3578⟩,⟨Z925,Z1846,(R (R Z2751 u113 113) u125 125),Z3839⟩,⟨Z1163,Z2117,Z2903,Z4059⟩⟩,⟨⟨Z460,(R Z1478 u125 125),Z2368,(R u63 Z3274 63)⟩,⟨(R u71 Z717 71),Z1630,Z2583,Z3663⟩,⟨Z999,(R Z1900 u69 69),Z2790,Z3883⟩,⟨(R Z1214 u72 72),(R u43 Z2177 43),(R u57 Z2926 57),Z4097⟩⟩,⟨⟨(R Z550 u10 10),Z1517,(R u63 (R u43 Z2401 43) 63),Z3328⟩,⟨Z772,Z1725,Z2647,Z3735⟩,⟨(R Z1051 u69 69),(R u7 Z1977 7),(R u63 (R u51 Z2811 51) 63),(R u2 Z3935 2)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u43 Z2232 43),(R u124 Z3095 124),Z4132⟩⟩,⟨⟨Z578,(R u63 Z1538 63),Z2464,Z3472⟩,⟨Z875,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u124 Z2690 124),Z3787⟩,⟨Z1110,Z2040,Z2884,Z4036⟩,⟨(R u27 Z1376 27),Z2276,Z3172,(R u27 Z1376 27)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z1422 u91 91),Z2341,(R u63 (R Z3232 u59 59) 63)⟩,⟨(R u70 Z670 70),Z1618,(R u57 (R u51 Z2490 51) 57),Z3593⟩,⟨Z951,Z1850,Z2755,Z3866⟩,⟨Z1191,(R (R Z2141 u10 10) u34 34),Z2907,Z4079⟩⟩,⟨⟨(R Z469 u66 66),Z1482,Z2374,Z3284⟩,⟨(R u71 Z726 71),Z1636,(R Z2590 u113 113),Z3707⟩,⟨Z1003,(R u70 Z1938 70),Z2794,(R u2 Z3903 2)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u43 Z2185 43),(R u57 Z2951 57),Z4104⟩⟩,⟨⟨Z555,Z1522,(R (R Z2431 u107 107) u127 127),Z3337⟩,⟨Z781,Z1733,(R u51 Z2653 51),Z3758⟩,⟨(R Z1056 u69 69),(R u71 Z1997 71),(R u63 (R u51 Z2824 51) 63),Z4019⟩,⟨(R u27 Z1325 27),Z2241,(R u124 (R Z3104 u122 122) 124),Z4138⟩⟩,⟨⟨Z609,(R u63 (R u27 Z1553 27) 63),Z2469,Z3524⟩,⟨Z882,(R (R Z1823 u4 4) u34 34),(R Z2696 u115 115),Z3803⟩,⟨(R u7 Z1130 7),Z2048,Z2888,Z4041⟩,⟨(R u27 Z1381 27),Z2299,Z3181,(R u27 Z1381 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1473399 ok1473399)
