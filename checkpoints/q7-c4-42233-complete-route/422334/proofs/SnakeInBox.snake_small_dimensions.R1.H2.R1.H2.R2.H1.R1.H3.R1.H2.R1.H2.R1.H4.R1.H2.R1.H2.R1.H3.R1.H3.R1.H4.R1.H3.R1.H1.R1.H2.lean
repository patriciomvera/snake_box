import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s1473396 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 128654135607336) (lf 141841429446674) (lf 141841429446674)) (lf 11879702695) (lf 15906611405) (lf 132507192090799)) (node (lf 119309428007061) (lf 35737953443865) (lf 51133398278171) (lf 114852675792889672658419804)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 123710025179345) (lf 3424537)) (node (lf 89464347826477860678582308) (lf 112163609419970) (lf 16175145129) (lf 3490145))) (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 14966972615) (lf 132507192074449)) (node (lf 120407060603027) (lf 94905178115550791936065562) (lf 53332555817037) (lf 1720445433782452286)) (node (lf 1008911880453079192) (lf 106115691405487) (lf 9445746396616225063072) (lf 3211569)) (node (lf 58827831861283) (lf 99135754527527676485877828) (lf 130857655943338) (lf 3457387))) (node (node (node (lf 84672462880915) (lf 128656283091016) (lf 84672462880915) (lf 84672462880915)) (lf 3557187603) (lf 123709085556937) (lf 1007699)) (node (lf 10805813403) (lf 33539064504349) (lf 1135030266232520908) (lf 141304224686305)) (node (lf 55528894308389) (lf 141300197744829) (lf 128108474179749) (lf 3440955)) (node (lf 1053944579064422562) (lf 58829979639883) (lf 132507057873101) (lf 3219847))) (node (node (node (lf 2080563219) (lf 138553498501216) (lf 2080563219) (lf 2080563219)) (lf 3825524759) (lf 1540279456575832086) (lf 17248886969)) (node (lf 6375596059) (lf 139101174472891) (lf 123710025195727) (lf 3547567)) (node (lf 1026919682631073957) (lf 9445602263833815416992) (lf 1908841) (lf 3178833)) (node (lf 12685025453) (lf 6241755211) (lf 8855504637150434525356) (lf 98966247473176)))) (node (node (node (node (lf 13020446866) (lf 105565196386356) (lf 13020446866) (lf 13020446866)) (lf 16040452267) (lf 6376005711) (lf 131407344681134)) (node (lf 7969822190145161576596) (lf 101716973658265) (lf 104576584825607806998102042) (lf 141304224522429)) (node (lf 106113677910173) (lf 4362592315) (lf 141302345490593) (lf 3277083)) (node (lf 97318121808009) (lf 125358017413317) (lf 1925227) (lf 3424613))) (node (node (node (lf 148439304618014) (lf 138550948364346) (lf 148439304618014) (lf 148439304618014)) (lf 132504104607919) (lf 1712209) (lf 132507057660081)) (node (lf 837756402579759250) (lf 105015911211163) (lf 68725718605853) (lf 8658067553)) (node (lf 3422871587) (lf 105565935485086) (lf 811075) (lf 3391797)) (node (lf 129204361732267) (lf 128107132035269) (lf 68726792478821) (lf 3408241))) (node (node (node (lf 1243008891927830546) (lf 1835104) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 1482805) (lf 1008921229322191048) (lf 679987)) (node (lf 10805813397) (lf 35738221977645) (lf 1135030266232406172) (lf 17248952513)) (node (lf 99517145063587) (lf 141300197744817) (lf 1062977070777794724) (lf 3350935)) (node (lf 7315234859) (lf 113813212455107) (lf 130307900350637) (lf 3441021))) (node (node (node (lf 86871620378770) (lf 131957099724906) (lf 86871620378770) (lf 86871620378770)) (lf 1396149973103722518) (lf 6510288969) (lf 8389615723)) (node (lf 10805829787) (lf 139100906021037) (lf 1843297) (lf 3195149)) (node (lf 3154452519) (lf 5033746499) (lf 7584161865) (lf 3424599)) (node (lf 15906349229) (lf 6241755205) (lf 1957999) (lf 125354526933016)))) (node (node (node (node (lf 145140366901257) (lf 125356405981236) (lf 145140366901257) (lf 145140366901257)) (lf 8781505959783715651750) (lf 7449731143) (lf 111225898279995991999184976)) (node (lf 1269787) (lf 12953526441) (lf 122610245001371) (lf 140754468700348)) (node (lf 123708011454623) (lf 532543) (lf 123709890896033) (lf 3309861)) (node (lf 8560118009301034123428) (lf 581699) (lf 109412288176132714901618730) (lf 3408231))) (node (node (node (lf 13825851550) (lf 123158187999296) (lf 13825851550) (lf 13825851550)) (lf 132504104607913) (lf 62128917192781) (lf 9445818464107209818288)) (node (lf 1946378261) (lf 103366643761306) (lf 12839492372788972978204) (lf 8657838145)) (node (lf 11476967587) (lf 35738222010417) (lf 107598678076773038304280644) (lf 3359031)) (node (lf 102816082649251) (lf 8560262142083443769540) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 99516339658901) (lf 2064508) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025196665124454420) (lf 745555) (lf 7852564533)) (node (lf 14832345237) (lf 68723839311901) (lf 794719) (lf 3187075)) (node (lf 99517413531813) (lf 141300197728417) (lf 7449894983) (lf 3473729)) (node (lf 4094009381) (lf 129207314784459) (lf 132507057823949) (lf 3359103))) (node (node (lf 1253401) (lf 3825639465) (lf 15101272265) (lf 1007707)) (node (lf 10671579287) (lf 139101174472885) (lf 106390194929471084095537232) (lf 3326221)) (node (lf 319523) (lf 111063963566275) (lf 13282160193960214593576) (lf 3391835)) (node (lf 4228259887) (lf 13758980293) (lf 7584211023) (lf 98967321215016)))) (node (node (node (node (lf 13423149193) (lf 105565599039546) (lf 13423149193) (lf 13423149193)) (lf 62126769446953) (lf 16040730831) (lf 111225898279994892218925104)) (node (lf 10404224882845128286226) (lf 1531963) (lf 999920078253801626) (lf 1720445434587889758)) (node (lf 123708011454617) (lf 4228341807) (lf 8302034753247350751392) (lf 3195179)) (node (lf 8560118009301034107016) (lf 13826064583) (lf 131407411765419) (lf 3539303))) (node (node (node (lf 82814444134824463330082835) (lf 138551351017536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1080969475564880040) (lf 114912858317001) (lf 958563)) (node (lf 6241394717) (lf 35738222026797) (lf 139103053766861) (lf 70926084087873)) (node (lf 29139809902627) (lf 96718788228421268019740704) (lf 107598678076771388835266596) (lf 3506487)) (node (lf 837765199746654370) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 3539315))) (node (node (node (lf 98966516727957) (lf 138553095848026) (lf 98966516727957) (lf 98966516727957)) (lf 103366442524836) (lf 6376022039) (lf 1908953)) (node (lf 2214846491) (lf 95509714830349899919622172) (lf 6376087631) (lf 3260675)) (node (lf 810742502202319010) (lf 9445602264933595545776) (lf 1612349146718289958) (lf 3293509)) (node (lf 11611234469) (lf 981897982156300482) (lf 139104127590605) (lf 3473791))) (node (node (lf 101715094462601) (lf 3825541145) (lf 123159866572952) (lf 8255135803)) (node (lf 14966579351) (lf 139100905971869) (lf 123710025212121) (lf 3260687)) (node (lf 11678318759) (lf 112713432342723) (lf 15638241481) (lf 3375457)) (node (lf 4228243495) (lf 14832771277) (lf 7449960495) (lf 1376296))))) (node (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 8707854109071898132676) (lf 131957436268750)) (node (lf 101715631349897) (lf 106115288703145) (lf 51133398212635) (lf 114852675792889672658419772)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 123710025179297) (lf 3162395)) (node (lf 89464347826474012186542088) (lf 1026932878649893058) (lf 132506789159081) (lf 3514795))) (node (node (node (lf 13691617436) (lf 125356808634426) (lf 13691617436) (lf 13691617436)) (lf 132503030849709) (lf 16040714439) (lf 132507057856721)) (node (lf 120409073885339) (lf 105016045559979) (lf 68725987057755) (lf 1720442135247568958)) (node (lf 2617548835) (lf 106115691405471) (lf 827491) (lf 3244337)) (node (lf 10994520702001000833058) (lf 99135754527527676485861384) (lf 1941613) (lf 3309933))) (node (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 483379) (lf 132505178579145) (lf 1007667)) (node (lf 10537361557) (lf 68723570860085) (lf 1008927827197264028) (lf 141304224686273)) (node (lf 10773132750418941878306) (lf 106115691389089) (lf 130307497435301) (lf 3522875)) (node (lf 3288703019) (lf 58829979607107) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 188435) (lf 128658162139236) (lf 188435) (lf 188435)) (lf 1396149973103820838) (lf 1540282755513368598) (lf 15638143161)) (node (lf 4228112407) (lf 103916399665325) (lf 123710025195679) (lf 3383707)) (node (lf 1368103) (lf 1597507) (lf 7584161893) (lf 3342673)) (node (lf 15906250925) (lf 7315497035) (lf 9298240007368015970476) (lf 105563317338136)))) (node (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 7449747535) (lf 1974385)) (node (lf 7969822186296669536392) (lf 12416622761) (lf 122610379350219) (lf 139104127525053)) (node (lf 123705863954589) (lf 35738356244511) (lf 123709890961617) (lf 3522847)) (node (lf 101716705222793) (lf 1630279) (lf 59930565173291) (lf 3457381))) (node (node (node (lf 1433759) (lf 109964048269376) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 62128917192783) (lf 132506789224625)) (node (lf 981871590655615122) (lf 104466222637226) (lf 68725987057741) (lf 8658067521)) (node (lf 3422904355) (lf 105015844126878) (lf 811043) (lf 3424565)) (node (lf 102815948431523) (lf 114912455598217) (lf 68727060930661) (lf 3441009))) (node (node (node (lf 86321931657363) (lf 1867876) (lf 86321931657363) (lf 86321931657363)) (lf 93091568025198314593337380) (lf 1080978823360118984) (lf 13651140117477859147826)) (node (lf 12684894365) (lf 35738221977629) (lf 1826911) (lf 17248821441)) (node (lf 125905424130211) (lf 141300197744801) (lf 127558718357668) (lf 3375425)) (node (lf 3288703013) (lf 120410416455883) (lf 139104127639757) (lf 3473789))) (node (node (node (lf 10201784466) (lf 138554169589866) (lf 10201784466) (lf 10201784466)) (lf 1396149972701069334) (lf 6510288921) (lf 8389615707)) (node (lf 10805829783) (lf 139100906021021) (lf 53332690051153) (lf 3244301)) (node (lf 3154452519) (lf 13356277955) (lf 7584161833) (lf 3473751)) (node (lf 8707709976289488486564) (lf 7315497029) (lf 7584211051) (lf 128653061865496)))) (node (node (node (node (lf 110512261243017) (lf 128654940913716) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 7449862223) (lf 111225898279995991999184944)) (node (lf 50031738724379) (lf 12953526425) (lf 122060556427466) (lf 139104060407996)) (node (lf 106113677893785) (lf 4362592303) (lf 123709622460577) (lf 3375401)) (node (lf 8560081976655523119240) (lf 647239) (lf 131407546245323) (lf 3424615))) (node (node (node (lf 1543675923) (lf 125357211287616) (lf 1543675923) (lf 1543675923)) (lf 864788446912544936) (lf 62128917192777) (lf 9445818464106941382832)) (node (lf 4093878299) (lf 104466155389082) (lf 123709890977997) (lf 70926889525345)) (node (lf 11476983971) (lf 96718788228421268288241712) (lf 107598678076773038304280612) (lf 3408183)) (node (lf 129204361715875) (lf 7969930299079227113608) (lf 68727060930605) (lf 3424627))) (node (node (node (lf 85772108734610) (lf 123159932829786) (lf 85772108734610) (lf 85772108734610)) (lf 103916265447573) (lf 680003) (lf 2105577)) (node (lf 14832607389) (lf 68723570810925) (lf 6510338127) (lf 3195139)) (node (lf 125905692598437) (lf 141300197695665) (lf 7449894951) (lf 3522881)) (node (lf 7315234853) (lf 120410416439491) (lf 132507057823917) (lf 3383707))) (node (node (lf 18143619768341) (lf 3825639449) (lf 123709622395033) (lf 1007675)) (node (lf 12819095707) (lf 139101174472877) (lf 106390194929471084095537184) (lf 3162383)) (node (lf 385063) (lf 1613893) (lf 16175145189) (lf 3277149)) (node (lf 7449485359) (lf 14832738507) (lf 7584210991) (lf 102265856147496)))) (node (node (node (node (lf 147339658756124) (lf 109963645616186) (lf 147339658756124) (lf 147339658756124)) (lf 11215908654132681343016) (lf 13893198023) (lf 132507192107241)) (node (lf 10404368998033204142098) (lf 34638710399019) (lf 120960977551514) (lf 1720445434587889726)) (node (lf 864779649745649816) (lf 4228341791) (lf 9445746397716005191840) (lf 3244331)) (node (lf 1400875) (lf 13826056386) (lf 130857723322570) (lf 3211625))) (node (node (node (lf 10134659219) (lf 1638472) (lf 10134659219) (lf 10134659219)) (lf 1080969475564863656) (lf 123709085573321) (lf 958547)) (node (lf 4093878293) (lf 35738222026781) (lf 139103053766813) (lf 17249050865)) (node (lf 55528894275619) (lf 96718788228420168508112928) (lf 107598678076773038304034852) (lf 3522871)) (node (lf 1053937981860438178) (lf 8560262142083443753096) (lf 110016824868412175078228012) (lf 3252619))) (node (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 5570617367) (lf 1908921)) (node (lf 4228128799) (lf 106115557187765) (lf 6376087583) (lf 3416479)) (node (lf 1026915284316102818) (lf 9445602264933595545760) (lf 1612345847780524070) (lf 3424585)) (node (lf 12684992683) (lf 1053955576194228418) (lf 139104127590573) (lf 3506559))) (node (node (lf 101715631349909) (lf 35737953542185) (lf 1794139) (lf 2072701)) (node (lf 14966841503) (lf 7084401006900703232156) (lf 123710025212113) (lf 3424531)) (node (lf 11678310562) (lf 125907571876035) (lf 15638241449) (lf 3408225)) (node (lf 7449468967) (lf 15906513101) (lf 909391) (lf 119858042454056))))) (node (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 1695823) (lf 131957436268718)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 104576584825608357357961290) (lf 114852675792889672658288700)) (node (lf 53330676293657) (lf 9298023808193998979228) (lf 141302345490641) (lf 3195163)) (node (lf 89464347826477860678582280) (lf 125357748953282) (lf 15638012073) (lf 3375461))) (node (node (node (lf 385055) (lf 128655343566906) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 16040845519) (lf 141303419347153)) (node (lf 120409073901723) (lf 105016045559963) (lf 53332555816989) (lf 2105473)) (node (lf 2885984291) (lf 105565935583406) (lf 7181475939) (lf 3309873)) (node (lf 10994736874783114616866) (lf 128106595147973) (lf 62129722712165) (lf 3285391))) (node (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 417827) (lf 132506252353741) (lf 811091)) (node (lf 12684861595) (lf 68723570860077) (lf 1135030266232520860) (lf 141304224555201)) (node (lf 10773348923201055662114) (lf 141300197744825) (lf 129757943210180) (lf 3178813)) (node (lf 3020251173) (lf 12175256455500821782594) (lf 139104127639781) (lf 3391869))) (node (node (node (lf 253975) (lf 131956697071716) (lf 253975) (lf 253975)) (lf 1396149973103820822) (lf 1540282755110715414) (lf 140753059381432)) (node (lf 6375858207) (lf 103916399665309) (lf 123160269275294) (lf 3211529)) (node (lf 2751782947) (lf 4765294659) (lf 7047258185) (lf 3359063)) (node (lf 12684992677) (lf 5436448837) (lf 9298226494919463764140) (lf 1245208)))) (node (node (node (node (lf 40134926082057) (lf 1474612) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 5302214727) (lf 62129722695761)) (node (lf 7969822190145161576584) (lf 12416622745) (lf 122610379350171) (lf 140754468831452)) (node (lf 106113677910169) (lf 4362592315) (lf 123709890961569) (lf 3277089)) (node (lf 128104984289417) (lf 5302198343) (lf 109412288176133265261609034) (lf 3539301))) (node (node (node (lf 1695903) (lf 1572928) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 53331750395977) (lf 9445818464107210014928)) (node (lf 1286173) (lf 104466222637210) (lf 68725987057693) (lf 8657969249)) (node (lf 6644129827) (lf 1581121) (lf 7181459523) (lf 3473717)) (node (lf 129204227498147) (lf 128107668906181) (lf 62129722662989) (lf 3457393))) (node (node (node (lf 99516071190675) (lf 1917034) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025198314593337364) (lf 1080987069898670284) (lf 8389566565)) (node (lf 14832378013) (lf 68723839311925) (lf 6510338139) (lf 141303419248833)) (node (lf 99517413499043) (lf 141300197728441) (lf 129757741613220) (lf 3408193)) (node (lf 4094042157) (lf 120410282221763) (lf 139104127639725) (lf 3506557))) (node (node (node (lf 10604445847) (lf 138554572243056) (lf 10604445847) (lf 10604445847)) (lf 1515577) (lf 5973286937) (lf 8389615675)) (node (lf 12819112095) (lf 106115557138605) (lf 53332555800657) (lf 3260685)) (node (lf 335911) (lf 13624713411) (lf 7047028777) (lf 3490135)) (node (lf 1433647) (lf 7315628109) (lf 7584211051) (lf 131951596797976)))) (node (node (node (node (lf 11275534473) (lf 131953475846196) (lf 11275534473) (lf 11275534473)) (lf 62126769446959) (lf 14027448523) (lf 111225898279995991998988336)) (node (lf 50031738740763) (lf 12416524441) (lf 999920078253801626) (lf 1153060608667254972)) (node (lf 123705863938201) (lf 4362592287) (lf 141302345375905) (lf 3457321)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 131407546245291) (lf 3457383))) (node (node (node (lf 1812111379) (lf 128655746220096) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328744) (lf 12396644407632502292552) (lf 9445818463007429755056)) (node (lf 6241361947) (lf 1548349) (lf 139103322218715) (lf 70926889525313)) (node (lf 93469629776035) (lf 96718788228421268288241696) (lf 107598382910851810972958756) (lf 3424567)) (node (lf 129205167055019) (lf 8560226109437932765320) (lf 68726792429645) (lf 3473779))) (node (node (node (lf 98966248267922) (lf 125358956118106) (lf 98966248267922) (lf 98966248267922)) (lf 101716973625493) (lf 679955) (lf 2105561)) (node (lf 8117414157133615939732) (lf 68723570810909) (lf 6510338079) (lf 3219847)) (node (lf 125906229469349) (lf 141300197630113) (lf 6644359207) (lf 3547567)) (node (lf 7315365933) (lf 129207314800843) (lf 139104396091597) (lf 3408255))) (node (node (lf 31337759285257) (lf 4362543145) (lf 15101272217) (lf 8255266907)) (node (lf 14966579355) (lf 139101174472861) (lf 106390194929471084095471648) (lf 3211535)) (node (lf 96218610196643) (lf 55530505183301) (lf 132506789388489) (lf 3342685)) (node (lf 3154468903) (lf 15906480331) (lf 7584210991) (lf 105564391079976)))) (node (node (node (node (lf 1417373) (lf 1523770) (lf 1417373) (lf 1417373)) (lf 11216124826914795126824) (lf 14966972619) (lf 141303419363565)) (node (lf 120407194837147) (lf 94905178124558541550665770) (lf 122060489179290) (lf 1720445434587758654)) (node (lf 1008894837821505688) (lf 516143) (lf 9445746397716005126304) (lf 3309867)) (node (lf 58827831877675) (lf 1646665) (lf 130857723322538) (lf 3391851))) (node (node (node (lf 10403094675) (lf 119860189937736) (lf 10403094675) (lf 10403094675)) (lf 434227) (lf 132505178595529) (lf 958515)) (node (lf 6241361941) (lf 68723839311931) (lf 139103322218701) (lf 17249050849)) (node (lf 29140078370853) (lf 106115691421881) (lf 130307766132933) (lf 3359035)) (node (lf 1053944579064430763) (lf 1663051) (lf 132507057873125) (lf 3449251))) (node (node (node (lf 2080579607) (lf 128657893703776) (lf 2080579607) (lf 2080579607)) (lf 101167217803412) (lf 1540282755513466950) (lf 1777849)) (node (lf 6375612447) (lf 106115557187757) (lf 778319) (lf 3449251)) (node (lf 1026919682362613922) (lf 9445602264933595480224) (lf 1612349146718060582) (lf 3162443)) (node (lf 15906218155) (lf 1679437) (lf 9298240007368016167116) (lf 3539327))) (node (node (lf 119307817394325) (lf 35737953542169) (lf 52233044189259) (lf 68727329366109)) (node (lf 8191210140627843104918) (lf 9298023808194401697964) (lf 141302345490653) (lf 3227925)) (node (lf 1384489) (lf 125907840311491) (lf 128108474212521) (lf 3440993)) (node (lf 7449600047) (lf 14832738501) (lf 909359) (lf 123156577386536))))) (node (node (node (node (node (lf 1597603) (lf 102266661453876) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 5436465223) (lf 131957436039342)) (node (lf 7969714099905612644488) (lf 12953526453) (lf 104576584825608357357961242) (lf 141304224653533)) (node (lf 10625612834976808796184) (lf 1564735) (lf 123710025113761) (lf 3244315)) (node (lf 128104447402121) (lf 125358017388738) (lf 1080992018976014504) (lf 3391845))) (node (node (node (lf 647215) (lf 131953878499386) (lf 647215) (lf 647215)) (lf 132503030849705) (lf 8781650092566125297862) (lf 141303419347121)) (node (lf 120409073868947) (lf 103916399583387) (lf 68725718605901) (lf 8658067569)) (node (lf 2886000675) (lf 105565935583390) (lf 876643) (lf 3375413)) (node (lf 102816082665643) (lf 119311039013061) (lf 68727060930667) (lf 3375473))) (node (node (node (lf 29139004497941) (lf 1785946) (lf 29139004497941) (lf 29139004497941)) (lf 417811) (lf 132506252353737) (lf 811059)) (node (lf 14832345243) (lf 68723570860061) (lf 1135028616763637916) (lf 17248952545)) (node (lf 95119098552483) (lf 106115691323553) (lf 129757943210148) (lf 3277117)) (node (lf 4094009387) (lf 12175328513094859710530) (lf 130307900350669) (lf 3416479))) (node (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674166186006) (lf 1777753) (lf 1024123)) (node (lf 86441664369572614550798358) (lf 139100906021045) (lf 122610177917086) (lf 3178765)) (node (lf 2751782947) (lf 5033730115) (lf 7047258153) (lf 3408215)) (node (lf 15906218149) (lf 6241787981) (lf 9298240007367613317292) (lf 123155503644696)))) (node (node (node (node (lf 145138219417609) (lf 119858847760436) (lf 145138219417609) (lf 145138219417609)) (lf 16040583343) (lf 6375989319) (lf 62129454063665)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 121510733373595) (lf 140754468831420)) (node (lf 123705863954585) (lf 4362592287) (lf 141302345474257) (lf 3227941)) (node (lf 6789194545579406164104) (lf 598087) (lf 109412288176133265261609002) (lf 3359079))) (node (node (node (lf 1695919) (lf 119859653066816) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 62127843418185) (lf 9445818464107210014896)) (node (lf 2214830107) (lf 855787295844155546) (lf 12839366271999406604316) (lf 8657969217)) (node (lf 11208532131) (lf 35738356260913) (lf 1876069) (lf 3522869)) (node (lf 129205167038635) (lf 128107668971721) (lf 62129722662957) (lf 3482023))) (node (node (node (lf 99516339626131) (lf 1966192) (lf 99516339626131) (lf 99516339626131)) (lf 93091568007182266614972436) (lf 1080987069898653896) (lf 8389566517)) (node (lf 12684861589) (lf 68723839311917) (lf 6510338139) (lf 3162371)) (node (lf 125906229436579) (lf 141300197728433) (lf 7047012391) (lf 3440961)) (node (lf 7315267629) (lf 129206375243971) (lf 139104396091621) (lf 3539325))) (node (node (lf 10604437650) (lf 4362543157) (lf 53332287234073) (lf 1007723)) (node (lf 14966595743) (lf 106115557138589) (lf 53332555735073) (lf 3293453)) (node (lf 3154436131) (lf 13624729795) (lf 62129454227497) (lf 3539287)) (node (lf 3288719399) (lf 14027432139) (lf 925807) (lf 138548666662936)))) (node (node (node (node (lf 13423018121) (lf 138550545711156) (lf 13423018121) (lf 13423018121)) (lf 62126769446957) (lf 14966989007) (lf 111225898279995991730552880)) (node (lf 50031738707987) (lf 864792845361676440) (lf 122060556427418) (lf 8657952863)) (node (lf 123708011454621) (lf 516155) (lf 9445746397716005191888) (lf 3522857)) (node (lf 8560118009301034123400) (lf 13423403202) (lf 130307900137643) (lf 3506535))) (node (node (node (lf 1812127763) (lf 131954281152576) (lf 1812127763) (lf 1812127763)) (lf 1080969475564880044) (lf 12396716465226540220488) (lf 1007733)) (node (lf 4093911069) (lf 35738222026805) (lf 123709890977949) (lf 70926889394241)) (node (lf 1351717) (lf 96718788228421268288176160) (lf 107598678058756990325784612) (lf 3473719)) (node (lf 129205167022243) (lf 8560262138234951729288) (lf 68726792429613) (lf 3506547))) (node (node (node (lf 98966516703378) (lf 128657491050586) (lf 98966516703378) (lf 98966516703378)) (lf 103915996881045) (lf 5973368855) (lf 2105529)) (node (lf 1302559) (lf 95507501207548606221221916) (lf 778331) (lf 3227907)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 1612349146718289990) (lf 3227973)) (node (lf 11879686315) (lf 129207314768067) (lf 139104396091565) (lf 3441023))) (node (node (lf 84628054252200188107210772) (lf 4362543129) (lf 14564270233) (lf 8255266875)) (node (lf 12819095703) (lf 139100905971885) (lf 106390194929471083827036192) (lf 3244303)) (node (lf 11275657378) (lf 1459208065542299714) (lf 132506789388457) (lf 3318163)) (node (lf 7449468971) (lf 14027432133) (lf 909419) (lf 109962437656616)))) (node (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 16040714443) (lf 132507192107217)) (node (lf 102814874558611) (lf 94905178124558541550665754) (lf 1810525) (lf 14093889000143992897598)) (node (lf 1008911880453079196) (lf 516127) (lf 9445746397715736690848) (lf 3178801)) (node (lf 58827831894059) (lf 44535120453701) (lf 129758144315562) (lf 3441003))) (node (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 132506252353743) (lf 1007715)) (node (lf 6241624093) (lf 33539064504365) (lf 139103322218653) (lf 17249050817)) (node (lf 55528357437477) (lf 106115691421857) (lf 130307766132901) (lf 3391803)) (node (lf 1053944578930204834) (lf 58829979623499) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 204823) (lf 131956428636256) (lf 204823) (lf 204823)) (lf 103366241058964) (lf 1540282755513466902) (lf 17248887001)) (node (lf 2080595991) (lf 106115557187741) (lf 778271) (lf 3482023)) (node (lf 1026919682631049378) (lf 9445602264933327044768) (lf 1612349146315407398) (lf 3342667)) (node (lf 11879686309) (lf 5167996997) (lf 9298240007368016167084) (lf 92369177608216))) (node (node (lf 101715094446217) (lf 31339638497305) (lf 52233044189211) (lf 68726792364093)) (node (lf 1318945) (lf 9298023808194401697948) (lf 123710025212065) (lf 3277077)) (node (lf 26940786663461) (lf 125907840344261) (lf 16175145161) (lf 3473761)) (node (lf 11879702699) (lf 15906480325) (lf 132507192090831) (lf 125355600674856))))))
set_option maxRecDepth 524288 in
private def p1473396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44405280fc940b28142ab4a09802e06624bfc97f0f1d281e2288846940b19142304a038d9a111c3194a01813e0ab24ffc6130d0623643d449fd86fe151247ac2b30556031444845df8ba623d22eec5dd0042177a4fdc669116d27e629189f78bde15624fac56f12ad27ce1218317053d27c600f801d0bc1266624981e9018a1b7401143278c7a18ec02f899913d90c96193802b06491df63e4877d095a1a1405b84f293df0c7c26f869c93db017c236846093d7190c32389e993661a6a4c4c55d0f261e543de87af0fae1cdc4c4869a93cf12f425f802293cb007c01082fa93c7097412c80cf00a52786293864a93bf209415e883493bb1adc4d349db84ea090c4ecc30904c51ec63d8864a93af15cc42549d58296151a4e3c16d138e155a4e8c14113a225c24e9c7bf0de52746468824a939f0db41ed49058aae2414298495b8c96256c22e49cd8ca2212a4e5c23f04952726046808f007601ba4e3c8a504c5271611e889c938719a42d486809383199c4a749bf8cce1a0230cc2190c3126f63de87888e031ef438049b393661f624ddc311047a269c13789b49373199c2d588eb130a1a024dbc7bd0eb526d63e4896304c91cee3aa873a9367228c2ab49b18cde1a6a4d7c03f055926b622e85570ed7228c3b5475193461d42463c8c70f6526ae2b188eb12c21a724b5c46912d526a64b08698934f0b343278684934b1f6430b89a38f5e1eb24d0c3d90b3d267e186869a932f16944cb499d8bde0e3c48486989337017c13b8959062226664ae8264932f1494299499584ca229c13146f78dee00a2472c8e509e51e063c18780932719a42d386808ea700140538752932304144ac898f931613ca4c6c66d05861a1238ac66d0e29262e3b287789313190c13149878bde1a624c2c8c10f85260e30889818fa225fe3e987a692fb181c2cd497b92261a124bcc9130d3125de2f589758a4e155a4b9c23d049525c6328814111792556337895492df05fc309496d82da15624b5c43309e11b6e0b6864b0ab21b6c3d849698d5e0c44486896784c625963eb89638f7a1cd24b0c7d712bf1ef43c9495d8eda1e0c39c495b8ece1f1c3d8495980be117a4abc2190c2525562f68698921f1ac448748fb8a4a16942f686ad11f614ca4a9c4b50d211d4e1ed849c8dc31b843a949518bee155a4a7c4d10d3125361218264929717dc2ac494986ea14c24a3c453078525161848264820716a434140778206011c03b4889911200a24a1c05f04cd250611e82648b2316442c783e3078924fe15b83348da31b9c00d46cf860e0aaa1e1c6d10d9d06861c7845c833b06740d08487090a024c04b83c3077e220a34fc6af061a1a7a3aec7bf0eb90bfe1b683f1070d0bf617f801d05f91b8e33386850f861b8c3e8887a91df111447748d385ea234a49ec3fb07ee151249dc93b097a1764346493b91b61a3434784bf11a524e62008023097e179249bc3fd070124d61fe8386926324b42ec85db126124ce49685d70baa24c644b8023125f0bd4348492d8d1a1a3c1798896925715942b387f6912f12ec44b4929883e10543194927851e0464046447388e6147a470c0cd08022382492c6711219248e31a8921840a18b248fc31711cd24760f2802292370c4434d49198d221a3c12d80d110fd245e3c285ef0dc61f4435149158d02244e46787c29223168c30a490f89a22436188869c92171344473890991921172483c7bd0ed11d963e98764920b23043c2457782aa15dc2a3490385f20bdc481440b871e155a204c4090815240e2ea802292030b6c12c48ff850608c41ab48fd85860a7a47dc8f10d3123e62fd869891ef029c15948f58ba2008a479c2f10d211c5e370871691e3233c3c248ef8ba218d2476c5d511c121c6438872a91d717bc474c5230aad14ee291855a8a6b14d431c853a91cf134434e48e5919e1de23a2c20b0061102e205869885b31d1416c47298f8e1ca2471c8cf0d351e1e3e3878691c3175c011471391021c4a2afc5f70abd1cc639887d30e951c0e3df870288271a74209869a91bf00a404d86f50e0b1f0438248dd85ce0ab238ac2bd0d091b7e36f871491b7176c01148d98f8e1f1246bc8cf0e4d235644087268db71b6c3c8472f8dc21cba469c2f3004523463c5872c919f1f4c3e848cd853a1cf6371873c9197171434748c98ed2231e3de87d6918b08fc161824a918714a4229864a91831f4c3c748bf87fa008a45ec5230a6522ae2d885b300351b761f988aa80e708f43e887d70dc61b74393874b0e6a093419a807304c922ee2a5854707fe174c01148b98a96151c1ff8380916f14942d2858e916b14942d4858c9167083c01848b18c9e0b343558682915f0fd40ee8022915b0fd424d48ab87ea1a32454c0a50061229e03280631141229639b88a38f5e1e52450c17102e61b4e3698000913f029c24b478b8dbe1e2a44ec05f04c9226e0b68262913315342a2857b02b1225e25c8022912b0bac43f489385d60ba401148918b3a16840f4888f87ea008a446c20b0269222e1e8802291131bd436ac01b0daa1ba2443c5eb0ab11b3e3678000910b0f5c2cf48838002006c36787bf0dcd22063e9873090ff17342e5802290fb0b6c156487b862e1a6a43cc5ab10ef0b343414875872a0f4c1b846d380521b4c3e086f490e71bd401448718dba1f22437c36d0b35) (q (ReplayFast.packedGroup 6 0x1594427884b046218bc14885df05be0d62373c6e713a608c43ce49d38dce0b7416f802305a6003c2b086f30f3b213c16e82df00460b8442882db101a0b4c00785610ac6212c148875d86fe28dc332854b0fca119c238813714662122373c2d3078b003c2b08291146e19942388a2286a7233c4aa42d3943e0d3c118884f06a608ac1098a05001e15842b485631076212c35f86cb14262144424880d0cce193c4e0823d0fae1f543ec87bd0f8e1ebc3d987c50f3a1eb446189d3109a169c29389e113260b4c30a858d08a212ac373842b0eba0f124e9c9d3004629242d186810946211c05182ac9497165c24d4a498a8a151c1bd814b14032804004472b8f7a1caa522c4d7108d28fe3e3879c943f003c364884f143e1b24427800f01d6285e2b1884a81d71afc42882910dd21b2c4248667140a003c2b089c10fae1f543de87c70e561f1407582b505be0b7434180230b4627f2075c291001e15840758655142d28165028231148528a6060835a943f15a441d4a05801e29142f48561140a0b7c16e80230de6290a502ca4505220d624e9c5c70b360fc42a2497581ea0ab2470c68f11c21a42455c5c10b86008a3dfc1af05551e564e980288f1f07740dd4777871e25d216ac4ad05aa1a12169c6830d020b5416984ab00351c7e18f84d50d39011e02382d504991bbe05e824c8cfb124c423450d80361ddc377426189ae114422e411d8b4e1a0a03ac4a3108d003e08e8291001e28c4428867d0dd201d4427823106b20d7c15a82db05be0b74406802304c21aa442481190fca005c02f82731451098611886f30bd208f4148883b0cca1434233871f0fae0e3c3de855d0f1e1cac0b18261147e0642286c6f30bd2199c34c89c10996135c42488470a1a144c24983f50c691c7e33387910f261f1c3de87c50fae1a0c4e085a310921bd628986348de718bc1fd86328dd31934327884b1426203203ac291001e28c442886670bde1a9c33e866508ce047441d838f148e212423a87e500be1e3c3de87d70d32137434d831d13de00a437987bf0e3e1bd43e086e909ae211c26587c90f56005c196817d00ea212c509880d0f2a168c2d388ab0a8e213405682d502a61a14011849f143d1e56309868305a6086a3c7c7690f26281203ac5ef0d4e16ac29188eb0f2a1e3c3d787d30f9601d2523c6a70866270452387d70b4628ec3de884b0eb615141b983a0948f1a9c219898313811dfe3d687af0efd2846077835e8cfb0a440078a3110a2047441d857b0b02212c427864d071e1a9c47587910f1e1f1c3e987c500eb1e9c508400f8522047441d817d0d4a1b2435f86cb109e214442484690866134452289c10fae1f643e887bd0f5e1f4c395875b0f5a1de430884f10b4619f42d584ad0cfe212c4558a130af6151c2a286e9101a04dc1b987c1047a09441d186e5049601d40074a458d92290e2f7884e947b08f402f827304ce25742314a3185c21a3c348835906b6078c2008a25819a008a08ec2910239283e08b835c8eb3199c34147578a46212a1b2c3650c26184410d83e50e4a0ddc3bb87588e471eec3ab457d836a0aaa08ec723141e15f4509880d147a047410982310456213c3f2866508ce11c442485ef0d5a288c17082df10a2008c5198a3106fe04dc512411d941e28f42be872306b20d7c16f82dd00460dfc33284710a8a152c505811d0b8e052c159802b0375290615a82aa947f04dc1254a0f947a212c39185850cca11c44248a0f042608c44278a3b0d5a17bc518885105c2288e511835a941f0d641af82db05be0b74505811d056600ac4d78a0f032128f63918a369477168c2d5885114730b843474a378b0a28ae23b8664944f16944264a19807a030c02b49af8262057a391c9af0d4a0e740be86530d921afc3658655109e214442485ef13821f5c3ea87bd0f8e1cac3e287231096284c4068a1704260d545188a2d0b461f942a3846b026e28ca50bc6bf10a2284c406864f047a1b2c3528a170fca28641398a26942f284c009808b145a066406483510296015c0028a168e471b244278a2b0e4504ce09982aa946b06ec1554a3384e6017c26886670c9e08f42f789c10fae1ef439587350ed21ecc127826704ca118c4618045063e0e4c4504a17942e0022518c9c1145f26043094a2d802611dc046466b8cd6128c3404a29847a06640cb813702c6092c46a8266941b017c3f249af941a26bc509880d047a15f43528a2d10a2193c07582b505be0b74011837f127a15142a585a30b8e04dc42686690d061f243de872b049609cc3f2865500260eea4d7c34f135e28a2506c84b14562832516c2e101d70d5c4d780eb00dd28ae32686bf10a1283650686c9109d2836425839d02fa1c8e2f786a5065a1afc36588511092199c2d589c10fae1f543ec8a0d0f7a1f1c3d787570f121e4c3e287ad0f7622f44fc86830c261c8c0b981d1043528a603780f10559289e15a82e105be0b741258851004604dc333837f0d0628962d185489447282c1564a218bee1a6250fc3d1092528760db82aa943710940184a19855a282c1ab4a17807a0ab250ac5a71099284e0aa89008f2b1eb43ca86130ab2084c0b18196942317bc33385ab0c261a0c10982b506b1283e099817a941b17bc29187d70fb21ef43d787890f261eb429888eb0c220f941b28376941703a4060811c8223) (ReplayFast.packedGroup 6 0x297e52f829e94c305b44b44a5f8e161f721f5c53710e60fac36a4a5d82d6059c369442d885a13c252dc54b0a8a079c0ac493d927a112252cc2190665295e0b6894a949f21a421988409447288c42888530ce6293c4068847047e2954429867308a228cc523880094ab1714346868f0a8a0ff406984c2949f15e45278a53909211a441d4a4f949e211a528c8c90d31293e22885790ae6293c22e838f1075293e37d87db149b290c34c4a498dc21f72523c905062e09c40b68965140928ee2b985469473086413d83328e0f0a4c33240d98fae1f543ee872b0e7e1b84057c24d053e0d2c19a80af006a036404d80490dfa1c1a51bc31704c928ce29385f70eaa1f5434c431b86360c6444440018092000437f4a3190fe234c34747b384321eca511c673101a08fc429884b108e11445114a2d8d1a1a4417a887e9447148c4828a1f8eaa1f5246bc30d0f7a235c34e47bd856e1ef2509c6730ce2207a429c4d109ae214a502c24304c5247e482891e93f3105c21083b893e306dc47a49e1886210ac44449d38412083409a49d19156166a4e7c02f083a16843db81b8938319b433488249373108420e8370935f03e403644f5820a13d24c6c4210735252e293894a92e317ac2c6493b81ea02a2499c5230b5214c248fc90d103124662928530918b231443485a910c9241618b869c91f7109430388eb80561392470c0f900dd231e13a82770fbd23162d385ab10c522d600f80a890f3116c13347b582621ed23e3c1410f411f0612e825b03ca056a3dec23f04f6050412547bb861209d419947b987ae0dc23dbc59b03ba16823dac1d902b11ece121830904ea05b41318731066504fe09f88bc8f631a9c46247a58ace22d23c1c6c512751dc635a88788edb1aa44e047498ac623aa081c669020510160ff840480371d2400d40298f4a00a236cc7a50db100063d280008daf1eec36b470f8f761c3a37ec7bb0df91c663e087188de31ef437840398f7a00e23aac7c70f611d0e3e387708e7f1f1c39f40e78eaa039a385c7550e851bee3c1876c8c971ee432546f98f6e192a378c7b30c951bb63da864a81cf1c2c07340398df600e2014c6f90051006e378801a8dd71bac00d46d98dda006a000c6d900011b5e36b8000833b19dc0ce48c58ac626e2461c66f11f501ce1398072916b19444e848b18a462412361c6c3126521e63268878808f193c02342d58c9e0b5203bc27d00ed1a7e339869e82071934081487b8ce6247a2afc5270abd1f4e14a8a368fa3158c4fc47c5852a28b23d7c64f13191eb62b389708f43193c462479d8ce621ea3c9c66711611e2633488b48ed307644d7475b8d7e28e239ac28712011ba61418a128cfb0fc44e7440583ae08da1b2c4770fc90d3e2e385468697041413e8334801f034c26480210609002e007832100161a941a5823106ca2144148834e86cb08c435286a910920a442c083650cc90d2e00586a5001e0c1c42786a70d5a2144424829105c228e43b486910696279c40684b50b9a176c2f7823d108e21344e6845109ae278446386a281d7004c046400b801e0c841918031060e0a4400582310d92160449486e70cca168c3ae834f10a21ba4075884906cb11d42388017032e0664097817a869f0b84470836081d7199c47387d50f8e1f14340849f094619f2005c29100162124365834b01d61ba442882e114721da4348880d13ce176c4e6434b8cce19c4428884706930b844a940eb80162124365800f109e17bc1488321064600c420283070d361f5c3de87890e6a1e4c3d980eb101a08f4461899504e61f9451b8475107619942b4838f0af623ac42540eb8522284c480884b026e158c2918a3b0a65002e42782910016214437480ea8017213c005800f060e17bc26886a10fa21f4c3bc87d70f7a1cd414882e10ed21a44406849f047a25ac41d8a37069d03ae005800f060e17bc26886a10fb21ebc3d687d50f8e1f143eb87bd0f261cd43c48291065a05f4075884b0af6284c332880d08ce0d9441d8569071e291a005c00f060e17bc26886a10fb21ebc3d687d50f8e1f143eb87bd0f661e4c3ad87350f120a44190832300621014196817d069219541a586bf0ca62144374866701d6212c509880d047a230c4ca82730fca2724009883b0ad210cc234800a8ed30b8450989190d1e1a4448089f108020544011475d884a105c31946e78c5e106431a454f873e18421d1c9590fc9002e30885a30a8a151c1b9814b074605ec005819686cb08f423b834f8fca09cc44e40eb8cce17bc2b189f90a4616ac45e88eb02e61844298868303a210cc1b2400f869e20ec07586a5001e15841488a310cca214423883c58d522122075c0eb10760d3e00785610ad21594427884b04620a44364835905be0b7401185df127a18d2169c7af0f410626009808e81d7281400780eb03120ad416d82e105be0b7440688510046193c11e856105220b4c4278231088618d42e883f508021704425884d0cd2040c3e487c30f7a1f4c3d987d113c21144423849309961a62169c5610ac61d744254189878a03ae1698a05001e158414886c90d7e1b2c42788511092158c42580eb142608941a7880d09a2270430386050fae106421187bd0e6a1da42a783b903120aac2ca85468a9f08f423384770fca09cc02f84630a9e099a169c2d30dce20ec00785610ad2))) (q (ReplayFast.packedGroup 6 0x103c1f284d10869050e2f785630a461a9c33385ab0c9a1f5c3ea87d9137a257c46c89a3117a14c43e888f90d021a0c30981d102460fa40f780bf0daa1434390871104361e4c0a141f98bde158c29186a70cce16ac32681f90d321f5c3ec89bd1346153c29841f983f217bc2b185230d4e199c2d5864d0f561ea43d389bd11b2233c45e85310d021a0c34d81d106ea02fc0f882418daa09020fcc5ef0ac6148c35386670b5619343088613085e0e7c29887850f16233c3e5869b0d021a0c0f88241017e073436a41f18bde158c35385ab03f207c43e8897f0c25090620780e510e501160228241049907162938886834b14fc2a08402811f04640474139845e18c2057c0af0ff102c609281c5034902be05888d70542213c18b80ae81c3238c3e140af84e202ba06cc0b50ee502be1618673047e13a425380d90f921f0c395873d119e1e8415f829d053e0c6434d813901c202ba06cc67301b21d02253c67309b2104c489874085430b0c339823f109e0c5c34e87d70faa236439f87af0d0625bc14e829f0b62169c138872b0f4204e405a89630a1a1c740d281f514090596467898681b3136c26c82c30ce608fc3d7896f08fe129c254829f0daa1c2c43987dd063102c63fc8673047e235c4978165016221b441c830d056e09ec06c40b189960a6435e884f054211c405884b50d1a1a444f281e905f6031406584990a3a105422542a1909e1af426582990dee02c6339823f09be137426b882f061a0adc13d8a590e9e1d343a5872b0e7e233c4e5824d057e0a7c18c869b027202c415046f7896a146c3468691019607a417d416582ca21420fbc3a506d60e0a0b2c84f02ca1bdc3eb89bd03ee212c4cbc56f132d1bde3ce85ed03ef1b2c549884c82cb09c4365823f15321f5c4b1867309be137426b8a8f062e0994502845900c605a40b286f703ee1bc254cc6cb09ae2a3c2f6879c952f299c25f8690932f05044cb4a478d962a4a482c673120924be3398a468f071b2c3c184bf125d2a4e51684bf1525036606c8a58952b0a6c34d43198ce60c642fa869a91b7176446d4a8f951e24c442b4a93945a299c17989e69523149c3aa4a8f91960bd43c14a778b4a14c206cc74f0e9a1d2c395873f119e0afc4e5829f01b20a7252cc2b714b129ce234838f14e3155c322845c85030a0453b49b392de0b1c36884ab0b621a02163c4ad058e1a124b7c2c50b661a0a47cc7d10b5625bc45e48d7808e203238cc9a50d351c161408105067116be2d7861282cf14ac0b385588a5b0db41f8838283ef14b436b412d825a29ca023c04710910366209869b027203840fb80af90e617b438c40478ff22a3c06c8317008e1b2433988cd105a09ec05788e6808f011c26882c30ce608fc34e87d70faa1cac46c873f0f5e0b54341829f053a29e425580750b46066c375884f0dfa169c2d5884d109622142cf83d109a604dc38244d38a8e15342bc8380808f19cc46688d70d3a09fc339823f008e233426948d784fe08fc02382c30fae1f5439588d90e7e1e8415f87af0d060a7c14e884f027212ac2d3850d14e21c7446b487190e209321c6c5fb071a26cc47c4a8f8ff203644288673047e1afc35d884f105a0c3415b827b04320ccc3a7874d0e961cac39f88cf049a272c15f829f0d3a1a6c20980b10272038426785f5054317b41508872951b0c344164a8b861a28e615b8a3895130c3434e4107820e124a543c5bd0a892a162a68a838f6a167a540c037053d024e25280928e1b0c341a5c2b70695024e0498486820f03d424d4029820e00a43864a7f89ee0f9c2794a7d8e7e1d32160c23f05811bbe2e2869285830b043774a7b87da1b5238cc7190349036606c880c94f30b1434181c9053904fe2db813e946f090c51b4a77861a135615e81050669036642484d501b2199c18b8847119b128c26787af01bf244c34e403781be00dc04d44d589aa21223a0c23f05861ebc34183ed119a1dcc05a80bd053e093439587408ee712bc36c877289ab036418b84d50ff1235e01281a489ab199c26a470584a200d402444d584e213522fcc57f109d135611f82c309aa0b543e487c30e561cf438244d588f608fc16184d10d3a1f5c3ea872b12c6236439f82650f5e0a7c06f84ab14e1011e16a8871008d134e26984d5047e0b0c2fc87c90f861cac39e88cf049a0a7c14e869b008a235a2fcc4d309aa08fc16187af0d0612ac46686d50a1a21cc3d185f90d361f5c3ea872b0e7e29c414f45f9847e0b0c2fc81f70bea0a742dc87410e561f1a466c23f119910b6255842c94eb00cc22a845e94e7162c0d24a71847e0afc12686d9006a1c2404d48cd857e0724466872694df228c376490989ba242447c499989a6266206cc0d9101929b62f7881494d71a4434785db112d036606c884894d3018c1e14a238122125a0fdc1f303f606024ccc40909e10afe15f813d1395036633980d88e0b0934058829e85431c1438c81a5054200d404d45ad8b5a10c430843eb8282148c3d685fd07d5237e0a0853481b3288c06c8850815f1f7437087d50e7e1f5c395823f061a0adc05740d98ff2134406c48d783ee237a461c6910d1a266424b40d9847e11ec461884b126220b418682b704f6036434e48c38282235c41686c3109e15bc461884d146328b425c84bb1461299e43f868e94cb107433e4a6391ce) (q (ReplayFast.packedGroup 6 0x189628d86250a312cd62d388129667028c1584b318bee204a58cc0fb16312cbe07b804095c32b840c58014965b0a540c44b2b862e090c13549798cce25e44df4b298cce26fc489890c964f039440a4b258c5e075c1194b238a0e045c455863096431d844898ad4963f1d543ea86a2963b19a44bc89c296370e3c2fb88b0911b0f5c1e880a3014e008c4468008963313840184b1795aa2c564898a88962717dc3214b1188e21aac3538809102a15fc4718a0305260a44114801513f200c2587c57f088e11c4471851705260a4400a8b0d89b20ee41b58934961715fc23883b09613090c403494584de25121cfc82710460e7c3f94b07803a1322582c03f01512c0e2b28563108501d603a8848960304dc0b1821303212bfe20a83ef08992bf617f849d0926031c1fe84c8824303fc3e2411f823e04840648013011523d60da88f495f7033c1824af187362afe1db83b907ee0e1a53cc0130331271600981968b570834018439f8b560e7a36dc56b0db51ace33686b28483169412048cd8d522332023c249008d26ce3568af0932f09cc4e246058ca2265a301c0c300451316301802f0c091306260801f09891ace35989b291a31944468473d8d4e1cf2120c6af048102be12480ae946719b453c48cd8cda233235bc66f14650f261e48abe854309bc15042818d620a0226ac6b709a924ce3268932951319cc544413d84f604f2163c66d058d1c36358870c812719e404949cf884a273a4a8c52712a12bb63368aec827f159c09f49c38c9a270a4f9c5690e411ef62fb89b08e831aac3a043678ca21ef20f7c67313e507261b381ee825b07240964a9b82622a6a57cc2e10d212bde001814f13c525ce137897295eb0c440b68aa492df193c4b74af38f6a0aaa578c4d112a92bbe333890e8aa315443b64aed8c9e0b0c3414aeb8e8e1e6246fc6c90e0d2346138814111be23444e54ae98262056a573c2e70d252536184894c8e2708f4133418384ce1c4c0c14ae592c21a82571c97b0d352b8626c83e907711b960e781d506750046372801095bf148c2ac4add82c204d2321c2750622148c2b3816d0ab21e64451873b0fb21eac321869a924b1ac4267892495b716fc3464ad982f6063a56bc45109ae0682551c21515452b5633682bd0d0522f609b88bc95a70f5c2494ad1919e220434e864311392b3e0e78332959b029c1584acb81020162472c10511c92b26053849a958f09c43d24ac588a2287c4ff4ac38c821a62560c3b907d20eea55fc5c706fa166c2118370957b0b9c15548798c9221e255dca57104929f600280528f770c2412187bb14fa0a7255cc1b70b3d2ac612e8259019e2ac255bc259156b0b8c17280229567097412c85470a96033c1ff8ab183d2008a446c59303ce223447a4765855a0acc06981db00451bde460876514e2117423185fb0c8a114c22a86f694e323043b28a70955f0a2c1468014955b1004069802295572aa425f89e711da0ba43474aa98d221a3417588ec929321fc17c86908b6b19342da8948827f193409f4aa78d922a9c1ad810900452a9e364822f06b107ce34d841301b607cc4394aa5847a09bc1314aa3842e2222550c67109ae1a6254fc3f107b12a760f08236953707640dc4a9981920d72549c0c701552a3e12d825f0516056a278c4d109e1297608d851c83f705ac0fd855894b311c44714a418b021992185c61f0a39039e04a830b01cd117e228845e947b058c0ca445f89ae117a4ffc67109ae1a724fbc451099a117a441c49301bb10942cd40db81b6037434e41298252048c12540338066220a4dac1bb1481267e3348a90827b0b2409e824a83970b2412581cb06651d363a688d9134d25de107832892df0b34188823d04de1f5c3ee817f8e56258c370824b04c605fc49fc2cd0d560cca187c23d04de0c3c0328264925f09bc184893e923b17b44d848f982da0e3c51e48e38d9215fc33248718c9e21c434148bf899e19c434e8487060e0244156408f88ea023a443c25d067a097a3a3c73b04cd0b5e36c874705ad21de14980848db717ac29386da8f63081411a40b7867202dc19947af899a153a3d5c31104c51d86339899e8e83199c4d3473d8cce17bc4ff465f8a3a197c28c4721871e25da385c67112d11bde2ad805d14b915be07f84f28a9f1ae44b545258b92171c01144eb803e00742f244db8c9e21da230c4610ed6156a26cc57f077512a61c883930da5129e17b82f9004510d6347868d05ee0be445f442f8d1e1a342a380d31239103e39d864a8813111c1dc43e986d60e6a1f3c4470a410f9615682b303b60c121efc2ad03b60aca1cfc5630a461eb40b68785118227da1bbc2bd0f650dd60fa812703450c6615682b1040e1e3a15fc1550a8d0a86188823d136a1e4a120c56f0a4a17b4298821b93ea1e1c3d441f98d5e1a7c4c089f483e303bc08d41ef87be0dda0e8c5c90b8e096412e8143819e008a072c6a70cce16ac32685230ac617bc0a1869b0d3203940f881ef0aae22c43d8879112be0fa43c388d90f5622f43418611017e074436884090f2907be35385ef0cce050c34d81f10d32158c29185ab0c9a07bc3d587a9137a236445e85310d021a0c1f480bf03a209020f7c6670d4e17bc0a18699081e07e434d81f101ca158c29185ab0c9a18443ca876103de14c43c587cb0d020f9c275843483df) (ReplayFast.packedGroup 6 0x126c24988b5075a234419284e50d8a1a5419f8520962319cc337882491a300ac17f816109362e0c45a83ad0926132c1078b99060e0dcc2b08b61175e0c942c28ba50d4a2dbc290833f022e02a4002838700422a3c42886a711a22c425c1c03d17292da65b48b8293832da443688390d72218233bc9c1105219dc4354baf805615fc45a48c58a6a2d8434e87d7137a29dc4628b8894ef219c4358a7710d92eb646286829757235c40e48b5870a0e2400288b497330ea41fb83888603007c0108300874b0e941b58384970721b4357883891e314d45bf8561170616045cc886710d621b440b869d0b4a19444784b99918a220434e87d70faa26f446c85310d062e4e41982cd10212e0e5bf80bb0d3a218c3eb89bd17052b76422886b10da1dac3f748f99006210c47c87ec8ed7017c3b5428194920a022bac8c51726219a0b0c161000e2e6456e8541175200c405280fb092a19f41e881b7070216742ba86069753082c5d3c1b102692b765cc8161000e0c1c1b98561070e0bfc1c280211572124c07d80310e8a06c419085850afe09045738adc8483132c5b08ba516d2219c435880510da090441c4b698d4e2da25d2cb7f0a6a218c34e87d7137a14c44628b9390d616944364b6f96de214229bc53510c614dc5d28785172621aa431c7ff10c61ef44b08a56974b14dc3c288cf01ca1ef44344b9d909a20b4425884f0ff217b43214b99973a15e45cc4ba38cce19cc4144ba18d3a1a6c2f78b4a973f083c103859c9733001c1c382ff003e2e620b2c1650f092d865b08850973b001c1c0801f07e22e665cc8b9b81f603cc24a4b99800602a424d4b979102235c41180e5104d2e5606180a89727233c3de48fd847e23f2468c869104e219443688030b520b0c4684b91902627cc4054b8f811602340648056971b149c426416182c22e2e017802d06552e26298884a970f14d44de895f1702193429b4b85937a257c5c08b838a6a22044994b8190c620fc1c78950926714dc4998813028220025bfc6670cde21aa5bec5f710c505860b0800716f715fc2b9838493d30a2c4f44b71908a2dc44364b798a6a231433388b10d4e261c3eb89bd12be2204298886313e620fa5bbc28b04b122c6462886910ca2d9c2fb864d116102ee4338805102e08f405d4b7589a221825b9c0e516c92d2e268885e82c300bc00381610af215042bd838107e22d2a5b8c86b10c22b0c4f94b6d935221a25b3c38f10852d2e24d82a916d5058600383730ac20e1c17f838500420fdc1d2858502c22d9a29ac5230a4e218a0b0c4e109962ae4183849b05522dc409b816115ce14d44368867100a05b45a54535918a2dbc333869d0fae26f44af853516d92dc60178b6a96df1a9c354885e96db218c52b87fe96d705e409a4b698d5620da5b3cab9098a109a478c8f10a612d96268885a96c7096412f828900a52d86326884a96bf1f94235884896bb10042cd4b5b80460f444e84b598b3a17044558b33956a2cca078c0f701e20aca5abc20b065100fe078803f00dd2d561fb83fd0a410bde17b85d70d1d2d4e1bc83b507de0dc25a8c02305da154a239c44708e5181630285a504352d3e112818e969b080c31848b3884a03ec4594acf8c6618b40f182328e1f1c3c3754aab87ae06e253dc015077108de0cb819503be08da12ec1df0469069612e825b0f8206941764a2582ae2ac42a6409d89c60272445c4010d7e222c1ae80cd004624fe0ee82aa911710040f18023018e0ab240fc29106b20d6c1158a248aa7014412d42ed85de0bb401141f3892e124c051888a80671aac33383110aa614a401941cf859a1aac333874f0f921f5c49f83350f26269c0e781f3017229ea3dfc9630de214a44ca4263899e1144235899a83e30ba43df41298a4207c428b40bd8cee19d440f4033859a193c137823d0d361f5c3ea87dd0e56258c46c86e104c609944d384db0396093409480bd07da00ca549c2f104b21a3c47981e708021782382c6b90e0926a62fb89a912951c1610c870493d3052412c49038d22240c34641b3836600c2444c2b101e602aa16fc2df05ba008a1dfc3bf111125d63608aaa907b0e3c26b883c83ab075456748c183560aaa440c64d0c9e20423cac5ff0c0200c23c6c2b1055603cc549472f85560ab40d787178146008a30ec451099a0682208c1e502bd0cbe253868f03ce097a185c155057e152c1ff8ab085b30c4441b42678c7a0c44132424f8c7218dc2f7856913d1092e32780ae83f7146c28f83f90895073643f859c80d31874185403b807601a20c0c0fb12e9038e188831710721cd441440bb84e205b42b385230ca2050429b87850f1a230444087170e5e2b7c2ad826304ce07ec0c0824b049e104407181cd065e02ec3ca82d89697132c27088610d5a2b925a4c46903411a86350896115bd2b962f78ae50fa12d1e3578b4586221a8242cc6670ce221625a1c66710d92cfe4a48b430b8a1a2c43f85cd018e034459f82b1036e2a3a59fcb3f10392d0e59f868f05ce20720dcc59f0b3608240dc4b41840e06e259fc6791292211c59ec4b90976129c533494992921a3259dc6bf14612b0e45187d90f2e1bec2f784690d5a134456181a0967313444ce4b3782da15b42ad4a4185221b24520476b871e11b44f9876b08c502761e88023096e027424b49d38296274a582c0f11609)))) (q (q (ReplayFast.packedGroup 6 0x1d8260dc6670d0a2fc440387411031276e0b689da981f2fc46078806983319dc5f189df8d0a1a044ef85a7104e1c5441b4bcf8ce62a245ff8698868b2f3c4b0834485fb208417e88308c5718ac1af4c178d3a17dc1544c158b4e184a609c827015e2052608c825015e204a59acb3510292fe65fc8698929f253c3b088290eda2082441c3d51105293e11081ea836706cc52740dd87aa03725ffc5ef106d0b06160877297732f041c08bb90b36167c5fe801f00062ffc0168606949f16742d58bd887432104527838f07411fae4ac87ea981f0b3440c4a29818a28a2606c8a3166d302e4248c09969220ea54cc0cf1531301e5fe8030980b05cc601c063095130062718bec97ff02a40d9842509312ff62cd82090b3d2fe62f78905104d2fb624c851901d202a25edc0e5106d2f2e1888818929f20c45d1894e93bb124c4ee849a961308f45844ba590ba0aa447349dd81ea2e0a4e1c9610d4521de18b882887530eb41d48516868b20a443585f70f390bf62fb876085532094186883482c32fb434289c313bd003e2b0830702c20ff417e8bdb000a0db41b5886f068a2e942a0837b0ae615ec2628877003a003c01883290eb60b742648b7f09c2127421382a9085207ac10989dd17932f2c42749dd81be1a6c4b089dc81bf17bc06f49dd8d361f644d1861710861ddc43440df8bee21a2007c019093e0c1c1908bc9056a0a9455a82e9093a2f1c0078b7f16d2196432d84cb09fe01bc0468add01be1a1243bc019000a127c183889700462dfc05180d1019a12dc24e8bdf16de132c5e3869d0fae1f544af88d9177e2f3c5fa89dd105a01bc43b876a977b0a1c12d4ba585fa2f6c437834506d60db40b083fd06e60e245cc857f0b0a15845d2801d098a127c1838bdd16c213245de8b69064200c45f3c4e1084d2ef65bf85750a6a2ef44598791179d2f7617486530d1d2e96183889700462d8405184b7093a2dbc2658ba497b705841fe8bdb0a82134a5edc93502c10e0e2b9857f07052f26103820303d5286e2d3883690df0db42cf8b9f10de0aa424e80fb1435271e298878b0f0e1f2c3d4861310da270c4344917835e167a27cc329068b03ec48b433f973e06bc2ce859f07aa181a192c0f700610bf60b083fd067e150417e8b9f09a6001c5ed8324867b122c2cd84250c0d0c9600283d717b90bf619f854102c20ff4183856117f2132c07d834506f62c442b9857b00322f9c27084b709fe12d427c80310046081c10181eb064a2f2417e833d138e27243538bb0864b0bb419249318d7e24c25fdc4b700452fe60b08345000a0db45ee4bf79076213c1c7824e8f7b1ef44264bf5902a264c4094bf381a2034c12f4b91972220525f1c86b108a27cc4364345867e15040b083fd09a50d0e1a183450a3d2f6609a80088683213c42486b910590cfe19f816117c6122c1a080fb126a001c5ec4b9791ae2e5c4144bf185860af44044bef808200225f6c8230e2a20ca5a6c20f16992fae5f488610d6220e25f4c6ab0d5220c209cc6c9027122ce2ba88b2922f00b4079867d09390cfe0b082ff126a001419f8917096a12745f3c0fb09ca00bc195491782c20ff41c4837317c6132c33b8b61093e0c1c2b0857f0a6a2f9c436891714ed2f9e2ba867716c20c1c5de8be58d4e213a5f1c16105fe24d40028bdd867e12725dec5350d021f243e189bd119e14c45be869a91671e1c46c868114ed0cfe06380f3015105865ee857902c20cfc5e088b282c32ef419f816115a62f8644f800897bf2ad412f4bdd867e0bfc24988b39166166a5dec33f173e05845de8bdb81f62f664e78030977b0cfc5de816115a615e45dc4bd781e6125a5dccbc117720e025dec33f02c20bfc5cd83410062273c2494bb9804206e21a0c20f0b350cfe0b0833f0a820d045de8bb90ae615ec2bc801917822b24194873517a2126c26588e11432196c32c8bd581161daa5e9c9610f792f4644f8bb309252ef60178207040619f4564849b00120a94051837d1779221e018841d15910d0619288870d1a0d043494887864a2ee419f8541060e1584195802f0cfa15cc2bd85790032196c32c84930936132c5c1803f110e022c5e48add0d4e271a5e7c86b14ae20125e6c84d023a213a5e5c6a710a1271e4348827100620545b3823f0a4e17dc13889c697932f145e3c8510c9e20325e2c80d015e207255dcabb0fe52f0e41480af102d2f061f8836d07012efe42f885d11a21ff25dec1eb00451dae426883b0fca1dac4274bbb905627cc41b4bb9805a19f45cd4bb78f7a20d25dac5f70d452ece1b68008970f235c440c881170d2c6e2d48b1a976321ac40b87ef0bee265c5d7c9650d452e1e4338651102d23c62fb883485030a0454446958bee21aa144c28904b50cfe17f833f0d2a1a4c152849a8d2b1a5417f8b9b060e0dcc2b08b7f11e22e1c265803109c22dbc4624b958936029c0044b8785fe124a478c161067e1a545bf829905fe2e6c5cc830706e615842bf8581071200c4010849309c210940ad84cb0ca618c4119873501762e143eb83c50d3923460b681c48d2b0cfc14c82ff060e083c19082030936124c152869317320dcc2b086950afe1614120469596c2132c34a8b690ac2161c29a8b7f11e21a745bb87d7026e26f45c38a768d2b194c318433f867e0bfc5cd832a867f2e6417f802f0056) (q (ReplayFast.packedGroup 6 0x844da4a3589960ea41b9856104810ea62bd83a082bb0ea4003815d0b0e0de41c1439f86a6038c1b6810701760594007839f12ab00bc272439f8996001c1b98561074216142bd8389073e008416d8a3487432dfc1b98561145e1f5c4de83a10aea2d8429a8b88874315841b9837b14a60e821a9c0bb17920d4a298c2db050e1e121a9c0e306da041c270803102ca003c5bf849b014602ec26583730ac20d4c4aa85850af615d45b08535145e1f5c4de895f0a622e024aac36d020e1384018849b01460dcc2b0891904830904081830101ca0b6248cc00706fa13140bb8023034e0844441c1e105551e1615581ff06b10d4e1d48b610aea132c2b083731096213448c878506a6213a1d4c54106fa0e0e16f83a9004502ee071836d017615fc2b980050712007c49d849a836728a449d40bb81761aec34640bb910606cc5f585810ae6038c003857f071200840ad87350366220c1b98299078a02ea0d9c5730afe0e2401080e306da041c44183830b021394017865303650e0e2bf857301c60db40b28581000e0e24010815b06e6158439a8b7f0532132c05d8b61170a1f5c34c838316f9220e363868d01c60db427184e100622ff42bf857306e6158444148f990c62142441cb6110960e0e1c1884c90c71aac416452d919e14b238bc9430fc914b660b8698828320340a087f8882f2ad415541ab8d3a06ac4aa82d88753069c527438390a22c6c41d41b3806208cc20b84250c6106ae486883482cb041c4418c0681c706940b286a50d1a038c44f84930e2e0fc41c18b6f03660ea45e8867d0a5a06ac017854114ed06ce0d283f10706003c5b4800905ba2872071c1a502ca1a943468bbf14ca126c05181071592132c14c80e3001e0dcc0048b7b16d22dbc26284e1006206c40d9886317ca02ea431c225174d06ce2bd85790032196432d8057007e022c47c86a715b905960d281b302ca218c249849717a21c5c33e82a703ca00bc17f8a778af62daa431c9b710c526964d28698929720fc4328b811586216a499c84110ba21a406f8ac30815218e0d281650366299424d800f01c60ad45ec82a7020e132c1b9856116f6218c44088c196fe14d406f86990fae1f544de88d9175a29da431c4cb0ac215042bd85790ca604d45b5865b02c600bc10084e510c60d7c08c876a90c72dfc5b680df130e252c5bc416583660694071800f0d2605945e888c10e2d0596532810709960dcc2b08b7f16f62f6415581b1006213844318881073e14d42c288511096213c0b2893290c72dfc1b985610af615e452980df10c61a625ecca65172906ce0d28bd9177e227c249849703e602940f283d5036600225dfcbd9001e06945df8b9505fe06942bc8bc117652f660d2800f143a2f8400781a5143a2e5424882ac977f2ae424883a49767126c153859e974f05d41084a2f81be1a6238bc493092e0fc438b4183862220d2006c271001a017c0c145ed92aa17b45174b39835604d24e0c23d1019218e1d087d6900f21044348b3910b917ae166811c874b06dc159410390660c4443140e381c624d42bc89368103097c040825881c70694007880715922b9c1b9856101c60e1c1c28b99074a2d8400f80210afe16145d3800915722ecc15a82db0a6a15d45b089c1109614c43c587870f961ea4081880510da21ac41c85eb13e92ece15581311845040e081884c974f2b245738b9700122ae429a8b7f098a2f9c01881b105560ad416d823b16d2037c10881630ab20c043c888d917592c4e3fc882d162621325cbc0a509c61252071c1a5001e201c56485410ae615ec2bc84d3003e308c15a873515922b9c5b88b6909360a9c0718bf7038b0c4441640e381c6058c5ec40e38ac2037c5bf8b6916f2252c4d882d901c604743e4895f0389252e3eb895f12952de641a884110020e3c13a8c2a96e72e9c0184b71957200224eec59b17fa181a403c3f105fe2ad42a082ab055a2f7c053860303562eca0d2c1a5160a24d44db460591ae304460988230fe6201c40c85ed0c0923ae01788ea873f2dc44588b7316f10c06433886d100a20e4125c5ef0c8506965828b61070a15fc2c281a504962dbc5cb424b834a2c141c285850afe0eb45cc893506021b2c290811917922c24616824b073d0c060d28b05070a16142bf8b6116d22f120d2cb05070a16142bf8387126a15840d2837305fe0c041438b6f177e277412d4bbf97462d8415a8bb90aea0d1406f86830a6f1f243e1895f119e1e7455d430180420c045b78b61184e04dc0ad81310b3e14dc5b3c3171039069658283850b0a15fc1d68387003e0bfc5cc8935001e2d9c2c282870d960ea44ee849b034a000c49d4b67926a0bfc1c38021003e0c0411d8c2702b604c409780030b3e30045f684c509c2084401849b78ca61a321d0c9b712be2efc1d0895116ce257c1c78c24930b26144c94c2d961220a44368805102e21dc0b685ef0f3a09c44b3424b849620543f887e102da17bc13c831712ce1e72615c311131123e642188150fda11b447c4c298fe21ecc4044bb997fa220c4be4b058af215cc2a084d3126e2ee45824bd58af62f12582c01f0af22f0449b857b003215cc4ee84930936196432d84cb160a2f52613c9dd04bd0e7e1cf8806984b210446887f69847097c12c828d00a530864ed87f8962b2c5438a4c1f8e2a244c3b04c1d8bde) (ReplayFast.packedGroup 6 0x28bc4d485ed0fae058c10989bd117a063a10fc31313c107362e68405043e07342cf841f0c0d292e0518a4b16650a0e14182f1112e054412c42fd89a20bf259ecb3d12912d3e0ba8b4e97cf21b441c8c1d10512f8606480cb04b52f7625984410a2d2f6642780e510a12efe2e08b809777056c0988b7a974f1b044a94b858c462e14476461b840e0ab2201c3cb0c36100a591c2290c022c8a30dc61b084d2db639d826895bb069c1554aab85be0c841ae4a218cde28820f5c78711b216d40f5431b85be1cba0f5c1eb063516de2228adc858b170c5b641eb8b6e0b143ac41ad800e2aaa0a3c147035a07aa5c4c37303e52e16065851c97030f4455c4b7d81a2008a597c537165e00c25bdcb3307a2167a5bcc3d7068a0eb405d4b339666008a55dc44515752db6171822d035e05440f54b6b894e1a425a1cab9143a0f4416f4b1b8e56073a2fdc5fb0726155a583cab50e5d101e2038556960b129c349431b858e0c6a56ec5c1001e2aea2fec5b7059e1d620b5c16b0bfa2b7a55dc5c107a212cc2014a7783b22ba2074c0e914cb030408d43eb8bf60faa512c0211449293e5278157112e1bba527c1e50b8a053c25383d1037128d6271849694370b4c3ec49fb944623f229fc3d70cc62b4c24e80c70a49074629f81d093bf14a42ab49c7858608fc14e453d8a7a003a4dbc9b51686199c41c85ef168d26d634e86990bde0b6216ec2dd127d26b61c788b50ab525ae1c7884491670ba444b487582da295c11e88a50f551f06159821111511ea65738157112d1c6e55a82ac8cc70f5c1b8859b084627722bec9150d350f3624b849301460f340114537814e227c1ef82ad093a0dcc06983f3099110d643a8008875f14741d7851a850b0a145a843ad8c0206d42ce4383973e15f21b9c4b317f50d161ea85ff0b3507de2fb89ac837f008458341b3855a0ac410381ba834b1b5c38d416183ca0c120aec2870f8102ee01880a50939003e00781c1034a02ec1fe81bf07120e1c2c281b305fe127425a84bb000a10d40ae80a9005a27745ce415d8176003c5ee8896801f003c05d83fd037e0e242c281b316c20e1c00283ad17320bfc0d2849f0ac22bf424e84b7015200b407489dd0a3e2c4435286cb068a037c29b8160801f02ec1fe81bf071216140d98b61070e2e6417f81f7034a127c00783730ac22bf424e84b7014a008c48b84c5084e00c40d383830d9614c40ae4383898a15d45bf853516d222cc06f87910f5215640b182110426271c3098864837f02ec33184b507062c140d284bb06da12741fe81b3000a02a4016849f086a277406f81bf12771344424466381760ff40d28383160a0db41bd81b30af6001424f800f0ac2127406380a90046132401680e913ba24ec36581fb0cc60d6c0f0835e92772c445b483451276277c4aacb6717ed24ee06f87c90f86257c46783a90ec22aea47dc6590ca607ea040c4a701011506424843310750e0e2b98541034a02ec1fe800f0af2134c5e0800506d6127406380a50046245c48c838305d2194c5354383818e131424f856109922f1c47d82df070600c421384290a2213f4427821310a21a9c49d80df0c2d24ee3d488d9125b264c4264919956a308a47dcbc7093e21445b48b7f0eee23163e487c312be233c1d488c181be246a3bbc6850d022fd43bb82cd143522d60b687f88eef204c3a088348c0b10fc5f3441797be076420b429b8a46102a0d2c0bb07fa06cc0d2800f086a18141c483870b0a0a6a302c1a501760ff40d98435001e15042bd829b09a510d65b781c106810a6e00386a5091612d425b84e109fe0e7c5b4802313ba131414d43a1900605b45b642af90da1934432424185be0aba0dfc5790ac2213c426883b0eee1e5c3c0896b109106960df80bb091a0ff40078241112e12d447581a50712161419e83df03820d4c329843486a7181411cc9cd1019070635f892c834b02ec12084b5112e069400388eb037e132c1fe85410af615e419e80df06a62c440e086990fae241c498823903d6129c5e2863b18150d4e05d8241112e123400783de848306fc05d84cb07fa09041a988eb070e0e242c2833d074113f61ae866106ad069605d848d001e06921a9c241037e02ec24584cb093e0dcc2b0839f16c22ff429a8b7f145e22cc3ea4241837e02ec24584cb07fa15ec2bc824111f6166c1d08380834b0f7c0d242418af215ec0df80bb0916132c1fe849f001e158425b84e109c613f427f838100462774018800716fe131451787d70faa257c46c8241053630645fb8a8d15750a6e110835d02ee076c10842418af624620dfc0bb07fa06ce2b9857f0711038e40d87f713b620aa05dc0e306da26dc24983530176038c1b68165001e0a6c017802b09ca0a6c1b6800506e606fc5cc88b50b0a23042b0849b0366090245ac02b116a126a0dfc29b06da001c002837b06fa06fa460c8c116d106fe017844b0af62304262849b127600740df823b02ee0842460c1b3093522c6143825883671b2c49d81b30182198c290429b8cee132c1b98561073e2dbc4aa885116c20e842c2853501be28bc45888c1103a24cc46287d5053628fc4fd884a92ab15ec1d0cb6f07410e7e27084e300610d4e05d835316de0e7a1d4cbbb10690e7e1cf835301c60db408380bb02ca003c4aa84cb000e0dcc2b083a916c228d42c283891182))) (q (ReplayFast.packedGroup 6 0xaf452f41eb82ba01f42c3884901421b24332815d00fa125c249809103d611dc5058851101a207411f866705860ed4354823106be0c1c53141eb90a220ec5b08667109615941da81eb04620f441ea84490c6a164c319407d8d9202841438665092e124c4f9807d05da0f441fa83ef13c927ce23c80c304b60bb41e883f5088627961e5862d0c6a081430440c3807a030c029407d84b601f45c180f306b50576424815d0d921a9424f8b6113ae20720aec49f02ba20744248beb16c2275e428882d09a22c52140c8510ff21f94140882c92ab2074623884a82bb057414385878522161a0aec0a102ba08c440dc7a7103613223d3c4010f4d05760ae8586835b24ac425415d814206b417784c908020fcc1fc849d0c5a18d41028609005a2e0c054800302b906b605081ad04620a4440c881b81a603341b04819915613243d3c3f90c6906b60d6858790920ed6428881d0d522e1a0d6c0a1037e0a1c3328afd0b0e11dc00a82ef1156132425481ad08860e6c1da42ef85de034412d4587850e06fc24f847916a2007c2e083f316ba06e42cf85e900062ba461182b516c21266428881d10921aa437143679006209c4328815106e0d9c61742fd90221fc44fa8808849712e444b84a703ce1a3a050c0a104960bf435e84b512a61a3446d8433818a125a17ec0a10496093e4988573068215ec2bc856105fa213c52985ef049e1fcc40d882110320e3c2688433043229c43d38616849f294c46b883b0c7619cc4ce838f09a2093c186883085fb194c1d741d181be2c441a081d10a4e30d43eb82fd03550ebe5358c33094d092e050824b0b0e1af425a89530d1a2e140f487c713ca0bec2f080c50196126428e83d5075e112a3e3c953096a234c36e84928e4f0d845c580ed0e89161e05085610b0e16142c0884f10962554393458784961f1c2c349698bde216a4aac60b0d7e28c406f885b907621245618c008f8f1da430588231022216c4e686ad015d1da63b485f98c1621243568bc48b0f17e405085870d761f1c5d384b5170a1a323e3c0a10b0e1b0c12587c71297208c408883310b6273435880468f8f1f1c46ac8490d6220b23e3cbab0ed31944406424b8142158449987c704961614141c6970ed20a0c46a49338d7a12d44a9868d094e0fd460e48d592961c9e1a0872685071afc14188f28ed31da459e86a50d7a212c393c5ef11aa206c393882091ab17bc3ce87d712be3002393cac30535092e05086970b0e1c9c427880711aa0d0412548d58d7a11c44a98bdd094d201e34b86bf050e2a4a3e3c0a10ed31a5c427472781421a5c59e8b3b0d4a1af4427824b8e4e208c3f9824b10311c9e393885b0ffa092c41847278ac21c9c3fc876916ca19cc121816d04ea25a23b4c16d13b61cdc45187d08e4f20cc3fa8bff062e13440b686a08d2f1aec17b889712050286050885083f71b2c23a8119052607ec01689c881431a5c0508727178e213c3538bd486cf23541b344058bde21b20d4c7690352101456c46778d960d6229fc4010bcd0dde1bb881c823b0bb45f0835a8143214405086770e4e15e434b884f0d4e255441d811d103914f62bc865b0ca6196451283730926105628b841507de112a08ec0df109e285442686a70a4e27cc3c888a311b228fc3ec811d152a163a0e8c9330c8a201a050c7270d2e15ec2bc80190a7a196c32c853f144a07442a6814f03720f541e887c7004600ac0048be1009e02844e4806d00811f1e3038c068e5b257c483884909a229ca1bbc84f0ff20ddc41647278d2e1bde5ec884a8d2f1a5c428428189a20a0234bc9d717461aac41685731096312440e427f871e310c3fc880d0fca09fc3e3872d0e4e228c37b8697053531262c0857f0c5630e641d8523071e1fe445a87e504862cdc13c88a50e2d2e8e2b98ba310952db64f6805f04f22db43b74b1b8ff22034416836704f60c3458d4ba38ae62e8c5b08c38988f148c60c4c458df61be261cc81d0afe160461c400d8ff222d44068141001a1f92315c6c70afe160400c8293023211d4046851f139203dc3154c39987220ea621c46d0fc9310608c8475011a272407b835a9873148c1c787f916ce2cdc3cc88a30e761f6461c890493af0f144eb490b871e242a4ebc9d7103a30fe2bf883b1092148c2c087f9071e21ec4b08b36929f2e942fb894e83d714d4424881d1076212c61b84d10eda1aa41c687d503d61ef261ecb6110a220b440e884d109630dc2d486ab16412b1e40e884d10961fe440685a9158d30ee29a867716c230dc41d840b0f32228c39d87d90d4630e640e88b5048609ac22c86ec8f7b14d420588a30fb21ef2420c5f7108130de2fb884c986b258c4af840b01c53066416883b18321fe2619c5d909721a32537ca6f166d30c64b1889c985f20dc4ed8802985b20d44ed880098571bbc24b81e5018a008a184c3091139309e1b98496813b0dcc04e8492980f301c2ce49718a4e25c2612c0ed01ee02325aec3d116b93076200849298330e3c60bc9db114a2cda609c81d116a2812608c8b50e2d271e33689c6980f2a6c2a64ac784860b0c56344a991560d12032c0650951300614d883a97f72b54416416587ae0592144c05105112fde341866d10392fd6442800897db21fc25d88950d2122f657f844d0832166a2d2c1af15990c4e44b868704560d620c7c5a50cde) (q (ReplayFast.packedGroup 6 0x20435e86bf0269020603e81e301010c4e2b589a883c712d449989530d1a07a43e3843305f5020603e88c300fa028425c84bb0102236c217408180fa12e403f80a10626078c146824b010219920f1c2390e4e078c2fc472786820d4c3e9884f069730dc4258b0310b50c4e03e84b900fe0c4c12584a716ee201c1a08b9c862701fc03e80a10696078c18945f98bf2213a189c84904721cb45e286ad104d078e44b81c103c6079c25c88d305220c4c39381908e5b08e442488d70d5a213a1a5cb1100fe04d61a08513103901fe03e80a10d761cb437180798b7e1aec3478adb112e076c44284b50ec60784373839b0c5e18040f2893506961f4c23b81790cca0edc03c807f0b3e04d42478bee86971aec56d8697096a1b0c40e831711aa0d2a396c07d0d761cb425a89530d1a10cc476472d80fa1b0c34b86bb01421cc442187630dc61cb440e48438d76230a3b1c4b90976225c476868f03c21d8a396c2390fa61cb23b1c6350dce1122398c07d16222074361869711aa1b0c289472d91aa235a1a5c849105a20343f2834b0e62265a371cc330b9e10ba0cfc8a50ab905760ae856d0ad2200a0aec8430ad61fda054c55502aa06640ca822502f501f60ae80a10152067c143807d0d960dbc33284710dc60bb4259849317820fd42a246e384b2096c0ab80c3184d1b4e40e87e516ce20ec3fc88b500be0e3c5958b6d0e6e1914606407d90a202840ae80a9033e01f4264c2870cce2dbc424884f09a217bc34c87d712be132431c830b0ff215ac4b643a396be0e8a359c455128d15560a78ab28a53155413544c9903a2124427887b0bde1f5c3ea896312be2364359830b0ff222d42b5896d02ce2cac2948a6883df17bc2b4872c80fb02840ae80a9033e0a1c03e82ef0bbe13241fe8544833f2f1c054815d03de21440cf80a109bf0dbc24cc667101a213c5b387e50d4e17bc4cb89650d35067e050819f07d30dbc2de8763068a1514238844707d224a453d419f903a0284022c36f0cce2c244068b67109a30dc3f282c3132e09cc39989630e521cfc4cf87d7008a1e844e384530d4604940cf84dd09be1b4a0f7c851103a1b8c5b78bc71092203442782c310f617bc24c87d5093e1cfc51181ee925711dc59646e38152057405086e30ec6206c450881c92531b245208231074e18d2450c849101a2d9c3f286a910f625944cb481b88ee237a371c81d178e1b8a33ec81b0926125c5e089290a8a24f42ef86331452083c30440c58d9208c4148881b0926125c4948a0b0cfa0d842a280c50bbd1b8e3338849101a2d9c61b876d0d520b0c3ea86e30e7e127c4fd40a9815221423b1c7630c4d087623a81ea815302840ae821d015222845b4878906ed2286050842d03722074296c52d0f1305541458ab2858311d41468664815302a45b48bc7043a207441684e908f62fc44068a8d109e17bc371826f039e2c841f6872b0b660b02324c51d14ca1252054c21d01520572313c5bd0a8a151c5e08a828153028421680a883d70a5433240a98aee286401f81eb0d8e11d433282950032021c08a810f0bbe02a42a28005178224dc2494577892e12741b98bc10ba61512296cb8d183107ae416881d101a2a343f2805f03d510b63638471088e199428f85170b8604541b988bb0bbe077c31a421d843a21421f7c6270aed009e5f5866714a62124416883b057a0c3426883ef121614b43ea863b0c921f0c3bc873f058e10b45198026837316f42a285471782055c0a781b88ec716f42a285471782054c0a581b88e4b2f0437acbfd1536167a10ec15d014208745f58667103a2124416830d11ce1f5c4b186f5051a1c561858c208deb135440e421d903a2f1c5f5884913ae127c10e4513909220b440687e5061a1c3452488e689ab2a3441687e504ee212441687e509aa1cc4184415d82ba2142239c6c708e2199423985c283d7090c13781ea86df1b2c23a870682e70d0c21d8030825b258c12181ef0de20a7401b812d02e62caa184c24304ee0c2214fc2ff07620dbc20d839a82bb1bdc0ae8b61053e144a239c6c7088e11cc28b80831619170e36384470a3e145c0668373023600b40158ae10b2718d431985c30c110a7e363884b053e2c3c143829105262c2441d892b00190a7e40e8593105a0af4336826d0d8e13a454682430e2a0a7c2238517093e1bd238ac84b103a0a3414a8b1a8deb20b43f2889d0e66236435586848b2713a42388475053f11ec431829e8a2720740ae80a10822164a13fc92b04fe20ea208c6c70cca11d42388017041630e4425412f8462065c0cc812f0822057c1b081e70de9082e1188197033204bc0bd820d041618cc289835e8b6b148c399873712c61d5445187d708a611542fd853b13de22822c9c86302ba0284363866508ea11c42748b6108f60a7e336884b105a1f94546883b0a460af412182770aca2274399878711b21cfc2da871501b328cc06c829e8b0f15a441f446392c6304a21bc84b0f1221320aec15d0ded0cde37881ce82bb057442441eb839e258c4a2415d90a207ac0ae881d043b125c04883b4804f006c3b1850d0e4a1b443818beb105a134454487dd0dc21f6c3c087d50e7e1f5c483830d08ce118c1ce847705021f940be810509ee0cdc21b80270439118e41d8c0b071e1924540846287df2fac4a743b58cce20b4546824315de) (ReplayFast.packedGroup 6 0x30c224cc6bd096a1a3434881e904920bec06580cf0932137a2fcc2970cc9137e416884f0ce60c342f786a30fae1f744b1895f0dc21b343fc84df107615a420544df92560d2a24cc6bd096a1a44124868d03d20bec05682b50dc616fc588849887cf11c41f34499939a08fc416884b186e0c3435187d70e56258c378826f113a114c22a8000856f01f403c84e109c6132c1248045056d0fa6238844714820054560427f86de0464149847510be1e92022cbc710a200c41f486a7109e0114353884f0a5e1264443852f0d4e213c00b85f904fd0fa64288bc707d21bdc5e2857b09bd0fa63228045909615cc1f480448c8b14bc24c8645110f0dbc08c829308ea1e962c080191391191629780170da617e62c0812f852204bc5204499845215fc2388a031482180456342b789d2036623d80d883831b1c2bf844712450486113888681b309245e3823f105a214415b86ab0ce61cc4186868915120fb43ea88d90e7e036203cc07d00f207040d4881d0c7e19140e08639024209245b788d716de132c424884f0bde1a643eb87d5120e236460587a50931144e364829104621d7427280fb1421070632286390c7e092440e882d1092235446b8513061a04ec234883a835324c459d853480f301f403c81a90996092440e884f109219cc35685ef0d321f5c3ea81ef11b220ec0e08bc70f4a17e424cc4e5027612620e0c84f0bde207433988490d5a1a643eb895f137a09244988b3b03822734425884d0b4617e42b185330fa217b42c2829116011e9642786ad0ce609245e3885105862bb45e685a301b91266265884f103a2124356823f01f603bc24c89311676070435f884b109a168c2b187a5042617b224cc249093221423d2c35f06ba09b414882b50f4a1fe20d4c81d024309240d4812090bf0a4c23b88e283530a4c3618bc70d9221441e288d7046216043ae84e501f6217a090c2490d8622844284079903a01e4090807c827711dc009858513f2139407c80ef0f8904862658249105a213c1a08673061a2f3c28987d70fba1b84090400184de25cc126813b000101e640e807d11aa222c42886e3105a132c0d4807912c22a22371c6bb0ae61b8a03cc6bb0492273442588d70b021f4c41d8079186e0a6a0d4c249035122361fd844c9117207433d8beb0cda08fc32784cb08f620b4424873115121a24186849f07da12b43eb87d50de2236439f845506a628cc04886d109361c0c20e809b01ae1392443c5810c5d2216229839112b521d63ea876090e712dc292485f821a0d7a096c31702590fae2b383ea90b72dfc5d848438ce22b122f5c6b50bd520de33789a88d171a2c3ad46cd8d5e2a2a360c5cd122d17ce35585f28537159414d46518ad6234217bc6c105ee279c48143eb8ca20faa006c565001904be366812e8fe7292c01147c7814e2cba234c46912151e1600e8b8887270e4c484462b8c560dba334c27b10e917ae33485ea8ed30c843c247638d56307a398c6ab16291a2e345888a8e5b165c44647258d922c3a344c6ab162d0cbe010832e8c3b1aac59445fd8a122c8a298c3210a6117ce32685fc82d7159c0b544178042105a219c0fb17ad0f0e443889e86a719b447e431388d2187217fc44716150a7e1b68a9e850707a455640a18daa1b4443980a1078505be1478a78829b17142a340a18be605bc2ac408189a2288203fc5bd068901f603e807f0d7a12d4461407f80fe01f4040814d01420734427884b160625a20e6c5c50a8a1c942a3414d810201fc03e80a1039a2cf40a38283051a0a7c44b86890d0e096c12c804d03b205345fa428380fa020459d807f109e20740e8c3410bde1cb20e6c07d01022cec03f8341014207342e2854703a204d43da859d0bd210ca0e8cb3b0682207459d81a8839b01f40408b3b00fe02840e6813512961da442741cd80fa020459d807f068220740d4c6730a25051e2e28a4f0a8d04d609a85c50a8a151c1bf8153112e30aa09ac29508ee004c3e98b3b053e12e425d88970d121a1c0e68147117a06a41dd82ff0b3d020603f80a100fa020435286bf0d7a1cc41a980df051a04d4588884f050607441858763104220943f984d102da0c4a3b1c79d0fae1f544b18a3f0ec5074614180a100fa01fc04086bf0d7a0d4c09a8a530f8e05540ae81d08f8f124c5e0854a8ec70a34249830b077a30b44b885a313fa2c1238ac963051a1c544164283814201f403f80810d7e1af43988353109e04d414f8a5305050a7e23b849315fe0a7a1a9c81d01021a9403f807d0d7e1af406f879d0fba1b843eb83170e62213c090c963161220b4406835303de2514497883b00b60482398c81d00fe01f404086bf01be1a94396c79d0b0f1f5c4b1834b905a0c243f2418f87ea178209ac07d01021af435f86a500fe028444b8687026a063c393881d051a213c06f879d0fae257c1a542838506158c2c34283850607421a5c84b06962e743e88151002628f2393c1570a8d063e040807d00fe127c35e86bf0d4a207406f8b5f031e078e5af8849105a1f9442684d111ca26ca0c7c85f106e1fb45a588e50ec104d603e889701021a1c35e86bf0d4a01fc0508135031e078c06f8433903a0c5c3ce87d712c60d4e416880d04de304a0f1c1530a8d063e1a98295109e063c009834a831f08e44278849109a212c2b184d1031d04d603f8b1100fa))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc3e2802b023d04d6268890712c61ae422e83930769041601388490ad61fe40f187dd0dc21f6c3c087d503de20ec2bc84d112c61ae4305880d026a04140d287e50b46183409d84f1093e151c2a2814b17a104d64068b5f026a2e34426866f047a0c44137875508ae09920d2c027109215ac3fc81e30fba1b843ed87810faa28fc0f7883b09a2258c39586b90c16203414c81050fca04d45c6884d0cde163c11e831104de1eac442875503ea049c0e58455034a068a082c6b904fa041427b860f06760ce416482cb062a087a0f1c4d1168d01de4b1882d101a01dc0b8c7f904f622d411e87aa80ef000401381d30e5607bc41d837510921344483860b101a20b422987e516be01dc31d895880ef20b442487e5020a09f45af867b09a21c0435c852f08f605c410b841100ee20b442486b90a1a006c3d187750b7612c42c481e288231ae42088a7e842f1b9410b874a82e320b43f28b5f0e0205c403bc05f00ed114e4af8963101a04d45c685fb076a155a0b8c67b1092134441686b908f61f94082845302e20b2400d8775096213cc208c779042f233c5a34171909220b435c84d10fca0414229827d02fa14bc208821702e1114e2188a7f0efe18421bac579105a21244068bc710a20b343b687d511b21e4c2d183748823184c3a8833a82e31b6437f850d0e22241c4b1872b047a09bc4b9824d028a29d40b8894300910fbe619889283a720344168849109e1b8c5e3885117d2074c3eb8aee83a7213c3718851059a15cc39581d3186e16f41bac547026e25ca0e9c849109e1b8c428876d03a60b564b787f883a7213c37188510eda1f5446c87410956199c16a87930e5614bc1ba83ef059a074a1f7c17d12be241c26886d50a1a1b443cd87a30ae216e41c78b490abe05c43594375909e1b8c428876d0faa23643a084ab0cce0b543c98a3f12be1cac26882cd0a5e0a6423d837503a7074c4b943758a1a006c38e87a30ebe16e4293883712a217ec1ba83910b210006000880c826b161409d81348003000442483ef1095086e10d87ac87df213c2f784d10ac6148c4168b470fae258c4af87490bf60ed61c883a3847a0c44137899486ef1a34459868e866f0f5c05d4281874a0022000c02700021aec55484b90976224c476868e8003203442882391096148c41682cd10922fac140823d15de0c441638073095a1f5c22984550e560002195c26f12c6241c1878aa504ca301422e430b8bd227c2163c667047a0c441378336857f20b44258c3710760c442b287bc856f0f5c0db800885032124416885115de244c3a041b988e215e433240ef80fa138c27082870d9615cc0d486650372140c28080ef04520d7c107863281df182419580ee84d709ac04486f684d701f427184e1011206a41438031109620ec2b28b670822160461d86d3003217f4127c475139104b6096881c83a309d43d541a98afe0652096c80d025a06a435e83ae835306a403e84cb16d22f3c3eb896303a107e62bd82be83a321441a58377051a15ec18541a980fa13842b98195037214b20cac6c708e2111c3328aaf158104b6096880c83232f6c419412d80fa132c416884b0ce60c340968697096a1af4346884f0b461abc2f78987135607e43eb838f0ff2258c41d87d3069504b603e84e309c200c441684cb16c2214461e86f70d121b1c30085a3024207044aa411d82aa155406cc199032a08040bd4027804e011406c81a910a2011401380d9101a04b440e811d0ead04b6022802701b22034291828700fa2e3442585bd00fe15cc2a284e503720dfc07d82ed154d0366406881d0112214406c80890dee04760448b6f1092213c264887b0af21f5c0f7883a81b3036440e40ef8ae61b24143862d0ba204742ef40d9811201f4428866d078a03642728851078a19b403e84cb16ce1a743eb890701de302c42f83a281df2144336807d09960f145b3869d0fae257c4b1824301de212c2b9807f0a26213445a855f08b609aa077c8510cda132c1e28b670d3a1f5c4af8963048630fc28987f9116a159c135845b0ab503663648287099603ec077835f16ce08c434e82430ff222d43eb896312be09ac506885f107615b44d6408992622cec4034027804e207203cc6510fe9012e4ac895d061100de1218c4512b1009e03e84cb008a20b440688d515121f5c0138697006e212c12789630e2a0d2a01bc82d061a213c26588d515ca2a243eb81ef1076074409d88b4804f20b403e84cb11aa2a243eb8851004e213c37b81ef107615e438a84d4804f2354424807d08f600dc4258573004e06e42de807f0a8a151c15f84e506fe0dec0a78157050203e4077800900460a3423b804b0111009e2b9860b10a220b426588d515121f5c4b188eb09aa0a344ed85550ff205ec09d81550322009c1f78664806f20b442882bd00fa132c46a8a890faa1cfc46c87d7109211ec32685f317ee275c16383ed0a1a1b4438e8703105a0af44b1830d0ce621241da8243025a00dc14e86b3024e2caa022c07d00f20adc40e84e109c603640d482490089137e14885850cc9036606c84b50d7a1a342918b8d0b8a212a06cc4e90996036224cc1c1006100ce01987aa83d716040f542b7903a01f403c84cb047e0adc25a86bd0d1a1a4424c8b3b0d86234c1fd8b11186e137c23884750ed5137e2908b6702321a8c3f287d704e6) (q (ReplayFast.packedGroup 6 0x200c334886882cf1fd441a816d106d04fe33d866712f626da09dc1e9060903161ff838881032fb41bb40679772041c24d402792ce1a6a000c0c500020a1c01382db04b61cd404086c300ce002c424884b10a21fe41e28a770a46199c15882ab01860c1c42f88e710761f5c1c7895f166d0316040806700021b0c5b0802700162124406884b10a21fe41e285230ace09c433384d1047a031442f8b5f18221ccc39b89630f0e228c3eb877d027e25b438f83ea818b08f442484d10cce09c42b3852314a620ec442838f071a16d459b89950f22228c4af831f0f0e1f643be813f07d61db2040c8490002009c04080670016212c427884d116a158c35684d1106d02060008b3b0dee019e00080271262020439a82db050e053c0ab80c50ae61b24298806703660b2c05385d10a8a0df4004406782ae053c03f81050b7a019c00482a3006103160008081050e009c16d825b0e6a055c374893116de059c16d82670e5e008c30183230642034401883d509350206000813b12622f1c01381b7018a2124406884d10a21fe41e288b5047a020413884d10fae1adc4b1895f10f2157a062c0010d9215cc49882310522144c062881b0cf906de2b9807f020a16f41d68547036e189c3da82b706f60b7c566803100120c8c5a141b78d9215cc1188929127a18d20b3c849109e21343fc856b09a222d441b413b804e00044988b6f00162124406884f10a21fe445a85ef04e215ac333823d0eda04ec3eb831f063a258c4af871302ce300c2ae413b92ce2e82083c0a30a4903760aa8b7680cf0df44378b06800300040e9806701ba1a5c083884b10a22fa4589410783a6000406e869716c2019c29a8beb16fe2124416884b186e213442884d10eda16a458e87d70faa12ac25689bd12be236451f829b0d0617cc21b82b50dd62ddc3918137039214e206ec1d30dee074c06e8001004e0b9c4f4834100ce2e7206ec1d30dee009c00082e700ce03740538acd03660c640ec83150d1d0376000834100ce074c06e8b9c820721943ff856b0205037601382e716ee054444b82cb03662b9c1ff83f5014a124c19d800880cf009c00080dd00ce02ee0db81cb16b217fc01880a505622efc55a40678002037434b81d3004e072c05d8107014e0cf40f8802d00ce04ec02781bf0cae094c32d85a5055a08cc40c8432837f072c19e802d014e019c09d804f17d62adc01082c4820f02ec013800101ba072c34b8beb03a600241eb8339020e06fc0ad8bf3058b2d6c2f4882d1096190c3fc40bb804e000406e81cb0d2e2fac0e98b6105160b1405d833d05462ddc55b82b50b820f445d9849f109220b4428866712f6243a19ec0a7065200c41e182ad05060d12151c0a7005a019c09d8257159a0604151413b814e01044d787c680cf013403380408177009c00080dd03961a5c5f581d316c200241eb8339027600b408386410176127c424882d10a2060448782b512f5072e30081b516b104ee1eb800101ba1a5c0138339005a041c05d84cb03022ad45ae83fd0bd21ee41c5839902762d7c22e89070fae072c3b6884883972fac0e58838867300c419484a9003e2c1a129c0a7156a094c1e88041135e12720f8ca7702b6079456640dd83a6009c00080dd0dee06dc00182e7157a27a415880a310fe308c19f8bba81bb009c00081f106ea037412c825f051a030c15882ad035e06d41948339005a00242198607009e2d7401140dd956a0b8c1e883390012029c19e849d01ba27721bac02706ea056c53b81e703ca0cfc1554375804e0a2c0a883390012029c19e8b7b0546037427289dd03020f4455a433d8bce14fc45642a3814e07cc29b849d05460f445be825a86730f5c19c85e70a7e0ffc5698107067726e4272433987ae2ee43318bfd067a2bf20f8c2e7167a07c418ac65704b107c618a815b03ce0cfc0f8431582a2225c57385cb0fe50ade2e889fc83df007c00e85e283a7009c00082b703a615cc18a81ef000e053c45d801f17e60b940518b33055a06c4194802d07b62e6a0f7c31503de0b2a18ac01d02ae22ea165cab50046028c0d942c9956a2adc12d8157018606ca0f7c5d103de1512163c38f166d07be1f882c683a70adc0e98027000207bc10f8849105a213c42687f910a213442d3856b043217b215bc027000207bc15b857300fe04142de83ad0a8e053c0ab82c9160e2ad4011886f06520604004804f0f8d0b261e882c786fa0ff45ca42b78002009c10f81d304ce2c1c1838217056e09b4424882d109e1fe43f284d10e0a2b443a542b7956a2adc12d815701862ccc01180d1009e0adc24d4217851a085a133c5c707a22ff44ee8bb9067a0f2424e80a716e1087e2bd8788842f2ad455b825b02ae014401141f58af228aa0f7c3af05ce07bc0fa8687097212ec44b87a918462adc0538acd0cc223740d384f90a9107d61738ae711b617642ed80a31666237418c81b1065203ec24b41ef8b8a1ea42a6800f0a8d078e24f833306720ad427789110d25074e5f586e30681072e5ba8b44826b0e444ef41058ae62a1a03bc0a3056500ce11e826f00660b1a000c001004e074c03b87d70bde20b442481e303a501de013800103a617bc4b1872b004e00040e9860b101a20b442481ef107615e41ba80770ad61fe408286370c7618f409a846716be0a54009826f0f56099c0d2c16300b6) (ReplayFast.packedGroup 6 0x199408e83290a6e278c0a8814902a70dcc1c8411d805a029424b83730a1608b42c940fd800202e43638581043a25d407e8329006210fc07484b706e608b437381dd021704ec15540fd800202e405286c70b0208744ba8497093e2144333882d101a283435589ba81c314dc03580fd02160f92039c00101721b1c2b980e109c2138c03981530062047419a89770406081c477862f0ba62cca19ac3350146030c2ef84170046111449088ee866b0ab41598ab503fe23ba08ec4e30ae61b1c2fc8501023a25dc169c2030c65054e039800101c2138c27080b90ae61b1c1608627006204744bb82030c6623bc31784fb0bbe028c24d8bc107b6001c52d411d92ea047405188bb02c22bca08ec3e5056612dc0d8849b1782296a039c0b9000203843638573043a005c08e84e309c200c40a984cb0d8e08744ba8b7f044220b4355831100e62432110c8390622216a0a9c5bd0759038605c857300021b1c0708153005e10fc194822105a603a425b83730bbe1b9c172c1d71105088621f85730d8e087407484b706e6177c11686e681d31474074849682a7000405c80e10442054c169833500620b9425984b706e61d4c22d42e58d8e227c172833d029e055c1c843a1913e06c40d38391879a0022172cab505ca111452e433585a615cc4ba86c7006217e42bb80a30bbe22ec2a281610f6a2f0415584930a162d32169c0190ae625d43638475058215dc051803f1432177c45d80870a8a05843da8bc10556124c4bb8329040614443194153800215cc363821d002e00c411388ef02a612dc051849682a7089c2b985df004604840a985ab0325088636381050b7a2f045bc89370702111428b84750c9103862b98001014a15da05cc00101720114096880d01c209ac044818d9046209c072882881c30004022812d101a01f427182c9002e047436940b98002038427084e301721b2c0c684ff09660dcc01882211555063600080b90d962be437b80010172038427184cb031a1dac164c36f0526046423a89c90af60062127c2930232093a0c6c0b901c2099c00084e309c20e4418d41238d960a4c62040b98002048c25a86f70002048c25a837301c212dc259848b091a138c27084cb0a5e061c05c8ab5067600c20c3c1af0a4a167a091c1230dee038426582c9098a048c00084e10d7a1a4434682eb05ce224c1fa8ac911c2015c3b5847509360a941538187105a213c3578b9c830f0a54332808b031a061c3e042c9824600040f8c6f703ab1af4040412381c2132c000852f03f62da41698b7f03e2037c4db80b90fae1f6410f895f134605741d083a9109a169c4ab87f881732f1c0f88b7f16d226dc22982c90fae1f741f68b350cfe1cac4b186e1105a0c444b78aa504de25cc091833503aa051405c870e85a700040fd80e109c6132c1338067178212442088329173e0cec2d182b5156a2f1c5b489b70faa23643ac8850859328bc3eb87d512be236421b41fb8d7a0fbc34840e180020ddc37b83a500020b4c3658377082a12cc1b9846f003207ec164849f089a0c1c070446f852215ec115815306de2822226c2df0d96207c16e82ab03ae1ed433b865b0a8d105624b849301462f0422586590829112e1f8888f0a890b261438af7059103865bf8bc710a2037c42786a701c224b442743f78d4e199c2be43a580020ddc1d286f687a71fb407287e8874b000416986cb04ce0e945698381020e0f54225851d0a2e045c32c83f10045041e569889f16e2041c24a43a584ce12dc1b98525035e0cfc48b848f04810b4e00083770dee0fdc0008377074a0b4c00280a70a6e227c24e8329096600bc1ed42d380020ddc1fb83a508de124c5e083d305a6001c0a7853d11710b4e5e083bd03e22dfc5b48bc708a60b4c22684550b4619fc3eb854d105a1cac4af813712e62e42169c0df05b2060c29385a70b1a1e7c169895f0f9610de21b83a887a700041bb83f7074a11bc03783d3001111be000849f096612dc1b9845308b7055c48c445383e22dfc5b48bc708a6115416c8183118a264a1e9c49709262f441e680a307a60fc42bd88fb0a7a196c32c80190236286404541f196d221b4422883903e221aa1d2c001074a0ca45cf85c917110e9613380010a6e1cbc583845b00120e94051852502c2134a22dc3d715a60dcc141891688af0b6418880e51065115606f869a88a71f5c3ea895f11b20ea45f189a71721113606f869b0fae1f544af88d907522f8c21bc793172107c61c7856903e110461d28b0707be0acc2cb889887ef00041bb802d014a125c24e84b306e61d945e080ed11f61bdc1f8c54b03ce15121f5c0a514690a0619b80a50a6e0a0219bc02b005a0cda1bbc6bd096a254c1bb8af905d6224c1fd86dd0a3a145c5cb847502350f2640b8b2710210f0e4af896c876b029c01880410676033c56543af8802178a1c8c32100610e360bd819687131afc1bec68b15f10dd6410883113b61ff21a2c8291072276c4024315862a212219ecc2301460cee30d82b08673205c41c8af51009081631a862d040a08ca0afc15f01b101ce5e387e510a220341668072862b20ec23787e4858b0ee41db83f708990ade6178826854720cc4ed87fe84ef20b413b87e4823b15ec145811c84a720b40df880c83e30c440e9cbd312a1072613782750fe106fe137894080b3033c02c41b7902a))) (q (ReplayFast.packedGroup 6 0x2960068001001e03bc2bc806b00ee00c42708537014a04140a581ef01c2152c099837f1672008a082c9d5014903860f7813a814b041c21a407781de138c05280e080d700ec01884e100d500ee2718280801f0004077800d0af2003c01d8077005e041402b8005014e0cec1ef82b3060a007c1b983db00e5015e08881b105560acc02b80a30276151a082c02f036a23d4106810511ee0442082c1051439044652d810786f60022082c05716e501de2bc80ef007605e403b40ef896a07ea03bc03109c214dc034806b87aa041c25b818706e501a6035807701720dec1bf854300d2002205ccaf30a9501de579854680d701ac2a5854503de0582035c37b06fe002402b854700d32ce42f140578f6a01dc0b0405582da014e2f78026807702941f583df06e5003e2bc800108e2004c10e82950d7a003c01589c90a1214dc0378b8e801f08dc0bd814b02662a740cc400d800202e40068045025a2034077826b1039003600080b900a6003439a82db050e096c007803b002e030c1588a770b02015a01dc36f0246160400c400f8d8e0a1c007832305b61cd4164814f02ae030c1b981b309362f04082400f85b621f41ad81190185003602980b900020034191832102220004363857300621384007841f00d61b9c2e985df06e6045c034400f887e1384319822f068e0dcc28e400d81720004029800f005609fc01d8055001901ce153849a807708a400086c70ae600ec47782090271003e05c800100a6003c039811180aa0064097800d901a08f400640fd907e0b1c3ff407380021b1c2b9836f002e015c313860909c2107c03588ef0dce0b7c50785de80d708bc1b98492801f02e4000897500a600ec02a801900e60484097839f0a6e01ac0888031001e13ac15f80fd02730b7c155400d9076003442540fd804212cc07e400f887e1b1c09c800f06e60f3428e8397022e100c011412f8c56138c12741218b6e0c6a039c001007625d4363836f073e14dc039806b022200c421f86330c5a08bc1b985e501fb0f341e5822680e70e7c1408031087e065c31640558d8e1604097821d002d00ee00086c70ae60dbc00b80570076111416f805515e628ea02ac44505be174c2ef862906e6045c0518a9901a900ee319862d045e17442ef837305be045c05180d50a3a14841ad8a3500aa00ec27083b480af1b1c148820b1481014e05c800112ea014c02b80730396048205dc2ad0556028c0538a771845015e02980b9000225d403980570c02048202bc0fd017200044ba8057099602ec18388510cce218c34e81a78fae258c41681711019042e333869d12261d6205dc053017200044ba8073024206d405d859c81d313ac08540bb80ee22aa02bc053017200044ba80730d8e015c074820710a2069c311859d0175069e19a8b4c81d3015c029802f073202e4000897500e614dc0748b99035e048605d885081d31b1c0748373034e088c31882830555015e02980fd003202e4000897500e61b1c428805704060cd4317405780020484222802b12ea1b1c29b806f03ae12dc288850b00ae021c2fc41d78742125c0518023044618bc108813b026605da0d7c9f10f720022090c6c70c66088c1b980e8823b079c48c4053800202e41cf80530d8e04740908621065203b432c851e8243047400080b912ea01cc1cf805310a20ca405280ed035e197c090837303c2075c15841af80e602e40008975073e014c428811d0652188c1f58373017606bc2ce4121866e000208ec001017225d4039839f023a048442880310bfe02ea08ec001017225d403980fd023a0b94000833d087e00c219ec85100020e7c19bc6c70c620cd60cb80ba81d303a423a8516857f1e3c45780070062089e1cb8604832f1e14455411d80e602e40008975073e214414080bb905a1aac15f405381fa01cc05c800112ea1b1c08e8053065200b405281970c120cdc05d83850866002455d8373156a16920cbcacf088a2ad41588b2503ba0e42029c00101721b1c08e82c101fa01cc4ba853705ca065c0908031087e1b9c2ff80e909d60dcc0298416832f1bcc3178ab5160e179427581e71845047607e80b9000225d436382270bf20474194802d014a125c24e83730a162b3c2c986090b320784158411d85ca04740908031087e1b9c0cb80e8844f03f400c80b9000225d40398b610d8e11d44288227060e0ca401680a5021e03dc24b8087093e12cc25b837300ae1d4c2d288ab056a078431785e910c6199c5714227844e0b961728232844f04740908031087e1b9c28b819786e60a0c49f4121805a0a04304411d959e1bcc21f88a9045903f605c80010d8e160410e801701fa13842718031044e04741458665032e14041068632823b02e400089750d8e160410e80fd09c2138c018801700e604744bb81210b4620b4428880d02a72834150411d92ea1b1c1138581023a0484379833507ca0acc0da84ea81fb000405c86c70b02087400b897501fa00ac113833d0516065c0cc8b5702ea054429b8152867b02e407e8227005600043638581043a005c0398975067a25dc5ab81210de6064c0f3839186e607cc2f2433d817203f400086c70b02087400b8975044e160408e81210de608b419ac0a3004604ec56e422d8eca125a08ec02b005e08242d582b30556064c051816081fb000405c86c70b0208744ba80fd0516) (q (ReplayFast.packedGroup 6 0xde41db83b30b0610e444683f90d25052e2c2814a82cb0a3c0288113031105860a482f116c5052e23b828f0026052c01680a902c2001c578416188ee0a3c0a5810d0312014400980a9005a2b0407b80d902a2095c01188ff07f20fec34986f68297052c026806e829724ac147825b06a21f4a09dc00500dd04e620c84250a3d04d62a286e70c6a0e9c49e413385e21afc347412f8d7a1a3c346812d897a129a091c2cd04321ad43a6833282430b3432783110e82073c0bf87ce823b2fcc611411191d2212a082c135114d0186451896c8073018401c410386b20d7c16f82ed03d2032c18140ef8486256a076c541109d03ae4278721107501ee1ae807b06b103a6151882281c30a3c07540bb869a0d444e440b99536167200bc0170325029e1c7816d04f2017c5758b36814b22e452d815900420e02051c963037d0276333897b0d31022618888388103020c00a407f8cde163450d89b080fb2124487882c80ef1afc57c4069847a2042033c311004d0116513884a8083161414a89c480770c8c018400f8d8e160410e400d97b62e4a000c001001a003c022807d025a203427086cb050e02240d481b904d60632007c001001a11c4007804111c6217c2bf8447050e0fa42708725068600ea020c001001e1b2c006847109be010439a82db050e14c412e81b906c2096c53b811901860ac2020c001001e1b2c1a4800d00821bdc19086cb08e206e458c8321064605ca020c00f0712010437b405787a61fba020c001001e1b2c006847109be15e41b78015007613842718ac10882141c16f835d055607fc018403b88e21b2c2bc84df17ba0b7c11680b90556028c1bd87b500460b74269400f80020034238800f0d8e15fc2238665008200ec0ca82c109c2170a020c05709c603b428f403b807600040068471001e15fc363866512ea111c020847309c2138c56080670afe062c01886330c6a082407440418afe1b1c21684e109c612642e985df06e6028c1f380cb055900ee000800d001e15fc36384470076010423984e300af25dc1698328808315fc21684e3008100ee000800d08e2003c2bf86c70cca25d4223803b008211cc2708ac100ae019e2fc808307ce12cc246876480af15fc0c580310c0218ca020c07f0b7a1262007c001001e019c020805700d201dc5b4806b0206037c5ed80e50c86200a03bc6bd096a0b9c3484069801e010402b800d000203bc03b81ef00d22ad42f1845b03ba2b32034c001001a003c033804100ae01dc2d180ef16fe2da42bc830708e212cc220837f07ea0ec41c58493099601a203bc579010101a622a87d70fb2257c4d180df0ff205b4034855f10d101a62b5806d02cd015e00081d500d2015c03b8ab50bce00742d2811c80ef12cc1e88b9712ee0ca410385a080d3099c02b85c906e62ccc0da8597172e0ca2020c067001e000403480bb056a0b9c55a82e316d20c045b0804102062dfc5d687c3119e23045ed404189662da418083d1159201dc2d18b690cce115c020868309961f0c1e688cf00120c2c34d407787a22b245c08165001101a6033800f00020034238857901de2da403484c516fe020404e844106fe0eec03b8014813b2ad449f85e28103151c2a2814f02ae0dfc165407781be15e40008217051a007c01084b306fe155411d844b0a8a05dc24985a309960e7c34c82110faa066c51f807700e621a203bc0df0d321f543ec89a3147e01cc41a806d100101ce293858e80db15ac4ab406b96fe2da44368839100a21ac46089610ca101a61338b0680cf003c000800d08e216141458665043e1af437b4057973e0cfc194837309c607ca020c4570215003e0068001001e0c1c020823900ce01a4035806d16d2015a036c6bd096a1a443468893054a22b2035c001008207c2033c041001a019c0004041801e0c1c00080ef16d22f1c02080590cce01ac0d3845480d70c1c03b806a80b32da44368839102e0ce44028405039208f439b856b02da228c2ac863f004d010600080ef178e2da40068579001e0c1c034885100e62dfc040849f07d60ca4036820701c2029c56680590081020622a87d511b21dda039c001001e0c1c0778851178e2da40398077973e168c2e4852506e6028c24b84cb06760ad408540738002003c035c32909c601ac2e4809c80d70cfc1b983ea80d311c40098295184a0ca4017806880af15d406f80570cce1a6c3ea87d911b2268c3ac8b9317b60b3417e881480af219c4368839102e086c402400f801a00040078067001e015c37b406988e21614009821d052a2b0428a89c880af015c017800f0002003423886bd096a1a4434680810fa60ba444984c5031e08ec22083ff00e608440bb800707360ec42b08b9d105a1abc0db406780ce1bda02bc00f0002015c37b406788e21af425a869105d6224c220812880af0e7c1bb400f80020034238857901de003c03380150bf201a40178ac10a1e141444f805680d3019c007800101de00342bc806b02f201dc01884e10a6e01a2035c00101de01aa033c00f000203bc0068579014a00ac036806701c2029c020805906750386015802f01c200240ba814b16e50386274847b06f615141f885a306e60f342f184cb07ba2dfc5e38b69136e08843ea88d90eb21a0405f882d059e1dca033c1b501c2019c47b800880cf0f5c1bd866310e6019a070c9d313e1) (ReplayFast.packedGroup 6 0x213c35280110c7618e431b81bf085610c4082804d160a207424f87610fae1f543ec895f0e86268c0a3884b0002044442380c90126121c1408097012a0da455185af01410a0631d86370501051e0088b05093e0134009863b0c6e15e40a681470dea211c1de828181921212082c6bd10921aec42781bf0856004c35f882d0d4a004431c82390af205342a2837b03aa207418687610fae258c4af8253020a15620eac1f90002224c1ec86ef083e022c3da859c837f1afc41686bb109e1af43528011037e08e40ea880c83f3167c37a87b51126022c37741d580261af442486bf105a1aec42786a5002218e431b8001108e032434c87d70fb21f6c3ee895f13461e0437085590c2e058c10982190ff201043f2870d09ea207424f88930ddd06fe424804d094e2c1440e849f0ec21f643ed89a30f02185c10c87f909e22d7c144818d8002130a0c2c9830ec1004e35d883b109e1a9400088470bde15a412b40118002211c0fc80111076004c35286bb0d7a213c52981be8027004c000884709ae00440fc85cb004218f431d86370d1a1b7434789e70116167c15a8c0b103a2d9c0cd87670e7e0a72009c01103f2000442387f904fe004c11c80ed8b961a3436e83fd03a9004e41d856d0c6e1a9435d86bf0d7a032442780ed105a08642f789a4802307e42e580010042007c31b80a9109608e40268133025e20744168849002223544298a8d123e06343eb87e512c611dc14689db0cca1fe435d8013109e26ac1c58b53157d00462e5812f1092013440e8133073a0f742b085850afe213c1a0882d0ff2086445a8a8d13b609d43d9873712c60ae415d86df0e9e1b540c28705002102a62bc80a883f32d842e381f906fe15e42a241f996c22f1c2e381f904ff006441d87f90002211c31e863b0c7222d41c784d7014e2cdc3f287970f320a3437d873b15ae1194605846700b6023408c81d1105909ae37d82678626212212bc63908162584550423b8a8a151c37a87b5040f0a7c20f859c834b158c2f884070c210146016805082bf090c2078a04823f11dc0098585171e1f14002811f005a0e6c16240c98d7a081a045c00104ae1a94005849f10a6281c0458b5f105a21244c887e481170004260804d101a022c00084c104ae1aec352800b093e0322079c2b1055603cc19440c9852a214c4168847109e09bc33a823d047606dc0518585002611dc0d2408b852a000450384c104ae214c34386bb0d4a002c026849f105a2124423884f109a19c449280a30faa1f6c02d87430f0212142a783bd10762ae43608585002611dc3e2815f01160324054425780021304026800b1276281c406882d1092211c12b87d31816241c3eb892484af08f45af899b0fc908ee41d88471092281c52987af1316068211bc849093e1f4c3f28b5f140e2642117cb5f132108b635484cf12f108ae15682dd018e008a006c2cd001908a650c8166844f241c5038c0a844b1fe442585230ace14ca0adc1e702b5081e267884880772d04103803a8313281c0c4422388ba310c41d4221908e20744a6821b92ca27fa108c9ff1192117a0fec69903fa1a72105c0d911b612fc175869083ef135c0fb41fb850e1b2c33241f38b8a07c6346854507fa10ba074c9630de2148c0744051805e0ca2026c0510d761af402680010d4a2d7c0d9c847109e283433885ef038501460d9800100a106ce173868f0d2210040d98003023a299c0118319007a0cba08ec01d01a22a3a028c2e70d1e1a4420081b30f1a0774011811d01a204c4547404d85ce0a3412c825b0002014402681f103b2008c0f9868f08021a420f9c2e7051a096c0288001009a07c412c813103b21afc0f9802b037621fc0048023005a1aec1e7897c83e702ac19d8329055907c61738889157906ce173868f0d22232c46d85db018e2fcc0a781b283af19d454841d58b8a2a120a4c999005213ca070c0e1112a05220e6c16d0d36009c3eb86470785072e2bd85c501c207320e1c45f09ae29420dfc4510ce2135c4ce41b188e206c20dbc4d70e1506c62bf8408835f034c26341a986de0464315824f005a23ea0d3c7d70d45066612187f914c2213a08dcac1005a27e428b851f019a046a0cac4710af2111c3638195037200bc1438aaf159e108c1dc41978d9611c426f41938506034c2a683fd06da008c0ed859e831f03e4046418d921e259418441898fca214c5af881d009620b20c3c2b1055603cc4bb417f860e0aac0bcc317179505de34d869909ae05d6188882e82e726fc428416f90b2101434c416787be2bec15640a3921a0c4405187d682cb1e745e5869a82c319bc338885682a320dc15486a08297017c23589f682931a442e689e6824f055c011403989da241c25284a1116e25c409381c306d2120c37589e10dae29d401c410d80ea2142070c6bd01b31a3c34682e913cd02ee3268ad48153008c46d89fc80f711dc2c2814b01c2004c147816500f602ec08681491582036405481510046110c37b40bb805e052c070810d051e004c2c287d301760d544f4838c829305245a7803080f7059c0a58013051e022c026816502c20024070810d072a00c4112807b0e8a010203dc14b01c2004c147808b009a05940b08009021a0e54018822505e21afc03d416780260a3c0a5808b009a05940b0800905e2249c0b3802302a208ac2c2816e82cf)))) (q (q (ReplayFast.packedGroup 6 0x215a062c53500222c4458486f10df2192c3eb86fb0e76031442f817906ea1a8c34e86b111e103165888b5f0189034e008808b0fa62c445af809516121bc437c87d70df6031640e8317176a1faa01bca071272214c06880cd018e0a0c0628935074e10f41d58005000e199408e803701a6022c0f58188806f0d7442f803b16be0ac4588803681a7004414b808700de03dc3b28179162203a43eb8c370d45005e35d868d0d1e005c01087a7097a12e41fc862d01a604cc102828b0cca119c02686bb0d1a12e450984bd10a604cc0bc85e90d461f5c48381330d1a12e450384bd10a6068446a883b046e20b2069c6bb0c5a17a45038853020a034c3ad82311426044440887ff104609c40b68317175e2812088cb090022148c080c7550faa2d9c35140d381a6081404582fa802f1aec346868f01a6041401184a711a6224c0ed81e503c205e458486350c5e1b9c2f4818d096a111c0088a071426040400b80e90fae1a8c08885230c961d5439d87910536038a088c4d710a903a658480e8802f003c00b4101820205ec3048007134104162e785730d7607c201bc7e5002220745c6803682030834100862e81db1004141822a81cf05b401340938d7e0bc4516809314cd03764a4812d152d032602f827912b2257451b40c38d7a0872020c0ed008102e62bc803901520be405640a7918e066203ec6bd025e017417c88da80bb1a3c34885db13cd011602780088073176c393401386962072008c011109a00040098039109e011402e88490ff215ac42988b50d5a20da02ec0130ff200e4427856b0022037c000884700ba01f43c1823880fb00044238039109e004406f80130ff215ac02e86cb050e01f40dc8a9280fb004c13f405d8d962f1c4288b61050e1a9c0dc82571075011601c884f00261fe4008884d0c7a20b432887990e76011201cc0130002211c008884d0c7a00e435286c90d8e20b442484cf14421f5c4b180458ff222d40e840398026004431e8637007222d40228bc710a22d842b9866504da0a1c61b882d06221aac01340458072004c02e8045050e238c13f40458072017400988b50ff2000442380110c7a08e440685730b9e09c446f875b0e2e2d9c022405d905a004c00088470022017440681710622011202ec82d00261fe413a88b50002211c008863d009a207454689d9008b258c3eb8637186e135c3514039807220ec00987f90002211c31e8639071e029c59b87e50f2e11d4135403980260004423847108ee21243f280b90ff1004e0008847002218ec31b801316c208e4145804d0072160435d8665186e2d9c17b885310921a8c3eb89071816052c1b24039802608e4145884b16c20004008884f0072158c02e807d08ce011423b81b280fb004406f801316c208e4026881d00720a2c02e879d0fae257c425884f0ac619942c28c0080bb213c3578a931059011641d801101be000412b88468073212c42785630022011406f8b610472013440e8001108e213431e863b0c6e1a9435f86bd019220b45e7884902a217b418681850fae1f5410a81d30e8628fc45b80390339004e2bd821f178e004c02e85cf0d7601f4118829111c61e0c09a407d8026087c5e3805d0d761f4c2e7857b0002211c416807d08e2111c0dc86350316046a03ec7e50c7a098c424405d843e2f1c4068013109e0174416807d04de15ec35e820b043a0c44357810080fb087c5e3801300ba20b44068001108e18dc1a0807d052a07d408f80c900b6028a03ec21f178e004c02e8849105a000442387e50c7a098a02ec84f00020a4435f878303ea21245af86ad0365004e10f880d178e20ec00987e504e61f9441d8001108e004431e863b09ae0e3c621876b064e266c2e78b670eb620b2009c21f178e15ec000884700220a5461b80130cca1a9435d82570ad2213a009c57b0002211c10f8bc7071e135c008884d0c7618e431b84670caa11d422e81f7120e15a43eb884f00fa173c11881348023004c5e3801100ba0bb44168ab5103a2d84428821f0ff205e400086ab108e086c4ed405d80262d845e380dd00ba004c5b080e7018615e42388bc703f609dc416863d0002211c0ca884f116a06da080ca0d00020882073c01316c22f1c008828d015a049c12c40c380262d845e380dd04fd01760098b61178e01740aa801102ae008c05687e50ff221240008847017322d413c87e50c7a1c5c4ae814a815b0a342a9405d80262d8402e80a18b7a28ea02ec84f0142017440e40a19092004c5b08bc7002218f439a8217156e2f7c41687e5018609b414582ad0ff20c1c382874f12c6226a02ec013178e0964143805c812f0d6c1b0820304690176428828d09a9004e0098011008208e4253868f0b7e2cf44a48a67152e017204ac28b04b50176068823901260d0402e4093850e0bba02ec82d1092127c42382390c76133412d828d045e1f92020c5c511961a34069802303ca064c26940138d76213c2f780130d7a212435f882d0d76213c35286390126168c43f85c5015a212c11c804d103a1d843eb87d90fba257c4d189f500021fe442387d10ac6069406481630c2616b41098aa300820404073805d0fc9024e00080930ac2004c35e86a5002218dc42380c90d32025411c814d0a8a07e41bd829f03aa00bc20f80b8812b1f543a186bb109e051c50b40938d7a212435f882d0d76) (q (ReplayFast.packedGroup 6 0xec01f8055010a21442bd80a5109e0dbc40688590bde20b426d87c3119e246a052c08f032e20340a9882c811f1f9441d846d036502162de85c5179101565b7885310b2043400888510d021f0c4678a4c807f168c2de80010076171442c8133007e023c5e48085028e15e4365836f037209b4427880d047a029402a87fa814b27fc3eb89631821023e01f85c50002216401d85bd02ba023c5f28817100a101411e827102da226c39b896311461f5c2ae883d0d45023e4068a4310b21a6c3eb8963011e1fe2042c817100a1014042408f847a09c444d403f82661714000803b0b9214942e385bd060e035401f810302260c5404782df143a033c52d80a517820dac06081070cae0d5a060c44f021a2dbc00885a301fe03040848241036a16540188427099605cc3e6878109e62122089c10301aa0c1c099803b0a4a1b2c08b8b67020f17242e385bd05be28741ae8a5b046a1ec40ff8bc10b41040e18381330b9214942e385bd16ce0b7c06784fd01820ab2067c23503fe0aaa047cb6f018900fe2de80d502ba00640088307026600ec2e485250b8e17142d1884f02260a4c01f810702c2040c1ad8213056a033c0478b6f0e7a2f0a0b0c6a50189041e14982df0ca6025a01fc1330526149408980d500320c1c2e28001007617242e385bd06de13045b382df007e0d5c50c823503fe090206ac307026600ec2bc8b670a4a171c16f8a1d055a296c04f8106810b08f413880e6807f035401f808482ab231c3f182790fe900ee01d821f026700042e285bd0b4605040ba84d702820b642f78b6910b204cc4da414196d2216442785ef0d3604ce3ec89a30ff201b4416404f8ad6186201dc141043e171c10b8ab50b8a000442c85c90a4a16f42d182870e6a00445f08af704b6150c099804f0c061a94365800905620ab4086859700760dc44298395044e1f243eb868102dd014e136828716d222d402941418b8a000442c85250b7a168c10f8141093e0a0c068825b050e2da40bc884f02a200442f7857c828300042e485250b8e17142de85a302aa2ac45f0821f140e0504176828502661b2c4298b5f0d4a0584414880501921fba0b0c85916ce051a099c36102660d6a0a3c0111742043448a4141802221645b4817902a20504265885302c210a442781470bde05943ea87d911b2268c34186110c2a15ac19887f482c3147432a8518828300445fc87d511b205020aac21f0b8a000442c85bd04da0a1c5b48179028e213a0a8c34512ca2f9a0a3c5ef02ca118c3eb414197f62072029c81d109e2d9c339824300a504d617888f30d1e034412588db03ce21fc2008939098504ce101825c8083048459f804082330a4c08c824f031e06a2085c4a30459024e0498a9280cb148c4ff88430fae0914123896312be09a4032853a801b115c006810a825b0c444044127923a2e92090c00102c1044635e820a820b202411e87f50db620d2033c5ef00cd040640487f114da0c440e640f7847a034e13d812081970c5c46640c7832220e2062c0111789030e11e80bd8022213c3fc86db109902b61e083be812b135c3fd4013812a0004009857f0b020414425883b108e1fe44168523071e2cdc60b8797103a1bec4ba8266812b02b400080130afe16040828011109620ec42387f90a460e3c59b87910f2e1bec189884912ea291c17b8b09012902b60008a06812b14d4056875481171d9c0a54037862e227200bc02d00561822009c013002e23b435d80370d22032c17a8903155216fc2d18105161214d40bc8b110022000450386f10eaa1bb43eb87910f1603dc1f381ad017a03f2009c01711da1aec01b869101960bd44818aa90b7e04145848b1102f214d40088001140e1bc43eb801307ce03da009c0170b7e1aec01b8aa91622240c5848105002214d40008a070df21bec00980c310a6302a009c0170b7e1aec01b8aa91622240c58481050d22004429a8001140e192c39d88ed05ea004a01bc037002e23b406885d7112e04142df893905060314118808b02f202b45038011020a025429a8100818b041400b85bf0bae24e444b80370c5223b406880c70506168c062825b155e0a1c32e8233005e2b0406940c590a6031429a8a0702c2212c00886ed0f16050411240c596120ab415883070336044442640bd828214ca056c0bd104a19e442b4037802e23b406881050506175401b80c5023a02b412d809501a6001c00a865d070e1362062c6bb006e18cc2f480170bae225c08285bf127223b406680c7050617542d180c5140e14d400881270c12083c104833b06ba05fc5888101961204b2062ca0710a6041429a801101162c445848100806f005c2eb8897140e04142df89390a6a004447680d1019a031c14185d50b461aec01b80c5089200bc069812701162c445848b8b037a1bc41ae817f0fae03da093ca070a6a004409383610265049e50388530a6a00440938293026701443b28b11161205e4096ca1f01ed049e14b884d06ba0c1c5c582b10336044633785f70d46286c03940d3809a02b404a86d2818b005c2eb8897140e04142df893910a614d447680d1018e0a0c2d186bb087a034c062811d015a096c00380150cba0e6c1db40c5940e214c00880c5055a0ac419d8307033600c419181610a6a03dc3eb87d50de228fc11e88131662163a07bc8530d4617dc41a885d124a) (ReplayFast.packedGroup 6 0x1f543a187d712c61cac010884e806305342e287b50a8a081c2cf4021940e0044416884d0ff22034423831104e208f4552830f0432121409e8169016e02b200fc01f000a000400e85790d7e1d6c1c482e100ee07cc02085db11b60c1c06680df10a61a8c04b87d70526258c40689970fc9007e0028001003a004440e801f11ae281c4298b5f00421ab43fe80c90fcd008640180c90fd900162bc86bd0f06001200fc57908ee007c1b786bd0009007e46b86a50e0e235200ec0010af200e405482f9003a09645f986570d2100762bc803901520be4010807d0af2013400e80b9003d008614386bf026a096a00fc81d11aa05e4339884f0b0e049a00ec14d0b8a1bd42a2829f06fe0dec0178a9b001100360228bbc801316742cf841f07b1001605584710cca09b400f8441000a002406c812f000210bc346868f103a2c240bc836713ce12fc33980670042076c0088a0701d2224405787d70bd21abc35184d7105d002600080ab109e17bc42c80ab16d2007c2148009105e1fec0ba82190ad61c62004c0ab16d2007c21480091072201410c856b0019002642c80ab08e2001400f843b0882199400e80890156135c416828d014e207455a86f70a8e15140a7815704aa0dec01180090e360cec1928bee803b02ac5b48aa105aa20b2006c0bf0c2d0016055800508e2199416085a3003e11041368031003a2da402c88810792031c3c98667047a003418882a10f92137422c87be803b213c000803701c2224c09085350bc202240ee8011140e05fc00e845501aa1f5a01bc81d0ce602244278021152e21fc14181150a36004450384cb01d500860bc80df0022281c01040318156213c01f8011000204840398a070112044440e80af003b1abc08240058b46007c220842908e2199413680ab006217e45b58005007e00042f18053028207740f486ce800b168c2ee85e7003a079c0ee81e904be05fc01b82ab030e03cc1588ba90f6e00ac01e872d000900de02b8b69103a054401b80c7019e1cdc56a80bb13460abc02787fe80630a0c00a801f087611c405585f900620edc1cd806f07e200fc02e83ae80df001c141806e806300c4141800706f601be08e815b14fa097a018c03100fa24d2018c441126a00fc00081ef098d007e238801f002a046a00fc0ab109e0b0400f8079093e00c402c808100760f2433380c701ca0c4403787fe810301cc2ee407988e201e4332403188e2199401880798a2e14840408106806311c433282c10156007c136828313ce12d425f8a6700ba0774503801101be05fc01080f3005e00ac08184e70106147a010c53502422074084815f02da025200fc4710cca02ac00f80210a2e147c24f80cd004602041dd83b906d6040c20d842302361edc160884f024200c4217893480632da403c80588043007c23886650042005455780830a4202ac42784cb0062036425a8a13103a0044503842f011203ae05781090d5e2ffa018c0ab16d2127c427847100b200c4270841d0272216403cc59b0112193c03c403180b22da424f84cb136e199c3ea808911b2193c60d868500f20ad41c18181006100862388106803f11c433280ab003e0eec00a8aaf0106213c290851f093e12f425983f309962da4008885901d60164010813f00f202241668ab9018e05641a7401f803e11c433283fd16aa145c0948083020f27e4081c471158102ae2bf86c7088e040c055802107fe0812055c103015611c42bf86c70cca111c08383e70a2e020c087811513f206c4018836b0382177c1c34107820611c42bf86c701560b042238013000206bc263801d022a081428f810b0b7a041c56781390c11042e00e820510b20e1c275810b000e273c017875d00a20b92085c4cb0022281c273802b03022b3c2f4810882070bfc363844708e215fc33280ab09b2020c28f84210996148400882c1002600044c68859140e139c003802b01f603d452d8acf0bd2182408481030b821d92084c17901d2069a083c02f0056139a055c4470d8e15fc238801503620eec1b580ab070e1b1c2bf8471032a17e2081c4470d8e0704172863482032024407812d0fe21aac4ff8965113501ce4288579020221241b7884f0d4e037c426882d0b4e0c444d880730fa9040642780df000200444288847109a169c08540e18d7a0382073c24301cd03fe338808990121fc440a86af0ad60222032c56702da05ac032407f8022037c03c87f9105a086407f8b8d116a213418888370b4e11f403f40ff90ae30544bf8a5680f303fc1888183130a01e207fc0df08aa0fdc3eb85a712c6257c41a880104ea027a044c8090392040202cc08900b1019e40487f1039205b403340eb903a2f0c0578bf11851035611e86f0819f0af43e487cf12c61b8415b86b5066608643ef824311390306426883b0ad203aa05fc981154102ae00f844507fa04a2052c62f0dce1822039c1210002281c00888d9147e1a0c4df884d056a02fc2fb852700e6267c121823d0b1a066c0e3812b103a0f8428682d70e3a0cb40d181ed01e5027e2b5889b0c8e25b2013c5ef0ad61abc0134061894613344c78312804f09ec11e831102da226c01387370c7e0182049c6b903c50216009809280cf1abc033406f84f6048a01bc243006d015632785ea8013027c004403d807a0022002c0050155000e001806e807700042e285bd0b46))) (q (ReplayFast.packedGroup 6 0x1194425838b03620012011c29310be07d437b400f8042000c0008a07148a214440687f9032e002c41d881d071e008c3b387d5044624140078be48043000c010800110b2281c0088a4510760e3c00c821f0016212c37b881d0a46290423380ee8033000c0008a070032001c23a811880430a1c0cb8a59003d000e0008a070022000c416831100422144015880d004a007c10f86f6804300044238671105a0c44522800300261af4010884f101a1abc01380a30ff21f4c506402b84de073c4b18032804b11c4363857f01560a2c33240218d7a004c3388001140e004403e804d01ba207406f85350486135c58f40078ff21f9441d856d00a5000e0018001140e20b418887e5108e2834522883b08da08444cd804b0d5608f440e8851009a2032001c003001e213c2f78001140e0044416884710761abc1888aa10ad20e3c3eb81d313d6258c42680070396087c42880331019000e23a800100060a3401086c70cca071400988f9105a00043fc82750022211c2b989ff0fae258c4af889b00ca191c07e4021909e057441683110ff21abc2f7816d04ea262441e8b470fae258c4af809e80070004001884f02ba00ac11e85ef038a00843fa882b071e09c4012402b81fe203a010c0270ff1005e41987ff004e2042001c001140e00440098859000623e400b884b101a08f450380110a461d543ea8a450d39005e188812d10661fd4415823d009d001e00887571085000e3638013003211d400085730cca09b400188b9117602842a38363000e05e400b8b09007d001e08a801308ea0004003808701a208a43128051006d001e003813b00561e3c0784017901a216440e80410046011c39987d508260e8c5db400388ea1b1c2b9866504da000400988590f6a005c2d1803b0ba2000c0108043143205fc1588b09007e303c020880d008e21c200bc5730d8e151400b81df040a056422280070701000e3da84750d8e15cc332826d00260064000803b0bbe174c08a8159010e016c00180f1103a2c240bc802d007f1a5401f40178d8e15cc47787b508ea199413680130a8a18bc1c085e9002e001c0ac81e5008a05fc5848041007d014e1c7816d00be11b413c89ed08c21dbc3238746809f0e3c2918a6e8093270c56f40478d2a1aac478404583ca077c0c382ab0642029200bc0170f2901065848179103a011c020880b008a20aa023c7f10fea008c3558874808b25bc3558760808315b41c78024807f2014422896b0ada0092016c26d0202008c3998264802f11d400c81190d8e004c2f4802d002e043c02280410cb600fc28f861f0002216402380a10a8a1ed414f859e808f004c363851b093e012402785e9008d013e40588450fee03dc4154049902201a441987ff01a6219a023c29b11461f6447c8176807f11d400c8119021e132c27180fb01f203d442c808702ce05e440e86a30fae258c4af80e3008e00fc11d404785360a8a020c10f0d8e11d404680410cc9011608786c708ea0a34160808d0083188407c851e807b0b6c3b4403983fa1df40a4403781f6139a01ac75f078d00c636282e101b203b4348402f85e222c2012c89b02da067a011c001108e0094011872911b219b4161864f047e092414c882d109600bc2b980cb10920dbc3f28a0704e6075c3d0884d026e0282017c67b109e1a9c34280c5021a065c2bd836f011d0096336864f047e148c503875480471cfc46c866d0c9e08fc186874106a6008c0008523005e211a011c8d90f26008c305864f047e1cfc18686ab14661d041f68353016a1ca4137850d0f4616e43d089c70b161c44092814502fa006c3ba88d90e821cfc1868353016a1e4c1f686ab0cda193c11f80470eaa13a424084ae804723643a0873f061a0d4c05a879307da271c327823f0d5628cc394866d0586008c01a850d0dd61b44388871d0dfa1c0c4278771004a272c13e8048804b04940a28741016a0c34355884f00aa28e4058874b004a17d4467809b08fe1a7a011c64f049a094413d8125109e14343b88022805f12043aa40238e220512010c1e50285007e00286f6801b001437b82870d7e0212002c579000a0024006812100e6007c14380010042008c429810d140e21445af8011145e1f5c3ea890711b2213c4c987ea804711c40fd40218d4a06e45b7401f800200344068a070242030a006c0010012007c2bc82870aaa00fc2a3854502ae0dfc1bd82ed001a008a00fc5790039002600485790002007c00ec03b0039007e0028859003d00260008008803f01ac5b4884f0ff215ac03f4009800a21444278a45001200145b48121035620b442687f90fb2268c06f85a700d9002601f85790a8e15140ab814f005e0dfc011837b00a2002455a8a00801300240aa8005007e15e42a2802f0002216400a8b69103a007c0a881790042167400885e9084610643b183b908e201d2017c001053e277200fc81d000221645b4819b02aa05440bc8021003e213a010c7f517fe039a00fc859057a1fe410c87ba801300142bc8073003e00fc00085470a8a0dfc1bd821700121bd454d802f053d007e00280730af200fc000801d8a8e15143da837f06f60022002c001000a214c2bc801d0062037c090801f11aa213c0d587d90fba268c3708021109220b43fc880d062209c410c80928043001400f88d50af2007400080310242214c0d587dd0dc2) (q (ReplayFast.packedGroup 5 0x241c03084690fae1df406d831d0051001e228807108f20f140038a41011d0016001800100120434006864f0026114411e8249065a216442980050afe217c5af884901961aa440e86b7002a148c425884d0016007200ac6a908a2210c3aa86f1063e1d9c3bd87d5029600e2002c00917b20034000884f000600245b7810d0c9e214c2f7809d05862074425800b0009004e0008846801b0004423880d001a290c0018009001a2dbc228800110b2214c34c87d7120e004c4308b490296211400a87ee80270024001800d0026294c5af801580f6007a009c00100122164001800d16de214c34c87d7120e1f542288261109e1d0c46c8011021a264c3408685090e12142d985b101660da4206801b00690036143800100122164006885f11c6119c00a8017002628340e14017802a000c0008009001a0a1c471810d08ce217c22888610fde017c0a582110ece241c43b87430fae0b6c45f40138bd230dc00a800d10be114400188490fca004c045400d801a005600a86a900122142006c003001a212200ac003109100362288001001221640018853001a1a643eb890718110036364828708a2000400488590006214c2f4800d108a210425180130ef61f5443d88e7103a0c1c16d835b14a615ba009c4a30002002442c800310a623643a18485077a166c2d180110cd50036364828708a2000400488590006214c5a484690ece0c1c18b8743103a21f401e890105b6024451482ab091204c40ec81bb077a2742004c0090486207402689c0801300040048671108d002600980010006214c00688d5136a1f5c4b18011140e1bc400a80210012017c5af882d0fc20c44295832a8013214c46a89b50fae258c4838a070042016c00886f11816213c00c80090a46005a010c82d0622094a00cc295023d0056009804d002a000c46a800102f2281c42989b50fae258c291884b043e02e41ba846901c5005640e80010006214c46a85871369003e2948464801b00040088a07001e004c521800c801f1afc183831706fa2072006c0010006214c58f86a30fae241c3ab86bf0002000c4298c0b171a15e452a40038002281c001800f0026291c0908015032e02f40078013000600540cb800d148e037c0908783000208f40348b09101e1fc440a85630062135c0b6830700910056001800f0f06291c29a812100261b2c0008a07002200544f382f30d1e079c427802f101a08f437688a301810056001800f0f06291c29a801301be04843658001140e004403b88f3103a2c2418b8a45163d003e007817d0042000442c80030d96281c0088a45101a006411e82710046283400a8c110e661ce43aa86fb0a46) (ReplayFast.packedGroup 3 0x244288003109200144168aef0faa23640018009000a2fac000885910a6004408687310c3a1a1416782d1108e000c004800517d6000442c87d511b204340088685056a2074503874310a6121c242809107c60ab419d832901ae001c04c86d90e11001e00180010012043450380110faa00145f58859048e018c0038754800b00240028850800f1144000800310a6001c3b387d50aa21192003c4510002002442c800310a623643a18685090e0ad404888bf055a1f5c1838963120e003a002c00d002600040048859000600141968853000e0f14529864f08a20e4c4248c0b1076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1473396 : (runProg 6 (evenMask 217) (s1473396,get4 s1473396 0) p1473396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h42 h60 h106 h123
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4066 u42 42) u91 91) u106 106)
  have u43 := (R (R (R Z4113 u42 42) u106 106) u107 107)
  have u51 := (R (R (R Z4117 u42 42) u106 106) u115 115)
  have u63 := (R (R (R Z4122 u42 42) u106 106) u127 127)
  have good : Claims4 f s1473396 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4043,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1142 71),(R u70 Z1951 70),Z2836⟩,⟨Z569,Z1392,Z2283,Z3179⟩,⟨Z749,Z1531,Z2466,Z3434⟩,⟨Z973,(R (R Z1741 u66 66) u106 106),(R u124 Z2691 124),Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,(R u71 Z2002 71),Z2891⟩,⟨Z613,Z1453,Z2331,(R u63 (R Z3236 u59 59) 63)⟩,⟨(R Z790 u72 72),Z1562,Z2487,Z3546⟩,⟨Z1022,Z1820,(R (R Z2752 u113 113) u125 125),Z3806⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4108,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1226 57),Z2048,(R u57 Z2924 57)⟩,⟨(R u70 Z661 70),Z1487,(R Z2376 u106 106),Z3304⟩,⟨Z860,Z1617,Z2583,Z3593⟩,⟨(R Z1056 u69 69),Z1866,Z2782,Z3868⟩⟩,⟨⟨⟨(R u43 Z487 43),Z4145,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u27 Z1330 27),(R (R u43 Z2194 43) u59 59),(R u124 Z3096 124)⟩,⟨(R u7 Z701 7),Z1511,Z2410,Z3339⟩,⟨(R Z897 u66 66),Z1639,Z2647,Z3689⟩,⟨(R u70 Z1097 70),(R u6 Z1914 6),Z2802,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4050,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R (R Z2858 u115 115) u127 127)⟩,⟨Z576,Z1415,Z2302,Z3200⟩,⟨Z768,(R u27 Z1535 27),Z2471,Z3446⟩,⟨Z989,(R (R Z1745 u66 66) u106 106),Z2700,Z3778⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4088,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1198,Z2011,Z2901⟩,⟨(R Z627 u69 69),Z1468,Z2339,(R u63 Z3267 63)⟩,⟨(R u1 Z806 1),(R (R Z1585 u91 91) u127 127),(R u57 (R u51 Z2502 51) 57),Z3564⟩,⟨Z1034,Z1837,Z2758,Z3827⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R (R Z4115 u42 42) u106 106),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,Z1269,(R Z2059 u72 72),(R u57 Z2928 57)⟩,⟨(R u70 Z670 70),Z1492,(R Z2381 u106 106),(R u124 Z3308 124)⟩,⟨Z873,Z1622,(R Z2590 u113 113),Z3613⟩,⟨(R u6 Z1067 6),Z1879,Z2786,Z3876⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z4158,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R u27 Z1347 27) u59 59),(R u43 Z2228 43),(R u57 Z3110 57)⟩,⟨(R u71 Z714 71),Z1516,Z2435,Z3373⟩,⟨(R u27 Z903 27),(R u1 Z1653 1),(R u51 Z2653 51),Z3719⟩,⟨(R u70 Z1103 70),(R u6 Z1923 6),Z2806,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4056,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1158,(R u7 Z1977 7),Z2880⟩,⟨Z580,(R u124 Z1419 124),Z2317,(R (R Z3207 u122 122) u125 125)⟩,⟨Z775,(R u63 (R u27 Z1541 27) 63),Z2476,Z3495⟩,⟨Z999,(R u51 (R u43 Z1760 43) 51),Z2726,Z3786⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4094,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1207,Z2025,Z2909⟩,⟨(R u6 Z638 6),(R (R Z1479 u89 89) u125 125),(R Z2354 u42 42),(R u63 Z3274 63)⟩,⟨(R u65 Z824 65),Z1598,Z2562,Z3572⟩,⟨Z1041,Z1846,Z2767,Z3835⟩⟩,⟨⟨⟨Z459,(R (R Z4121 u42 42) u106 106),Z459,Z459⟩,Z1294,(R u57 (R u43 Z2076 43) 57),(R u57 Z2955 57)⟩,⟨(R u70 Z677 70),Z1497,(R u63 (R u43 Z2388 43) 63),Z3318⟩,⟨Z882,Z1629,(R u51 Z2606 51),Z3617⟩,⟨(R u6 Z1074 6),Z1886,Z2791,Z3880⟩⟩,⟨⟨Z527,(R u27 Z1377 27),(R u124 Z2266 124),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z723 71),Z1520,Z2456,Z3380⟩,⟨(R u51 (R u27 Z913 27) 51),(R (R Z1687 u105 105) u113 113),(R Z2673 u60 60),Z3735⟩,⟨(R u7 Z1118 7),(R u70 Z1938 70),(R u51 Z2812 51),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4077,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1181,(R u71 Z1994 71),Z2885⟩,⟨(R Z601 u5 5),Z1428,(R Z2326 u125 125),(R u63 (R Z3232 u59 59) 63)⟩,⟨Z784,(R u63 Z1549 63),Z2483,Z3519⟩,⟨Z1003,(R (R (R Z1797 u67 67) u107 107) u115 115),Z2742,Z3792⟩⟩,⟨⟨⟨Z391,Z4100,Z391,Z391⟩,(R Z1214 u72 72),Z2038,(R u57 Z2916 57)⟩,⟨(R u6 Z648 6),Z1483,Z2363,Z3284⟩,⟨Z847,Z1612,Z2566,Z3578⟩,⟨(R Z1051 u69 69),Z1850,Z2776,Z3841⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4138,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R (R Z1317 u89 89) u122 122),(R u43 Z2183 43),(R u124 (R u123 Z3086 123) 124)⟩,⟨(R u7 Z688 7),Z1505,(R u63 Z2396 63),Z3323⟩,⟨(R Z892 u66 66),Z1635,(R (R u51 Z2616 51) u59 59),Z3639⟩,⟨(R u70 Z1089 70),(R Z1900 u69 69),Z2796,Z3884⟩⟩,⟨⟨Z561,(R u27 Z1383 27),(R (R Z2271 u106 106) u107 107),(R u57 Z3124 57)⟩,⟨(R u71 Z730 71),Z1526,Z2462,Z3386⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1720,(R u124 Z2687 124),Z3758⟩,⟨(R u7 Z1127 7),(R u70 Z1946 70),(R u63 Z2821 63),(R (R Z4037 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),Z1952,(R (R Z2853 u115 115) u127 127)⟩,⟨Z570,Z1412,Z2285,Z3180⟩,⟨Z751,Z1532,Z2468,Z3441⟩,⟨Z975,(R Z1742 u66 66),Z2692,Z3763⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4083,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1193,(R u71 Z2003 71),Z2897⟩,⟨Z616,Z1456,Z2332,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u1 Z795 1),Z1563,(R u57 (R u51 Z2490 51) 57),Z3547⟩,⟨(R Z1025 u5 5),Z1825,Z2753,Z3816⟩⟩,⟨⟨⟨Z421,Z4109,Z421,Z421⟩,(R u57 (R u27 Z1229 27) 57),Z2049,(R u57 Z2925 57)⟩,⟨(R u70 Z664 70),Z1488,(R Z2377 u106 106),Z3305⟩,⟨(R Z866 u2 2),Z1619,Z2586,Z3596⟩,⟨(R u6 Z1060 6),Z1869,Z2783,Z3873⟩⟩,⟨⟨⟨(R u43 (R u27 Z490 27) 43),Z4148,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R u27 Z1344 27) u59 59),(R (R u43 Z2195 43) u59 59),(R u124 Z3098 124)⟩,⟨(R u7 Z703 7),Z1512,Z2412,Z3341⟩,⟨Z898,Z1640,(R u51 Z2648 51),Z3696⟩,⟨(R u70 Z1099 70),(R u6 Z1915 6),Z2803,Z4019⟩⟩⟩,⟨⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2859⟩,⟨Z577,(R u124 Z1416 124),Z2304,Z3204⟩,⟨Z769,Z1537,Z2472,Z3467⟩,⟨Z994,Z1746,Z2707,Z3780⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4090,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,Z2019,Z2904⟩,⟨(R Z628 u69 69),(R (R Z1476 u89 89) u125 125),Z2343,(R u63 Z3268 63)⟩,⟨(R u1 Z809 1),(R (R Z1586 u91 91) u127 127),(R u57 (R u51 Z2503 51) 57),Z3566⟩,⟨Z1035,Z1838,Z2764,Z3828⟩⟩,⟨⟨⟨Z448,(R (R Z4116 u42 42) u106 106),Z448,Z448⟩,Z1291,(R Z2060 u72 72),(R (R u57 Z2929 57) u59 59)⟩,⟨(R u70 Z673 70),Z1493,Z2382,(R u124 Z3309 124)⟩,⟨Z875,Z1623,(R (R Z2591 u113 113) u122 122),Z3614⟩,⟨(R u6 Z1069 6),Z1880,Z2787,Z3877⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z4160,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R (R u27 Z1348 27) u59 59),(R u43 Z2230 43),(R u57 Z3111 57)⟩,⟨(R u71 Z717 71),Z1517,Z2437,Z3375⟩,⟨(R u51 Z905 51),(R u65 Z1670 65),(R u51 Z2654 51),Z3721⟩,⟨Z1105,(R u6 Z1924 6),(R u51 Z2807 51),Z4027⟩⟩⟩,⟨⟨⟨⟨Z187,Z4058,Z187,Z187⟩,Z1163,(R u7 Z1978 7),Z2881⟩,⟨Z590,(R u124 Z1420 124),(R (R Z2323 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z777,(R u63 Z1543 63),Z2479,Z3508⟩,⟨Z1000,(R u51 (R u43 Z1763 43) 51),Z2729,Z3787⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4095,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1210 u72 72),Z2028,Z2910⟩,⟨(R u6 Z641 6),(R (R Z1480 u89 89) u125 125),Z2357,Z3278⟩,⟨(R u65 Z830 65),Z1609,Z2563,Z3574⟩,⟨Z1043,Z1847,Z2768,Z3837⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4132,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1307,(R u57 (R u43 Z2078 43) 57),(R u124 (R u123 Z3083 123) 124)⟩,⟨(R u70 Z679 70),Z1499,(R u63 Z2390 63),Z3319⟩,⟨Z884,Z1631,(R u51 Z2607 51),Z3619⟩,⟨(R u6 Z1076 6),Z1889,Z2792,Z3881⟩⟩,⟨⟨Z528,(R u27 Z1378 27),Z2267,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u71 Z726 71),Z1522,Z2458,Z3382⟩,⟨(R u51 (R u27 Z916 27) 51),Z1693,(R u124 Z2684 124),Z3746⟩,⟨(R u7 Z1120 7),(R u70 Z1940 70),(R u51 Z2813 51),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4078,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1184 u8 8),(R u71 Z1997 71),Z2886⟩,⟨(R Z602 u5 5),Z1430,(R (R Z2327 u105 105) u125 125),(R u63 (R Z3233 u59 59) 63)⟩,⟨(R Z786 u72 72),(R u63 Z1550 63),Z2484,Z3521⟩,⟨Z1004,(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R Z2747 u113 113) u125 125),Z3794⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4102 u42 42) u106 106),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1215 u72 72),Z2042,(R u57 Z2917 57)⟩,⟨(R u6 Z650 6),Z1484,Z2365,(R u124 Z3301 124)⟩,⟨Z854,Z1613,Z2567,Z3579⟩,⟨(R Z1053 u69 69),Z1851,Z2778,Z3854⟩⟩,⟨⟨⟨Z474,Z4140,Z474,Z474⟩,(R (R Z1318 u89 89) u122 122),(R u43 Z2185 43),(R u124 (R u123 Z3087 123) 124)⟩,⟨(R u7 Z694 7),Z1508,(R u63 Z2398 63),Z3331⟩,⟨(R Z894 u66 66),Z1636,(R (R u51 Z2618 51) u59 59),Z3654⟩,⟨(R u70 Z1091 70),(R Z1901 u69 69),Z2797,Z3885⟩⟩,⟨⟨Z565,Z1386,Z2276,Z3158⟩,⟨(R u71 Z732 71),Z1528,Z2463,Z3405⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1722,(R u124 Z2688 124),Z3759⟩,⟨(R u7 Z1129 7),(R u70 Z1947 70),(R u63 (R u51 Z2823 51) 63),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),Z1958,(R (R Z2854 u115 115) u127 127)⟩,⟨Z574,Z1413,Z2297,Z3181⟩,⟨Z758,Z1533,Z2469,Z3443⟩,⟨Z976,(R (R Z1743 u66 66) u106 106),(R u124 Z2693 124),Z3775⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4085,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1194,(R u71 Z2004 71),Z2899⟩,⟨Z622,Z1457,Z2333,Z3264⟩,⟨(R u1 Z798 1),(R (R Z1582 u91 91) u127 127),(R u57 Z2493 57),Z3550⟩,⟨(R Z1027 u5 5),Z1828,Z2754,Z3823⟩⟩,⟨⟨⟨Z424,Z4111,Z424,Z424⟩,(R u57 (R u27 Z1231 27) 57),Z2051,(R u57 Z2926 57)⟩,⟨(R u70 Z667 70),Z1490,(R Z2378 u106 106),Z3306⟩,⟨(R Z868 u2 2),Z1620,(R (R Z2588 u113 113) u122 122),Z3598⟩,⟨(R u6 Z1063 6),(R Z1874 u5 5),Z2784,Z3874⟩⟩,⟨⟨⟨(R u43 (R u27 Z493 27) 43),Z4149,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R u27 Z1345 27) u59 59),(R (R u43 Z2196 43) u59 59),(R u124 (R Z3104 u122 122) 124)⟩,⟨(R u7 Z706 7),Z1513,(R (R Z2433 u107 107) u127 127),Z3352⟩,⟨(R u27 Z900 27),(R u1 Z1644 1),(R u51 Z2650 51),Z3716⟩,⟨(R u70 Z1100 70),(R u6 Z1918 6),Z2804,(R (R Z4021 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4052 u42 42) u106 106),Z161,Z161⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2871⟩,⟨Z578,(R u124 Z1417 124),Z2306,(R (R Z3205 u122 122) u125 125)⟩,⟨Z771,(R u63 Z1538 63),Z2474,Z3472⟩,⟨Z996,(R u51 Z1752 51),Z2721,Z3783⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4091 u42 42) u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,Z2022,Z2906⟩,⟨Z633,(R (R Z1477 u89 89) u125 125),Z2345,(R u63 Z3272 63)⟩,⟨(R u1 Z811 1),Z1587,(R u57 Z2505 57),Z3568⟩,⟨Z1037,Z1839,Z2765,Z3829⟩⟩,⟨⟨⟨Z450,(R (R Z4118 u42 42) u106 106),Z450,Z450⟩,Z1292,(R Z2061 u72 72),(R u57 Z2951 57)⟩,⟨(R u70 Z674 70),Z1494,(R u43 Z2383 43),Z3310⟩,⟨Z876,Z1626,(R (R Z2592 u113 113) u122 122),Z3615⟩,⟨(R u6 Z1071 6),Z1883,Z2788,Z3878⟩⟩,⟨⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z4163,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,Z1375,(R u43 Z2232 43),(R u57 Z3112 57)⟩,⟨(R u71 Z720 71),Z1518,Z2446,Z3376⟩,⟨(R u51 (R u27 Z907 27) 51),(R u65 Z1673 65),(R u51 Z2657 51),Z3722⟩,⟨Z1110,(R u6 Z1925 6),(R u63 Z2808 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4059,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1172,(R u71 Z1988 71),Z2883⟩,⟨Z596,(R u124 Z1421 124),(R Z2324 u105 105),(R Z3210 u122 122)⟩,⟨Z778,(R u63 Z1544 63),Z2481,Z3512⟩,⟨Z1001,Z1773,Z2730,Z3789⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4097,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1212 u72 72),(R Z2033 u8 8),Z2911⟩,⟨(R u6 Z642 6),Z1481,Z2358,Z3279⟩,⟨(R (R Z840 u89 89) u113 113),Z1610,Z2564,Z3575⟩,⟨Z1045,Z1848,Z2770,Z3839⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z4133,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,Z1309,(R u57 (R u43 Z2080 43) 57),(R u124 (R u123 Z3084 123) 124)⟩,⟨Z682,Z1500,(R u63 Z2392 63),Z3320⟩,⟨Z886,Z1633,(R u51 Z2610 51),Z3620⟩,⟨(R u6 Z1077 6),Z1892,Z2793,Z3882⟩⟩,⟨⟨Z541,(R u27 Z1380 27),(R u124 Z2268 124),(R u57 Z3122 57)⟩,⟨(R u71 Z727 71),Z1523,Z2459,Z3384⟩,⟨Z925,Z1705,Z2685,Z3749⟩,⟨(R u7 Z1122 7),(R u70 Z1941 70),(R u63 Z2815 63),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4079 u42 42) u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1186 u8 8),(R u71 Z1999 71),Z2887⟩,⟨Z610,Z1450,(R (R Z2328 u105 105) u125 125),(R u63 (R Z3234 u59 59) 63)⟩,⟨(R Z787 u72 72),(R u63 (R u27 Z1552 27) 63),Z2485,Z3524⟩,⟨Z1013,Z1799,(R (R Z2748 u113 113) u125 125),Z3803⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4104,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1220 27) 57),Z2043,(R u57 Z2918 57)⟩,⟨(R u6 Z651 6),Z1485,Z2369,(R u124 Z3302 124)⟩,⟨Z856,Z1614,Z2579,Z3589⟩,⟨(R Z1054 u69 69),Z1852,Z2780,Z3861⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4142,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1319 u89 89) u122 122),(R (R u43 Z2191 43) u59 59),(R u124 (R u123 Z3088 123) 124)⟩,⟨(R u7 Z695 7),Z1509,(R u63 (R u43 Z2399 43) 63),Z3333⟩,⟨(R Z895 u66 66),Z1637,(R (R u51 Z2619 51) u59 59),Z3661⟩,⟨(R u70 Z1093 70),Z1905,Z2800,Z3886⟩⟩,⟨⟨Z566,Z1387,Z2278,Z3175⟩,⟨Z735,Z1529,Z2464,Z3415⟩,⟨Z951,Z1725,Z2689,Z3760⟩,⟨(R u7 Z1130 7),(R u70 Z1949 70),(R u63 (R u51 Z2824 51) 63),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4049,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R (R Z2857 u115 115) u127 127)⟩,⟨Z575,(R u124 Z1414 124),Z2299,Z3198⟩,⟨(R Z760 u8 8),Z1534,Z2470,Z3445⟩,⟨Z987,(R (R Z1744 u66 66) u106 106),(R Z2696 u115 115),Z3776⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4086,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1196,Z2005,Z2900⟩,⟨Z625,Z1462,Z2337,(R u63 Z3266 63)⟩,⟨(R u1 Z804 1),(R (R Z1583 u91 91) u127 127),(R u57 (R u51 Z2499 51) 57),Z3563⟩,⟨Z1032,Z1836,Z2755,Z3826⟩⟩,⟨⟨⟨Z433,(R (R Z4114 u42 42) u106 106),Z433,Z433⟩,(R u57 (R u27 Z1232 27) 57),Z2054,(R u57 Z2927 57)⟩,⟨(R u70 Z668 70),Z1491,(R Z2380 u106 106),(R u124 Z3307 124)⟩,⟨Z872,Z1621,(R (R Z2589 u113 113) u122 122),Z3602⟩,⟨(R u6 Z1065 6),(R Z1875 u5 5),Z2785,Z3875⟩⟩,⟨⟨⟨Z501,Z4151,Z501,Z501⟩,(R (R u27 Z1346 27) u59 59),Z2223,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z709,Z1514,(R (R Z2434 u107 107) u127 127),Z3372⟩,⟨(R u51 Z902 51),(R u1 Z1647 1),(R u51 Z2651 51),Z3718⟩,⟨(R u70 Z1102 70),(R u6 Z1920 6),Z2805,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4054,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1156 71),(R u7 Z1976 7),Z2878⟩,⟨Z579,Z1418,Z2311,(R (R Z3206 u122 122) u125 125)⟩,⟨Z772,(R u27 Z1540 27),Z2475,Z3491⟩,⟨Z998,(R u51 (R u43 Z1754 43) 51),Z2722,Z3784⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4093,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1204,Z2023,Z2907⟩,⟨(R u6 Z635 6),(R Z1478 u125 125),(R Z2351 u42 42),(R u63 Z3273 63)⟩,⟨(R u65 Z821 65),Z1589,Z2541,Z3570⟩,⟨Z1039,Z1842,Z2766,Z3830⟩⟩,⟨⟨⟨Z453,(R (R Z4119 u42 42) u106 106),Z453,Z453⟩,Z1293,(R Z2063 u72 72),(R u57 Z2953 57)⟩,⟨(R u70 Z676 70),Z1496,(R u63 Z2385 63),Z3317⟩,⟨Z880,Z1628,(R u51 Z2604 51),Z3616⟩,⟨(R u6 Z1073 6),Z1884,Z2790,Z3879⟩⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R u27 Z1376 27),Z2241,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z721 71),Z1519,Z2450,Z3378⟩,⟨(R u51 Z911 51),(R u65 Z1679 65),Z2660,Z3724⟩,⟨(R u7 Z1116 7),(R u70 Z1935 70),(R u63 (R u51 Z2811 51) 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4061,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1178,(R u71 Z1993 71),Z2884⟩,⟨Z599,(R Z1422 u91 91),(R (R Z2325 u105 105) u125 125),(R u63 Z3219 63)⟩,⟨Z781,(R u63 (R u27 Z1547 27) 63),Z2482,Z3515⟩,⟨Z1002,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2736,Z3791⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4098,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1213 u72 72),(R Z2034 u8 8),(R u57 Z2915 57)⟩,⟨(R u6 Z647 6),Z1482,Z2359,Z3280⟩,⟨Z845,Z1611,Z2565,Z3577⟩,⟨Z1048,Z1849,Z2771,Z3840⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4135,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1312,(R u43 Z2174 43),(R u124 (R u123 Z3085 123) 124)⟩,⟨Z686,Z1502,(R u63 (R u43 Z2394 43) 63),Z3321⟩,⟨Z889,Z1634,(R (R u51 Z2615 51) u59 59),Z3635⟩,⟨(R u70 Z1086 70),Z1895,Z2794,Z3883⟩⟩,⟨⟨Z550,(R u27 Z1381 27),(R u124 Z2269 124),(R u57 Z3123 57)⟩,⟨(R u71 Z729 71),Z1525,Z2460,Z3385⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R (R Z1715 u2 2) u42 42),Z2686,Z3756⟩,⟨(R u7 Z1126 7),(R u70 Z1944 70),(R u63 (R u51 Z2817 51) 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,(R u71 Z2000 71),Z2888⟩,⟨Z612,Z1451,Z2329,(R u63 Z3235 63)⟩,⟨(R Z789 u72 72),(R u63 (R u27 Z1553 27) 63),Z2486,Z3545⟩,⟨Z1019,Z1800,(R (R Z2751 u113 113) u125 125),Z3805⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4106,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),Z2045,(R u57 Z2923 57)⟩,⟨(R u6 Z653 6),Z1486,Z2371,(R u124 Z3303 124)⟩,⟨Z858,Z1616,Z2580,Z3591⟩,⟨(R Z1055 u69 69),Z1860,Z2781,Z3866⟩⟩,⟨⟨⟨(R u43 (R u27 Z484 27) 43),Z4143,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R Z1320 u89 89) u122 122),(R (R u43 Z2193 43) u59 59),(R u124 Z3095 124)⟩,⟨(R u7 Z697 7),Z1510,(R u63 (R u43 Z2401 43) 63),Z3335⟩,⟨(R Z896 u66 66),Z1638,(R (R u51 Z2620 51) u59 59),Z3670⟩,⟨(R u70 Z1095 70),(R u6 Z1912 6),Z2801,Z4015⟩⟩,⟨⟨Z567,Z1389,Z2280,Z3178⟩,⟨Z739,Z1530,Z2465,Z3417⟩,⟨Z952,Z1731,(R u124 Z2690 124),Z3761⟩,⟨(R u71 Z1139 71),(R u70 Z1950 70),Z2835,Z4041⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1473396 ok1473396)
