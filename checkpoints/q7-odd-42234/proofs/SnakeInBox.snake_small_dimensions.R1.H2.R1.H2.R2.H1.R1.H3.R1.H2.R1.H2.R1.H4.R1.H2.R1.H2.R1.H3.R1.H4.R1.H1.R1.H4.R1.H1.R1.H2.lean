import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s2223214 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7896134315035445444742) (lf 8255135803) (lf 15435874368)) (node (lf 13745439023113) (lf 999917878962077846) (lf 3440955) (lf 16643981424)) (node (lf 8560118005452542083208) (lf 140202833862863) (lf 13422362629) (lf 8560118005452542083208)) (node (lf 66524816023593) (lf 68727060930667) (lf 126454038577176) (lf 66524816023593))) (node (node (lf 1351813) (lf 58829979639883) (lf 8523751521) (lf 139651399532616)) (node (lf 2214830107) (lf 136903762043081) (lf 3408215) (lf 2214830107)) (node (lf 15906349229) (lf 59930430971941) (lf 12080021511) (lf 15906349229)) (node (lf 103366643761306) (lf 140203773485287) (lf 11275206696) (lf 103366643761306))) (node (node (lf 918828892453732484) (lf 16040730831) (lf 3350935) (lf 14362214486)) (node (lf 12819095707) (lf 122060556427418) (lf 3359079) (lf 12819095707)) (node (lf 3557187603) (lf 62129454243941) (lf 16643981319) (lf 3557187603)) (node (lf 35738356211759) (lf 2040037) (lf 102266795671606) (lf 35738356211759))) (node (node (lf 46732801155093) (lf 51133264076821) (lf 3375401) (lf 136354475212896)) (node (lf 1351717) (lf 123709890977949) (lf 3252619) (lf 1351717)) (node (lf 855785096552431766) (lf 136904835915945) (lf 917521) (lf 855785096552431766)) (node (lf 1613893) (lf 2039929) (lf 116560715481146) (lf 1613893)))) (node (node (node (lf 1204359) (lf 40136939708425) (lf 139104060407996) (lf 16912449600)) (node (lf 7969822186296669536392) (lf 48934106603593) (lf 3547567) (lf 139654620758136)) (node (lf 58827831894059) (lf 140202699612319) (lf 14362386518) (lf 58827831894059)) (node (lf 136901614297241) (lf 62129722662989) (lf 138548666662936) (lf 136901614297241))) (node (node (lf 319495) (lf 129206509461699) (lf 8389533793) (lf 125358553464916)) (node (lf 10805813403) (lf 123709622395033) (lf 3359067) (lf 10805813403)) (node (lf 7449468967) (lf 13134550210374361710628) (lf 1105984) (lf 7449468967)) (node (lf 68723839311931) (lf 140203773452463) (lf 102266661453876) (lf 68723839311931))) (node (node (lf 1695919) (lf 14966972615) (lf 3547567) (lf 123159932829786)) (node (lf 14966841503) (lf 53332555817045) (lf 3359083) (lf 14966841503)) (node (lf 1482805) (lf 66528037642343) (lf 17046683655) (lf 1482805)) (node (lf 140200551866543) (lf 2072789) (lf 117659958689846) (lf 140200551866543))) (node (node (lf 30238650343447) (lf 12544182333624451366932) (lf 3391797) (lf 128658162139236)) (node (lf 8412526037914533249156) (lf 53332690034775) (lf 3473785) (lf 8412526037914533249156)) (node (lf 31339772813353) (lf 1117020816129425608) (lf 16912449553) (lf 31339772813353)) (node (lf 55531042054213) (lf 16712016057) (lf 126456320278586) (lf 55531042054213)))) (node (node (node (lf 1597603) (lf 128107668906183) (lf 17114710238) (lf 119860189937736)) (node (lf 50031738740763) (lf 53332287332425) (lf 3457353) (lf 50031738740763)) (node (lf 129205167055019) (lf 1013431976714764496) (lf 15435874309) (lf 129205167055019)) (node (lf 1531963) (lf 1135037413930598604) (lf 11274813480) (lf 1531963))) (node (node (lf 1368199) (lf 7315497035) (lf 8121098305) (lf 136353669906516)) (node (lf 14832378013) (lf 52233044189259) (lf 3342685) (lf 14832378013)) (node (lf 12819226791) (lf 108203214755541699262988326) (lf 14362402902) (lf 12819226791)) (node (lf 35738221977629) (lf 974947) (lf 117659824472116) (lf 35738221977629))) (node (node (lf 1319057) (lf 123709085573321) (lf 3195149) (lf 14630649946)) (node (lf 725166411895472272) (lf 51133398294557) (lf 3285391) (lf 725166411895472272)) (node (lf 93696104730989123407855654) (lf 62129454227529) (lf 524305) (lf 93696104730989123407855654)) (node (lf 860289795624386718) (lf 8121147479) (lf 126456051843126) (lf 860289795624386718))) (node (node (lf 47832447049751) (lf 103367511432038939215151174) (lf 3522869) (lf 128658296356966)) (node (lf 56628540203047) (lf 69825364451415) (lf 3391869) (lf 56628540203047)) (node (lf 35737953558553) (lf 131407546245291) (lf 100065759117336) (lf 35737953558553)) (node (lf 56630687899719) (lf 8389615723) (lf 138550948364346) (lf 56630687899719)))) (node (node (node (lf 303109) (lf 8560262138234951729288) (lf 8523849841) (lf 128656283091016)) (node (lf 120409073901723) (lf 66526426767385) (lf 3424597) (lf 120409073901723)) (node (lf 7315234859) (lf 6913040483) (lf 16643981317) (lf 7315234859)) (node (lf 103916399583387) (lf 69826572574823) (lf 119858042454056) (lf 103916399583387))) (node (node (lf 110512261243017) (lf 15906611405) (lf 3187075) (lf 123159664394326)) (node (lf 6375596055) (lf 104576584825608357357961242) (lf 3391845) (lf 6375596055)) (node (lf 97318457409680) (lf 1071984270166769830) (lf 15435874311) (lf 97318457409680)) (node (lf 139100906021021) (lf 811091) (lf 128654940913716) (lf 139100906021021))) (node (node (lf 10403111059) (lf 6107603027) (lf 3211535) (lf 125359358771296)) (node (lf 3422904355) (lf 68725718556749) (lf 3424627) (lf 3422904355)) (node (lf 105015777091751) (lf 57731139051561) (lf 14630469649) (lf 105015777091751)) (node (lf 1597507) (lf 8523800631) (lf 138550679928886) (lf 1597507))) (node (node (lf 118209782145171) (lf 122609976533143) (lf 3473719) (lf 15704391786)) (node (lf 127005875364007) (lf 140202833862875) (lf 12080021509) (lf 127005875364007)) (node (lf 66524816023605) (lf 129758144315562) (lf 116558433779736) (lf 66524816023605)) (node (lf 127007486189767) (lf 8523833435) (lf 14362001472) (lf 127007486189767))))) (node (node (node (node (lf 1204357) (lf 8486430125394151096454) (lf 2072701) (lf 15704342592)) (node (lf 84628054252200188107210772) (lf 122060220711062) (lf 3277119) (lf 16912449648)) (node (lf 8560118009301034123400) (lf 140202833862815) (lf 13422862408) (lf 8560118009301034123400)) (node (lf 136901614297269) (lf 68726792478821) (lf 128653061865496) (lf 136901614297269))) (node (node (lf 1613957) (lf 58829979607107) (lf 8523751489) (lf 117661971955796)) (node (lf 4093878293) (lf 136903762043033) (lf 3473751) (lf 4093878293)) (node (lf 8707709976289488486564) (lf 57731139018789) (lf 12214919222) (lf 8707709976289488486564)) (node (lf 104466155389082) (lf 140203773485263) (lf 136350717116456) (lf 104466155389082))) (node (node (lf 9961593105864873607174) (lf 13893198023) (lf 3416479) (lf 136353804124246)) (node (lf 14966579355) (lf 120960977551514) (lf 3408231) (lf 14966579355)) (node (lf 3959873587) (lf 66527500755045) (lf 16644104312) (lf 3959873587)) (node (lf 35738356211743) (lf 2040021) (lf 12214337590) (lf 35738356211743))) (node (node (lf 46732801187861) (lf 48933972254741) (lf 3457321) (lf 138553498501216)) (node (lf 55528894275619) (lf 139103053766861) (lf 3375481) (lf 55528894275619)) (node (lf 104465886920854) (lf 128108608430249) (lf 1187952) (lf 104465886920854)) (node (lf 46734143692867) (lf 8120901689) (lf 117660227125306) (lf 46734143692867)))) (node (node (node (lf 1335431) (lf 99135754527527676485877828) (lf 2089087) (lf 17046683712)) (node (lf 7969822190145161576584) (lf 66526426882133) (lf 3457347) (lf 139654889193596)) (node (lf 58827831861283) (lf 140202699579599) (lf 15033475168) (lf 58827831861283)) (node (lf 136901614280857) (lf 62129722662957) (lf 139648178307096) (lf 136901614280857))) (node (node (lf 581639) (lf 129207314800843) (lf 8389533761) (lf 126458065109076)) (node (lf 12684861595) (lf 136904298930329) (lf 3391835) (lf 12684861595)) (node (lf 7449600047) (lf 13134568226422339960868) (lf 13422878792) (lf 7449600047)) (node (lf 68723570860085) (lf 1076488969238724782) (lf 12080119860) (lf 68723570860085))) (node (node (lf 927837191354318982) (lf 16040714439) (lf 3383707) (lf 125358956118106)) (node (lf 8191210140627843104918) (lf 68725987057755) (lf 3391851) (lf 8191210140627843104918)) (node (lf 11363464596172608782372) (lf 62129454243913) (lf 12080021521) (lf 11363464596172608782372)) (node (lf 140200551866527) (lf 2072757) (lf 119858981978166) (lf 140200551866527))) (node (node (lf 47832447000599) (lf 1761367) (lf 3424565) (lf 15301738596)) (node (lf 1368103) (lf 53332690001999) (lf 3187075) (lf 1368103)) (node (lf 31339772813337) (lf 1925227) (lf 16912621692) (lf 31339772813337)) (node (lf 55531042086981) (lf 16711884985) (lf 128655343566906) (lf 55531042086981)))) (node (node (node (lf 873787397950718084) (lf 128107668971721) (lf 17114710206) (lf 123158724870216)) (node (lf 50031738707987) (lf 66526426865737) (lf 3490121) (lf 50031738707987)) (node (lf 129205167022243) (lf 1013431976714764448) (lf 15436128358) (lf 129205167022243)) (node (lf 94905178124558541550665770) (lf 1135037413930598572) (lf 109962437656616) (lf 94905178124558541550665770))) (node (node (lf 1630343) (lf 15906480331) (lf 8120967233) (lf 138552693194836)) (node (lf 14832607389) (lf 52233044189211) (lf 3342687) (lf 14832607389)) (node (lf 16040452263) (lf 131407143297191) (lf 15033171975) (lf 16040452263)) (node (lf 68723839311925) (lf 974931) (lf 119858847760436) (lf 68723839311925))) (node (node (lf 1450129) (lf 123709085556937) (lf 3244301) (lf 136354072559706)) (node (lf 2617548835) (lf 53332555767885) (lf 3482023) (lf 2617548835)) (node (lf 93696104730989123407855638) (lf 62129454227497) (lf 1187904) (lf 93696104730989123407855638)) (node (lf 1144019320927797406) (lf 8121147447) (lf 128655075131446) (lf 1144019320927797406))) (node (node (lf 100615582834835) (lf 103367511432038939215151126) (lf 3359031) (lf 15435956326)) (node (lf 127005875314855) (lf 52232909938719) (lf 3416479) (lf 127005875314855)) (node (lf 66524816023607) (lf 131407411765419) (lf 102264782405656) (lf 66524816023607)) (node (lf 56630687883331) (lf 8389615707) (lf 139650460008506) (lf 56630687883331)))) (node (node (node (lf 565253) (lf 8560262142083443769480) (lf 8523849793) (lf 13422690376)) (node (lf 120409073868947) (lf 123709622509769) (lf 3473749) (lf 120409073868947)) (node (lf 7315234853) (lf 7181475939) (lf 16644087928) (lf 7315234853)) (node (lf 105015911211163) (lf 62129856897103) (lf 125355600674856) (lf 105015911211163))) (node (node (lf 6198790635083801870468) (lf 1695823) (lf 3195139) (lf 125358687682646)) (node (lf 10805829787) (lf 104576584825607806998102042) (lf 3424613) (lf 10805829787)) (node (lf 97318457376912) (lf 127558852591782) (lf 15436144742) (lf 97318457376912)) (node (lf 1564735) (lf 811059) (lf 12080513076) (lf 1564735))) (node (node (lf 46730922074131) (lf 6107619411) (lf 3260687) (lf 126458870415456)) (node (lf 6644129827) (lf 105181121531399715726917660) (lf 3473779) (lf 6644129827)) (node (lf 104465954168998) (lf 66528037642313) (lf 15033171985) (lf 104465954168998)) (node (lf 6644392003) (lf 7986798679) (lf 139650191573046) (lf 6644392003))) (node (node (lf 7895918115861830975622) (lf 122060287959238) (lf 3506487) (lf 136355146301546)) (node (lf 1384489) (lf 123710025162959) (lf 12214902838) (lf 1384489)) (node (lf 31339638497305) (lf 130857655943338) (lf 117657945423896) (lf 31339638497305)) (node (lf 127008023060679) (lf 8523833403) (lf 14630469696) (lf 127008023060679))))) (node (node (node (node (lf 1335429) (lf 8486466157489704943750) (lf 8389501021) (lf 917568)) (node (lf 84628054252196339615170568) (lf 1777753) (lf 3350935) (lf 17046683760)) (node (lf 1400875) (lf 140202699612375) (lf 14228168788) (lf 1400875)) (node (lf 101717107875993) (lf 68726792478765) (lf 10201464856) (lf 101717107875993))) (node (node (lf 73735) (lf 129206509478091) (lf 8389599345) (lf 119860995244116)) (node (lf 6241361941) (lf 136904298930389) (lf 3490135) (lf 6241361941)) (node (lf 1433647) (lf 13134568226422340206660) (lf 12482723847) (lf 1433647)) (node (lf 1548349) (lf 140203773485231) (lf 138549740404776) (lf 1548349))) (node (node (lf 1433759) (lf 14966972619) (lf 3482023) (lf 138552827412566)) (node (lf 12819095703) (lf 122060489179290) (lf 3457383) (lf 12819095703)) (node (lf 3691405347) (lf 57731273498697) (lf 16912449543) (lf 3691405347)) (node (lf 96114251527134608856825886) (lf 2039989) (lf 109963377180726) (lf 96114251527134608856825886))) (node (node (lf 7822230220957683957892) (lf 12544200349672429731908) (lf 3162411) (lf 139653010145376)) (node (lf 55528894308389) (lf 139103053766813) (lf 3408249) (lf 55528894308389)) (node (lf 1515577) (lf 128108474212521) (lf 16643981329) (lf 1515577)) (node (lf 55531042021443) (lf 13872496543862660726840) (lf 119859250413626) (lf 55531042021443)))) (node (node (node (lf 1597575) (lf 99135754527523827993837576) (lf 8523735135) (lf 116561655005256)) (node (lf 1269787) (lf 48934106603545) (lf 3375433) (lf 1269787)) (node (lf 10994736874783114616866) (lf 140202699579551) (lf 15301640197) (lf 10994736874783114616866)) (node (lf 136901614182553) (lf 139104127639757) (lf 98967321215016) (lf 136901614182553))) (node (node (lf 1122439) (lf 129207314768067) (lf 8389402689) (lf 128657088397396)) (node (lf 14832345243) (lf 136903761928345) (lf 3440987) (lf 14832345243)) (node (lf 12819226795) (lf 108203214782563847118798918) (lf 14228185172) (lf 12819226795)) (node (lf 68723570860077) (lf 62129856946257) (lf 109963242962996) (lf 68723570860077))) (node (node (lf 139273) (lf 16040845519) (lf 3211529) (lf 126458467762266)) (node (lf 1318945) (lf 51133398294605) (lf 3441003) (lf 1318945)) (node (lf 11363464596172608782356) (lf 62129454243881) (lf 12215001142) (lf 11363464596172608782356)) (node (lf 140200551833775) (lf 8523817079) (lf 123157516910646) (lf 140200551833775))) (node (node (lf 30238650327059) (lf 52232775721031) (lf 3473717) (lf 136354743648356)) (node (lf 56628540153895) (lf 53332690001951) (lf 3219847) (lf 56628540153895)) (node (lf 66524279136309) (lf 109412288176133265261609034) (lf 17046683665) (lf 66524279136309)) (node (lf 8412670172895966150788) (lf 136904768684216) (lf 12483166266) (lf 8412670172895966150788)))) (node (node (node (lf 73733) (lf 8560262142083443769540) (lf 17114579134) (lf 125357748158536)) (node (lf 102814874558611) (lf 48933972287513) (lf 3375445) (lf 102814874558611)) (node (lf 3020251173) (lf 1013431976714698912) (lf 917509) (lf 3020251173)) (node (lf 94905178124558541550665754) (lf 1957999) (lf 116559507521576) (lf 94905178124558541550665754))) (node (node (lf 40134926082057) (lf 14027432133) (lf 7584096321) (lf 139652204838996)) (node (lf 2080595991) (lf 51133398212635) (lf 3514795) (lf 2080595991)) (node (lf 16040583343) (lf 130857454854342) (lf 15033491552) (lf 16040583343)) (node (lf 68723839311917) (lf 974899) (lf 125356405981236) (lf 68723839311917))) (node (node (lf 1712273) (lf 941365585509941392) (lf 3326221) (lf 138553095848026)) (node (lf 2885984291) (lf 68725987057749) (lf 3359091) (lf 2885984291)) (node (lf 93696104703966975552176150) (lf 66527500738633) (lf 13422362641) (lf 93696104703966975552176150)) (node (lf 4362592305) (lf 8523800679) (lf 12214730806) (lf 4362592305))) (node (node (lf 100615985504407) (lf 103367511405016791359471638) (lf 3408183) (lf 136354877866086)) (node (lf 127005338427555) (lf 105785658228184424664121374) (lf 3441021) (lf 127005338427555)) (node (lf 35737953542185) (lf 130857723322570) (lf 10201071640) (lf 35737953542185)) (node (lf 56630687948871) (lf 8389615675) (lf 13422362688) (lf 56630687948871)))) (node (node (node (lf 1122437) (lf 1663051) (lf 8523817073) (lf 136352864600136)) (node (lf 837756402579759250) (lf 136904298930391) (lf 3490133) (lf 837756402579759250)) (node (lf 11879686309) (lf 7181492323) (lf 16912449541) (lf 11879686309)) (node (lf 104466222637226) (lf 62129856897071) (lf 126455112319016) (lf 104466222637226))) (node (node (lf 9887797121271134814212) (lf 7449731143) (lf 3219847) (lf 126458199326806)) (node (lf 12819112095) (lf 122060556427466) (lf 3457381) (lf 12819112095)) (node (lf 3691421747) (lf 130857387475110) (lf 917511) (lf 3691421747)) (node (lf 35738356244535) (lf 13651140118577370775602) (lf 136351522422836) (lf 35738356244535))) (node (node (lf 46732801122323) (lf 6107586627) (lf 3326223) (lf 128657893703776)) (node (lf 11476983971) (lf 123709890977997) (lf 3506547) (lf 11476983971)) (node (lf 104465954168982) (lf 66528037642281) (lf 15033573472) (lf 104465954168982)) (node (lf 97322144410151951708749891) (lf 7986798647) (lf 12482773050) (lf 97322144410151951708749891))) (node (node (lf 7896026205551422750854) (lf 122060287959190) (lf 3522871) (lf 138554169589866)) (node (lf 89464347826477860678582308) (lf 140202833862871) (lf 524293) (lf 89464347826477860678582308)) (node (lf 66524279119913) (lf 1941613) (lf 119856968712216) (lf 66524279119913)) (node (lf 127008023044291) (lf 8255266907) (lf 15033172032) (lf 127008023044291))))) (node (node (node (node (lf 1597573) (lf 1646665) (lf 14020088513050138345532) (lf 16643981376)) (node (lf 84628054252200188107210760) (lf 53332287348821) (lf 3408193) (lf 138555109113976)) (node (lf 58827831877675) (lf 140202699612367) (lf 14362001413) (lf 58827831877675)) (node (lf 136901614297257) (lf 68727060930661) (lf 136349643374616) (lf 136901614297257))) (node (node (lf 188423) (lf 129207314784459) (lf 8389599297) (lf 123159530176596)) (node (lf 6241624093) (lf 136904298930377) (lf 3539287) (lf 6241624093)) (node (lf 4228243495) (lf 13134568226422340206628) (lf 524295) (lf 4228243495)) (node (lf 35738222026805) (lf 140203773452495) (lf 100067638165556) (lf 35738222026805))) (node (node (lf 1695903) (lf 16040714443) (lf 3514795) (lf 139652339056726)) (node (lf 14966579351) (lf 1810525) (lf 3506535) (lf 14966579351)) (node (lf 3959840803) (lf 57731273498665) (lf 16912539772) (lf 3959840803)) (node (lf 140200551866551) (lf 2072805) (lf 116560447045686) (lf 140200551866551))) (node (node (lf 1237015) (lf 12544200349672429731860) (lf 3375413) (lf 126459138850916)) (node (lf 55528894341157) (lf 1826911) (lf 3449251) (lf 55528894341157)) (node (lf 35737953558581) (lf 136904835670185) (lf 16644186232) (lf 35737953558581)) (node (lf 46734412161093) (lf 16712016089) (lf 125356808634426) (lf 46734412161093)))) (node (node (node (lf 1597587) (lf 99135754527527676485877768) (lf 140203773386943) (lf 117661166649416)) (node (lf 50031738724379) (lf 48934106505241) (lf 3408201) (lf 50031738724379)) (node (lf 129205167038635) (lf 1843297) (lf 15301910628) (lf 129205167038635)) (node (lf 1116994424494424216) (lf 139104127639725) (lf 102265856147496) (lf 1116994424494424216))) (node (node (lf 1237127) (lf 981897982156300482) (lf 8121098337) (lf 14227996756)) (node (lf 10805813397) (lf 1794139) (lf 3490139) (lf 10805813397)) (node (lf 16040452267) (lf 108203214782563847118798886) (lf 14362001415) (lf 16040452267)) (node (lf 35738221977645) (lf 1007735) (lf 116560312827956) (lf 35738221977645))) (node (node (lf 663569) (lf 62128917192777) (lf 3178765) (lf 128657491050586)) (node (lf 123705863954585) (lf 68725718605909) (lf 3457387) (lf 123705863954585)) (node (lf 11363446580124630417428) (lf 66528037642341) (lf 12482723857) (lf 11363446580124630417428)) (node (lf 140200551833759) (lf 8121147495) (lf 125356540198966) (lf 140200551833759))) (node (node (lf 47832446984211) (lf 52232775720983) (lf 3506485) (lf 138553766936676)) (node (lf 56628540137507) (lf 52232909938767) (lf 3375485) (lf 56628540137507)) (node (lf 35737953558569) (lf 109412288176133265261609002) (lf 98966247473176) (lf 35737953558569)) (node (lf 1630279) (lf 8523849851) (lf 136351925076026) (lf 1630279)))) (node (node (node (lf 172037) (lf 7969930299079227113608) (lf 140203706269886) (lf 126457259802696)) (node (lf 120409073885339) (lf 66526426865689) (lf 3391829) (lf 120409073885339)) (node (lf 4094009387) (lf 1013431976446263456) (lf 1089648) (lf 4094009387)) (node (lf 105016045559963) (lf 62129856929895) (lf 117659019165736) (lf 105016045559963))) (node (node (lf 79791760533807327459983364) (lf 14832771277) (lf 3162371) (lf 119861129461846)) (node (lf 4228112407) (lf 104576584825608357357961290) (lf 3375461) (lf 4228112407)) (node (lf 62126769446953) (lf 130857454854310) (lf 15301927012) (lf 62126769446953)) (node (lf 139100906021037) (lf 1007715) (lf 126455917625396) (lf 139100906021037))) (node (node (lf 3422740499) (lf 5839167571) (lf 3162383) (lf 139652607492186)) (node (lf 3422871587) (lf 53332555767837) (lf 3391859) (lf 3422871587)) (node (lf 93696104730988573316399126) (lf 66527500738601) (lf 14362001425) (lf 93696104730988573316399126)) (node (lf 96716463925156082222497824) (lf 8523800663) (lf 136351656640566) (lf 96716463925156082222497824))) (node (node (lf 118209782161559) (lf 103367511432038939215052822) (lf 3424567) (lf 138553901154406)) (node (lf 127005875298467) (lf 123710025195735) (lf 3383707) (lf 127005875298467)) (node (lf 35737953542169) (lf 130857723322538) (lf 109961363914776) (lf 35737953542169)) (node (lf 127007083520195) (lf 8523833451) (lf 14227767360) (lf 127007083520195)))) (node (node (node (lf 1220741) (lf 58829979623499) (lf 8523817025) (lf 138551887888456)) (node (lf 981871590655615122) (lf 123709622509721) (lf 3359063) (lf 981871590655615122)) (node (lf 15906218149) (lf 6913024067) (lf 16912523388) (lf 15906218149)) (node (lf 104466222637210) (lf 61030076833871) (lf 128654135607336) (lf 104466222637210))) (node (node (lf 1679533) (lf 7449862223) (lf 3227907) (lf 128657222615126)) (node (lf 10671579287) (lf 999920078253801626) (lf 3539301) (lf 10671579287)) (node (lf 3959857203) (lf 1908841) (lf 1106032) (lf 3959857203)) (node (lf 35738356244511) (lf 2072825) (lf 138550545711156) (lf 35738356244511))) (node (node (lf 46731190542357) (lf 51133264076869) (lf 3490073) (lf 15033303136)) (node (lf 93469629776035) (lf 139103322218715) (lf 3539315) (lf 93469629776035)) (node (lf 101167352037526) (lf 136904835915977) (lf 15435874321) (lf 101167352037526)) (node (lf 13624729795) (lf 7986667575) (lf 109963645616186) (lf 13624729795))) (node (node (lf 1253401) (lf 118761685827734) (lf 3359035) (lf 139653681234026)) (node (lf 89464347826477860678565896) (lf 123710025162911) (lf 1089600) (lf 89464347826477860678565896)) (node (lf 66524279119897) (lf 62129722712165) (lf 125354526933016) (lf 66524279119897)) (node (lf 127008023109831) (lf 8255266875) (lf 15301640256) (lf 127008023109831))))))
set_option maxRecDepth 524288 in
private def p2223214 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x56a375c0f702c51ba6035828f04e91a9618c86a48dcf05bc0a186e5837a054226bc4d7077904c601881308dc7073c20a46e1827e04f42e0424583d20914192819909b51b6e07286db0d951b7e06282828dbb0c6418d867088af13ac22b46db8876052a241c32d09060c9223fc13f02950ca6132847f06511b4e1ed86d288b30d040f4820b08b2099236cc4f5080d12ee1a083248933139c24c448989ce12ea23ec48908f91b5e18c83870d551b5602c819e8da709c419686d181be128a24ec1f1049e082a230c49d08c205322b5c37f06360c9a2b1c153022205422a9c56b0ac6154a367c397063a0cb2366c13d02951b2e07282c28d930b9424a46c781da0cba221c0ed077a0cbc22184d688ef139c23b46c581ca052c21d82e28d87129425a847a81570f6c12b81f103d209c405582648d830f7c03582728d7b1af40a646bf84ae099235ec49f08cd1aee1ca84108d73095c13346b78286054a2b1c42b0ac5082618d837f069e0c92042c27504120212228c45100851ad609e81528d6705e409f81a70295159e1df85670aa610c42b1444f889e00f2358c2e706291abe12b806104cd1ab61aa86ab83d20c9221cc493064910de21c84368d5307c413846a780c20532352c1e9064a11fc13246a3820e042c15c82b7011e024c111821f0d351a861d880e50d3e10ec193469f876a0184072817b029d184e32c829d0c7514362868613053a183a286c2a1054e18e227ec1f906691246269849089a3146427e83bf0a3a10ac28a449f89ee127a241c2e5096d1176288801b0a19116e22d84d1090511060f8832c876f010c220845c8037006c00c83b68d330c6419644f181e60cda264c30b036d13160fd8334826304c4025446989e611a225cc4f30971117e25a845e88c707ec1404445888a118a260c3bd08ce13dc26a44bd85fa105224dc4f309e111c623984668887110c2614449889211c224bc269088f111c24e449384d211fe25e84d3093511e624e8461896a11ba22cc48f089713cc24b443b833211b2204c30505050ede18c8328871b112c23f4379888e124a1b9c1f504e208fc19642ef87b6096c17781f504e10dc609f81ab02950b9627b84c085c707a419442c386320c9a122c3fd04b20ef2113c24b044d08e61d4824b009508b618d837f06dd08ae18d838306d908a627b84c8844f04d4025422582ce0d041db83af026e03b4072832f022703f426084f708c1025604a865d022617f20dbc3a70821044e1f882250cc50446038806f0165043e23c80df89a61312059c0ef01e2025e21d8000812b02540db8664812b02cc3318097012a0444089810f0aba14d428583f901be1924116822b044e004c025804101360b9411c41b7812a025c1b981110aba14d40db8095012e0dcc20940b3812e02540888113021e157429a850b07de0fcc3328649045a08ac113801300960104114809b039602cc0cf41b78822072c0db4239833e03241604229812e025408881130aba14d428583ef07e61994324822d06f2004c04d82c0836f09140254199888a12f2090c06b02a502ae0db849e812f0254088810f0aba14d428580ab024219941f783f90cc6192404c809700960e34020837505c6093415e412181560254088810f0aba14d428581210cc60fcc3248099012e0de422c8041057a08e41ba4121812a02ac0cd84130332025409083710811066604a80ab0336157429a81990d4a11620ccc55d0a1602b41c683748157066405582c50c920fe42088664833314d42ae812101560b1432483f90cca11640e5819e81570254088810f015619241f982290cc502ae2ae85350a160b0c1bc866507de198c05582e50081048604a81110aba14d40cc81210cca08a433183f30c920b141bcc309060e012a114c5fd044b197c1df84310cc106de2258494834300040738698824302540cc810f0aba142c1f783f90cc619240dc804101570b8c1614095812a068429a855d015619940db845906f60ddc04a850b0242198c1f986490456012c0e481a2836f02ac33280950396068a090c1b9071902ae04a855d0a160fbc33180ab0342037e1f7866303721a82055c379071a06e40d040958aba14d428580950156037c04c812108b219941f786a10cc60e341bc412186ee0dec09082330081037e04a80ab0aba142c32481b707e61a7a04ac55d0a16037c04d80950c9206741f982250cc60e341bb40df81be198408fc5fd0862197a06fc50b0a6a15740ce80c1044a0ddc1bd82330452004c351809704560104025811f0262037a351c64907e60efc33142298aba14d411682290c92012c1fc81c90cc90896060855d0a6a142c09a804b0746091c332837907de0fe43318649012e0e320dbc64907e6198c1fc866506f215742858197015606dc02082250d461a9606184148d4719241fc86650aba14d402583a506ed1a862ae850b07de0fe43318649036e089c0204459874a0e8c025445188b210f601e843d08a11a7e1c686628d3b0e5c1974437886e000234dc0010d3300f421b84eb089d11ce27b8472871f0d3c193438d871e0e34020469783f609ea34ac419083a198c1df866089db0f6c196443b808610ec27684588d271164021469180ee09fa347c1790b851a360b985c302f2169a0b9c16d02e616aa1a1c3430cda19d41a0868086870d0c33383490cd50d0e1a1834f0ce5) (q (ReplayFast.packedGroup 6 0xcca0c1c16507a209ac1da83b103d20ab40e281850b0d056617a8009001a002c26f40d785ea05941e883df0d9a0f6c1d983c107860efc0c1818707d60fa40c4866f0c6619dc2df85a50b120074146869f00c211bc06b84470c3e09a40f082190666073c0ac8037066d0cce17a8415082600dc19980c702c51b362ec83bf0bad1ade2d180f30ce906160c481850b2e0f442d1413185ea04c22b3c00b0655154e0b386cc8967071c0ad42d3873a0b4a226c06102d605321dbc1bd0d6d005621e844d00290cbe18c832e85e30e2c227406583be019216cc25b05e21aa20f3c2d903ce099217ac5670aa508fe1db84b305e908f611f823c8a9b0d442a640b787ba02da090c4af08ea0482357c37f06d91aae14686ae8a470a3c291454d86fe1aaa269c54d0016002400684d28dcb18242f886e50bb107de19b833503ee03dc0194713827a059c0a847118b5a16ec2d8834b03e21b4c1cb85b8822b105427b81628007000c08a432b80060caa017c003005d00c600180308a0b000c2824033800600ca26fc00309bd01060018040816f05a405b46b1895e13941f241a183d607940d0408384e61ac4041470f88661352386c06101ad1bee1d08412892702fc03d40d786b207a424980d6877701941414323834e04fc26d40d781ca0c8c1dd82e281a7035c069814a8d37078c34d46b1819a1ac2296c3f10d95145e14686c089ff09641678266890b04f40b381bd08021bea0e9c13503a50ee6218801283630f7c09e8167038601c40a94007836214b2002c42b0025000e0018005000e13fc1dc84850862145a385c3fd063a120a042c257051a01840e2814d08ce11bc24f845f01091186030828d08c21aba1dcc4ff0006001400383bf099e10ac28b432381ca0d641dc414f89060ef4257844708921394134814f06460f92384c1530def11c40a646b983e2089a221c3530ded029e1cb831d0885028e05380a30d711c1e17c84148db7039c0d7814a877307a4171814f07721b6a382c2fd082103f6222813701f91c0e241848b044d13b60f8831d09d91af612b828d00c21af4360470187be048237fc0c103a11bf621a80128d530f6c35444ed872e13b204bc1f303ea025a37dc1530df311f41de46a584ae0a3435241c584ae0a34030846104d1055637c8684816f04f41a083190402136c07684b703660b94239832f02aa054405b81c48df310ac30546f5836605d407286f48def0c6c36b856a824f054c09381c300851bd6244845b064e1bce1dd814a8de3071c0ce455d8dae0c9225ac55d0016002425a41a181c60682093c153024e055234ec31d0d390456005800d005d043612c82b881ab035408a810c8ddf111c24146a782ee1a9a374c3530ad703942b546db88f209a236bc199087d009e015802704e91b2e18e84ae81270aec15b8093011e0b3434d42d783d60e2416b46c5859a09920bec17d02ea181a352c06104d11a8e105849f09191a5e15086968d2b19ec18d866c85a70b4c34942cb85aa0b2a2b1c07702b9151e00584848a87037c21f423d847a09c229fc31b0b7114ee12b86468a6f114c25b83268a6b0c6c31f453184ae1152296c06302990cae006800900610b5e072832a85a70b5c169843c8a5701dc13e425d84ba12ba294c481095a0dcc0c9452383e21b4a28fc0930d35146e12d82728303146c0c081790b19146e2c8817d0b5513760d384dc8a27050c0a8450f86160c34006450b81ea0cf2284c3f507e217aa282c033005e09fa281c3f307e2193a279c39706d90e0e2798679070619aa27dc3f507de17ca27bc0c700f50d761a9835d0cd913ce1c083870cd113ae2be806b0b95139e03c815c89c30fcc1fa85e489bf00cc018833c86e303941b844dd827e05d4072814a89b70d1c36d40ab851202aa009c5170025136628484de89af141426e44d589fe136a269c4fb09b1133e28f84d6896b142c26a44858a36134a025c503099d00b628984b4804b143c242401d803a00b200ac04d004a0052006c00d0095002e005804a8013002402540138a7e004a26fc53100251376296801289b714a400944d98a46004a26bc5470025135629a801289a7150c00944cf8a56004a25ac53b0025121629b8012806700cc00940318062004a017c02f002500f6242803c80031384000446589d6119222ac4e708a912be27984d6895713cc255445389ee114a254c4f70951129625a84ae891712d425241dd89a607721dec4df0779120e26e83bc88ab13641de445389aa0ef221fc4db0779077624581dc807b115401e439b88a600f2000c43f00010e661ee856286e70ffc3514245863609120e2c39903890ab61ac86c484ab0c642414239868a1a92088c3db06e502ce0138110805300a4059422b86961b5a113c3df0dd108160c682ac840706341cd4201868e1b2a01bc0330471005600a803683db0fc4115413b80660812068c03304010196019820280ab015412a401f803e0192029c05302750146210869480770144068402d805a00ea09cc033044d01ee017807a80fb00bc03e40e980a604e2011c02303d9008601080e8899707fc19e446b89a6133a22dc4e708d5115e27984ca8087115c021412b825604a40a842cb85961892156c367055a0fb21cdc039055a022a1c9c33b01d605520e2c39b073a010c22d81c48723096c312403f872200fc1c946ed81e6) (ReplayFast.packedGroup 6 0x187a041c13d04ae01ac030828d02d61c0423a847b0896117c2458267058e020a071c02b08220e540dd83bf029619141e285bf078618cc1e0866f07c2073c06280bd0396182436685f10dc2059c0d380e30b12018437b870081c7095c18c82ab06260b1c071861f03e20a241a281e9065a1b2435f40e38632080c34185a5044a02ce26084dc80570f0c1df86330296191412b83c10cde0c642b4851d078a16fc1f082e70602032417c801d0caa04940e681c90c121b342f886e102ce100424281a7077a12bc035807100de1124250858909ba11fc2d280e3040a00ac30f828904e1003e1e183bf0c66052c32282570cee0f0433783190ad214741e285bf002a0f842098415072a0b9c180830305f200c432a800f0d9a04f400e83a50d0619f41a0837f07fa09142ae843f095e187c0f2819901be12841968201065e16940fa80b3040a09cc1468588803b0bd4005800d0012133a007c2f505ce0f0c1df86330c8a095c33b83c10cde0c640ad8163030e0fac1f481890b4a00742c484f7068e148c007861f027605d610c821b046a008a0a5c18f097900561df8015006e052c322860902ea063c3314175877e10d4341414b802a00dc1d983c30782052c0ba830b033e063c20883a30496091c1c1827b050a0a840d081c5085218ba0ebc42b0bed07161c182d5038a08e4214866a838b10b42fa41a1850a0f0c1e086270cb2143411c82c7059e0af4324419f8c02052c0cf801482eb052c00a81750c0200540a58175033f063c216865a831f0bd414e82fd04fa104413d8185818a04e20bac17507ba061426981350b8610b438285cc830b031418685c304fa0a7421685cc82eb0bd40e781cd0262002c00680090a0a000c1f5815e8297005401b81338bf204562158640802b0054017c415049a104a00ac015005e052a07fc63b0bf219042cb81b3070e05d426d40318266060a017c3dd07860f041df83c508261054017863b0b92188c32285b101fe04cc08a8183018e05740c381890b2e00c42bd418385ea159a08ac3870c8103fe17a83c5005e16c41df86450786188c1ee85c9078218ec20a841302b6058c0c38189018e165c08a857b068e002435083a5070500be20a841307ba0f0c1e083bf078a00bc1d28133030619bc31985bf0bb219f4341834102b60dfc0c3818901fe16920c1c41302660e941ee83c307820f140c183830cd618bc2dd85d502b6061c0c485a10b0a00c61a386a0805f0bd4186850f001600242698031005e058a0c1c4bd02fb10a421585fc829700541df863d0cee12f432d84290ce500561ed867307b6035c00a40938802024a05bc387016d025e1a68096814f04f40a5409384b2024a04bc3dd014d006600c81a0805700ac04b414b82d61af209bc31b0d5d04160ba832281fb0d2c27640f986361532032c24300c900de1ed80370ce60f6c00a803701af10ac30040a18c0210ac339402d85ea002c004800d005900de00a83df006e175421585c2806f0f1400a81cf039a035c01b80f9014216aa07cc3c501f210ac2dd403785ea07340e783a7006e002409883e90006057a07cc3c102b203f407c842b0cd503f61e1842b0c5d03e607c842b0b4103e60d983b5076205d4156842b01f20cd41af861a81f307e430d40a1878217fc2c880e500f60e9c07c80a1066903e61d383c10bfe0f0c2fb801507660ec419f835f082217d4180830703d20a242fe82cb065101ee17a800b0012003426a401587b60f7c1e886cd002a01ec1e083c3077e0f1433786330cee16fc07c80fd0c1103e617a83bf078a16fc1e18633078219bc0ae815b0dda03e407b85a508260e9c1d0832b0cfa1a0c03a837f06a603fe350858881fb0ed41d881cf039a071c2f881a701ae16940ba82ad0c3e0d7c01b84fd02b100de17a83a7006e04c419d40d785ea03cc1b0810480f70bd41e883df0d9a0f6c33a8687078e0f2c33685bd00f6187430380d70376073c0e385ef01fa1a0407f85a306c604162788037067503fe0d3866d076a0ec41d780e509ba0d74236846703320e342b58327032619ec1be810507420dda07ec3d1038e17bc0e7860707b619d407581310d6e0e9c0fc80e502fa137419a846d067e03f434040d787a20f7c366801507b619d43438607079616f41e3815b0d6e05f40a5407f80b2124a03dc3d10d0e0f2c2de83c90c620f1c33683db0cea0f7c36683b100f603941ac82e3097e11241e3866d079616f4303817d09ba01fa03dc2f507a21a1c1e48631078e19b40f483cb0b7a0f6c33a801507be1b342d186b70dda057c25981cf039a17bc30381a700f6161c0398003074e0cf4050c249082101ee1da8177038900561e883df0d9a0f6c13580d70cea1a1c1e383c9079619b431885bd002a18740c181a501421adc0c28607034e17bc0e3819f02c602fc36a807a81430f1c1e585bd02ca181c0d3807f8bde071c0a5401587a20f2c2de83c90c620f1c33685190aca05941da83b1075e081c19980e5031e01fc30382290376071c2f781a709ba1a04236846708d20d7409b8199088a0e3424381d7064e0b5c07f819501420e2c00a422987a20f1c1e585bd07b619d40a5c66d01ca0ed41d784130df60e5433d868106ba15ac25b84bf04521124116814b09ba04140d2819d0bdd063e07d83cb031d0cce17a83d107b619d42d186b706c60cec19b8037039e))) (q (ReplayFast.packedGroup 6 0x11c02283aa815b092c05640c5863a13ca05dc415026a0312054c3d309ae175204ec0bb0152027228fc0bd03a114661ff820e89af050c257404d8abe01342aa44b18016003401243bb839a104a062c1cf0039019618280c501820b141088064862b072c1f7800d0012135a16ec05d00310b0e18c82c300320c9216dc60102f216da01ec03d09620b6a0b6c16d0d69094e16e82530621083e09f8452809f178c09f85b0809b013c026855703e2083a14cc0bb015200ea0f1c1e30af20a6430642118506084413e4213862a084c18941f9801207e2020c2dd008101960328282838b00340e283ba8a1f000c33a83dd0bad10ce18c8440885f0efc01543e98cba10d4301411f87d2047c219842f0c09143637a84f488a3114430140a78c5e19042ea80a70b09132626485e687d70b8434486810846181a170c2e107d511160f882890889142612b86a8813302640d14443827a110a282c42b0bb9086610c85a889fb199c2ce860109ba16da27bc5950bee16bc1c3810489e303b4373449d8cee19143418663093a187a26cc46d09b216a2276c53b0c69137e31e86c10b01136e30d85850baa0e6411344d98366177226ac5c50d521742269c605037a1752265c3a90825086e370821a813b002404e44c9837a17fa25fc3bf06a512d625a86fd00f5107e29a863a883b03140e242e1883e1074302404185c2010225dc0890b75124e33e861f0c8a19dc07e8682890f04d4208448586ba11ee34386810856181a1aec35d0c1210c4341446d835606a42d5402b82fa00aa1bac13506e90016002801c87e318b431185c70c1a18ac2bc83f10c5d11462fc85f50c0203f43024449827e069c0ca40498092074212ac1f104a905f60be8605085a197a222c2570da510ee004801282e705cc2eb81670c0d05ce0b9868e885310a41fd83f70bd510a62f983ff0cfd109e1e981d707a6095c212c42b0bf1108628485f107fe19f21a9c35302ab0f340aa43f180d608ba185c383061619ba1f7c1c90396002a1e6c41906190c2e33e837f0d050afe18582be86ef04d40968376857f0f3434540af8192030415f408b839e073400540898b6e16c42dc80fd0b59007e044808b015e007a1e8c00307a2190a1e9c62f04ae19021e8c00307b619d21e6c3ef07ee19f21ccc67303e2186a1acc6dd0cd20c74333405180a20d643414051861a01442148664861b1a1420d860486170fbc1f8867e8333190c31d8641041218fa015c02b0d05047608e83df07ba18f208ec5c907b61742081c0030bae0f7c32140bf8052054203ec0bf00b201f2080c677059e193207bc31d0331023e35f826504b218da001c3d30006175421885c280f3023c28f400387a20f34080800300f20e9c1d483cf0c82073c2178415060618e203cc413082207340e7810306020f3a001c101079a0f44210830b061a000c03c8009039a058a001c42106160c3417e80f708260734001811c81ef1084185830d05fa0ea41cc80f7002610bc25a4421899210541dc81cd039e03dc0048292880b01dc14f8281097a10440e78138877307340e7800c852f0c042084293877201ea0fec1cf00ea0582019c1fd0065078e14b82930aed024e0f18092879b0f341f541e183c208221f5c60b08621a1207bc0f700160e9c26543cf801a002400584d8823b040c1e7841106160e6408e43cf82720e9c1f5811d896a0024005870e820710142fc4101879e103433940e98206040408e80e8881b10c43004409874e0ea40e24405886618e21f5c39905050fa63408607086a19821dac3ff07fa1792067c6e908760dc2065c0cf039e01d406543b189ba0c6426043af8862190217ac21f08a1000e17a800280170bd4005400985ea0022006c2f500190e6617a850e82730bd409c404185ea010219cc2370cde0efc3364237878e0f04343418385ea060c004800d001600cc19c41f985ea00342a34163882600c40b1405586260c5c11b8054830b0bd40af833b030a0cda056c247058a102415e80ad03f10d7621284270c090d6634584210cc50d4e341868b084618221a6c68307de1a12199c649086a194213bc4350bf5090e2f684010ca108be0f8828f07b603f4368827683bf090c0ef822e86570ea420b41f9817e07e2194c0c901820b02191c2290b7a16ec21885aa85af0c6c35842d589ea126435f42cb853a09ea156c0c9066e0cd4124813084e307a414483d704ae0c640f8834504e2128426186a9081a0cb2138c4b908960c942028264847307a40f8834504a908d612b8289047108a61e283bf0b7e08962dd842b0b55086e2d481430b4d08662f685e70b1e17a42a785c10a4a02da103c27b03ea09f2101c5ed070e179a0fcc059013907d617a8415030a10420f2c3450682186a0e2c2f50012000a0d0c3190975067e1fe81998a861b3a09dc1cd0275063e185815b8746104209dc3a5082504961438257068207c40f4824f0d461aa2007c3bf0d06003c015c02b0cc5038e09a83aa805710d4304400f85ea0efc33b83c10cde0c641e285bf078618cc00a814b0c8a095c00781bb005610441ca813501c604e400e823b0746090433e868306fe0d0409285d9038e18242f8813f07fe04142ae85a503c207a430f82a706ce0852092c341063215a42a2851d027a020c2c4860902ce049425b82e508e60cb40f98398824b1ba407c85a5040a) (q (ReplayFast.packedGroup 6 0xea4285403f807e16d2010c4bf00a60c1c00e8021000b001403e80088043002c1f783a90041001625f8053060e001400e809b00fb07242654053897e007403e8053036e002a029c0050132007425f807d00a6026e00684b48133007425f807d036e002203ec1c90655014e00e81b7097d001625f801d05f21c1c0db83bf0009012e124824d0669010633585850b4205ec30d403f8c52008c0ef40258cde1a0c2ec85a5088616fa011c5b5027a173a010c33701ea037404c8182803f0cec0188334803b12fc00783c1078a08a41df842f05f200940c887070396104409c8395038e0724032801d054e094c0c682510746091c1888317007e0b14020809b033601f40cb8299003e014c09180e1004200440118215067e012c30085270aa216442ff85c3016e1812025c30b06b20bb4193842b096e19cc2d085d505ca084200ec4bf001e0f041df842f05f210441ca80250e0e019400e83a3048e0c2c15e802d82360d9a00ec1cb0392012c1f782af001a12c4004802d003a0f3c00983870471046e163842b023506360e5800583920fbc160800d0012001200fc039031a007a1bbc31d06dd0da62fc85c30aea095c28b407f80fe068a1b3c5f70c0217e42fa82390bfd0cf609e844c85db0bb433542f780ee062417b856283eb17fc2e781f50b35059e0b3816f0b190c562e785d306fe175217bc13102bd0bb62ff842b0cdd0bae1e3802a85a70c240e58414859704f422a42c18392072c03d42af83920c52119c3f507f61a2a10cc6c10d86093a0efc5ff0d4e15fa025c009001a002c02541bf872e18b20acc1bf089104b60318266817f0d1410c40718742104417c830108260324098833d02b204b41bd83770466077a037c3db02a601c403780be807b0d4401e427d87fa14a20a7c003029d02161ed8084844b0f7c298419f863a067a041c3df010508661ed843284230f74363417b852a05ea0b6c00302d9080e144850883eb0f7427840cb8606032a0e2c2fd0809062e00183e480cb0bdc032417385f210420a4c14902e505c620583cc824b137c2e840ff8c4617dc2bc824f0b8d00961df80248167053428c8466804b0f0401240a9840205c42b7402586a600940074065853a09f40fa82ca804b0094015814b06a50096171818f0056019401285e9040604942f185dd0e0e10441ca81350472177c15380b30a3e0fb41898165078a08a41638219043606cc230818d0ae50096050818b015207941a983c500560c3c1578707004a1042054c11d0316063c015806501520aac07f40a9823a0c641fa80a908320d040e282108317028401582a701660474112802b054e063c03280ff87da06340c580ff0139089611280a0849f050c0b884f2844b00ac1538225016701941f683c5030e02ca112c133044a059408e8319031e0f1412b83f508da086c229846704520534030857508561612112c02b054e01941f6417b82f61c32108c4ed0c42191c2c585db03e20da2100c16702d615d20ebc31903d2041208dc2ed0ce502762d085ed0ce619ac2dd860502360b02032c09d077e0192082c6ef04c9019603280a5814219da032c09d07820192042c5430881019604e83c3013a0d4c042821100c9021616980a50436027408e808506ce04142f8866f0b4a17642df816901da1824372811b88e21372082c2e3013a0d9c059408586a60cfc15780850a3a15a4341866f0c66187c322811b061e1aec01e4085814a0474169821b06a6027419f81050cd618a42f386150b9e16d431d83f503e206ac12b80f70cd217fc0b3802b0e0e012420883a503a202f402a82ab0afe01ac0424105814a04741a982d3067e04140eb81c58d76093a082c6bb038902961a9809d05a60cfc15780a500560c3c3838411004a0d9c10085f10cde16942df8609017604141d1830a84030b8c059c4590166141407fc38706320fd407f83db04ae10ac1128591027e0802059c3190bda19041e985a10b7618141fa83db027e02ca012c39505d6073c0e6848d0cd618a42f386150b6a18ec1fa81f1027e0f6c12b80f70cd20e8c1dc808b00120092246c395031e12340e2423987b608e2246c395049e0f6c21241c5863217b432083d30c3616ec1fa83db086604fc2a1418f83ae18ba052c09d0422029420a813b031e073c0e240ff8b6204fc07f44598c5e13dc2f042018dae0802176c6410c5e19ac11a861a85d714742b486830cde18cc30f803d0c890956005843a80cb1054052841100ca063c09a81c484230a8410881f504f500f612b83db03d20a24219825509860e2c1c4803c85c719ac21585fe85a70f1404e424f849e0a1e21585f4849f0e1c0f48255084902a608e85ed0c820f4c30d83990b0a17541fa822701521282092c5470be5046e3318645050e095c1ed83190d0615a42a2851d0c3e07a40f8824f024a127422c82eb05da123c24684b905ca0b8c192843302360b4a258c0090961151e20c85ec86d3050c38140ad8916120a01ec44b0d7e00f4134409d87d602b4242811f013a0f1c1b440ad890a0fac109811e814b10440568414807b029401e453b83e203da056c0ad01c514d609f80f685bb018c16e453180de0174384452589020652291c3d10a62190a160c6050baa13c42d0421388220b7c15e824701c61052024c0470091027616f821308220e8c1d2809d058113ce0de8700808b) (ReplayFast.packedGroup 6 0x27600f8053078a0f0404e415d82e20102029c041061a014c0204075827a039429b405380ea1904002865104b6100c1f980530c0a05f41e080710cd60f1433c830b0b760c6c0d9811309ea101c16783c30c5d014e002865107e6100c1e183c10c5e0b3c0ae830b03120f04335860502fa0aac1f6822900a60cfc0d985a10a1a101a0aec0710055044e0c382cb0ba901d61df84bf0d06052c0be404b8c0a1a1420d8041877e1a0a019c0030d021a141ea83d707b219cc32085d500820624151852b0d22012c273803280970a8c34881ff0a56032417b404180061a041e2807500061a04342801f0b76012c31783d90baa0f5433983b300a6010203ac00307821a02025c00307861a02019c03304f21baa00fc01f00961a12039c3c50b75007e0018681002a01cc001868106be014c00f818680e7000c340835f000a19442d083bf07820f0c114801f0d0619ac3178641030e0b3c01b80730b0a1a7c23c86aa80e70d7c0c4815d00e601d420481f68097000c34083d507ae19cc02586408153071c2b1409f815215c42d381770b85007e00f84c480f701ec2e24095812a00141df82be812b0524089824d058203440dc84cb04ae025413b81490226093406881b90996095c04f41b98292044c12680d10582072412b81b907fa0fa20dcc1490226093406881c904ae06e2068c415036e03440e58008849b044c281800e83730b142fd409f87fa0fa41604059838e0abc209824d008a0eac0b1812f0de2068c0dc8059013d044e089867f07fa195a04bc5ab027a164404b860280ab02f402a42c5812a10d4160c65107fa19e2100c3a3074a0022054c0a9040216aa110c22105e90af609f848285430d640a484ae852718942008292853318ec2f185b10bf2165c066863c852718a42f085950c5616bc06685f6807f09fc01f831b0c06160c353862c832f065c2ee427f8a7e16d20fdc413019210420a4c3b50bd61004327409b8436116c0a4809a803f0a841af81fb0d2e093400f427b8bee0976218862e84af0c04181800883230644241425382861be428940f587ba03d2124c1cb03920022118c3330bf5079e2be85710b02079c2c142198ca21754339867903cf04f41ee870a80bf096414a84ff04ca079c02f805b0d35078e18f825c83b70e0406282b5080d007e13f801f04f506560f185870c620a5430e411981921b7a06dc3fb0802191c002863680f30fcc24084ad09ea06540c982b7080e036c0ed8231023201e210ac31b0632160c0388580842717a430085d1049e16020cdc19b0bfd08461fd84010c1600142fd415b80120c040ad41f98d4e0cf42e141bf839e00220c2c5fb0b321374325414988ee115418c814881f306fc317402f809200ba058c57f0af615f42bc85710ae607a4200818480f7174c07c85ce8027177c30785770c1a02c42e2400d85fa0852005c3fd0d95002603d800903f210c412a400980f6002c0068009002610ac1df84ce819b04fc1d8408788be122c0438273019a0b9c02a41f5859e041204cc0e50131031e14d8462803f09e4063801e80970a840fd835f04f6012c00f80c704fd02c6146821880770c4418b80b1007507b6110839f06d9066e18d8602826313b400280af826202bc311417389d618da0b7c4ff04d2187c0f4866e82bf07a421c4131815e0e42091c609059e17da089c3f707f2193a06ec38905e102ee295815f02ba0bfc17d813080a70d8402940af84b2095c31b409982de03b40898210811705dc0d982cf08c101962fc828b0bed0016091811f05f205cc00e8707077e034404c8411000a02ec0fa842b011500160b983c10246047c17c8173003a037403284270e0e001406881d100e20efc0108411072a108418581ed030e19e430285d50cd606a40a1831b0336115410e84f5015e0b1c20341ed823e048c0b9800505f2007403883bf01ba0194213870701a21bfc0108411072a108421586030bf2170c2ff83df02860c6c22a84cd042607b206ec1730782048c0b98005023e0be400e8071077e00842ec814300ca19141ef863304ae1c1c06886ff08220e54210813708aa133406e8213843a0b120cbc5c30bfe15d40a1819682e7047c17c821302b6094c109811f05f2056c242811f05f205cc20a82930492047a12ac00d04a9084e14c82bd08f6026408f82f904250af614c825382e607e4129847a83eb07d403d42af838e105214cc48502e6047c17c821304a60264149c009001a002c1494253823e0be420a824985be0ca20b9c11f05f205cc09a8414848f138c0c54239839a105210ac4870979047e08f802a83eb0c24371411f877e047a0cdc3d30bda19e433583ff06361154266836c830f061c32041978bf2180c1ef870106361be20c8c48b04e903d61ce80f1065d022e0e7808b077210ea070c0e10d0219ac1aa861a81c303d4070861c81eb0d3c07a418d8bba14642d5418787be17520c2c14307be15720c1c31b0a3105ee30d86ad0cd505260fa85e68273052434685bc8183011406084168237046c2f441378cfa0c6c337412387920f0c242411b8b6e06ac33b40f586b61852070c3510cd90376341867d026e19ba068c3a9082102de0e684ca813713f42f44099860e06da029c0f3030e061437640218bba17b421585f080230da42fb4005897e0b4c25f801d00a60c14183802106be0014008800b01a2)))) (q (q (ReplayFast.packedGroup 6 0x15ec2fc81010c7e0f1406d852f0a0e155c2d8804f00c2069c353846708de0e3425484470892064c133826905660ad4083810b0125006e1df8051003607340e780090202000414e82a5054e0a14187823b012a00842058131000a0f0401484a10986009c2498451085619cc354861a8053008405283db054204fc1144027800a123c25084c308a2124c0d480270c2e18ac0258176804f102c061813107b6009c1ac81f104ea02e401480bf068a03e4026812902e208fa014c66901fa19aa00dc3c1053a0004010840b054a04c415382ab0036185433385cf0afe07c411384a708fa07b200dc29d00020a9415382ab050a001400d86170c5616040f4802908ea084a014c62b0896023c352804b079616da00dc005053a0aac15382a5081604c4000802100ae0474142830f03ca0c6402f809905ce01cc0a18029097212bc00d84e1080210442ac86110c4a0e5401e4029800200840028285053a0a9415582a7081604c408e805703ca017c039814301320b9c18c8051037611d424784c3009a044404085010c1a18442bb840105e601ac241819102ae111c0f983bf0052016c0b740818d7602fa039c3190b8e17142e5857103d207c4200827500e6123c261820b041a02fc04083ad02bd01ce18c84b9095e08ac10d83cb0bb1017e18c829d023a0a9415382850942128c25c849101be017c2e385c503d207c405f820b075a0c9202fc4a708fa1284000802108160a741528131055600140a184af080215f412785fa80af047412186730baa020c18c81430159000600080510392095c20881cb001209040e381bb053a0a9415583bf078a02a2000c0510392095c208839500a602540e3807d08160a741528131054e0aac142800507c2017c03984c3098e0de42458083084a126c04180d708ae112c08e81d7070214b40628377050e03640418381023a009c1a581f1009a09d4268805702e60ac4111821f080e00040c780a3022e0e6a041c4db0c8101ce02881cb0392002412b84110482071c029807d03760a9c15582a5053a01cc320862f0b0a175404183c5097501ce153807d053a014c0ea405f850a01cc22880c3050a01cc22883f1023a025402f81b50856190433983990cf219442c2853d0a2a15842ea831d028901ce263848b01320454008405f87e2025402f84c3098e126c25584570916026409286370c7e19040ed82cf0571017e228842b014e01ca028c29d054a0a9c155828500a2057402f807d082610540228257060204bc03f83c50111030e215861a81131054173800f081604c404c84a10896122c1f88005014206e410c81e70d560b3c0b9864f045e184203fc07f02c5017e0ae8051012a102c14e82a502620a9c1558285000a00840a3815b08060f1407a805f0c2e18ac025811b078205da02fc09507b607dc06185210b72022427c854b0b5e15bc02f85ac81870f6c0fb8403012a04fc0d581b30c3218342bb831d07020b3c0308453018506ce1ed81f7012a07fc0f8819f044a0b3c1e081b283ef02542d98611027e07fc0fb42258c5a14d42d7405f80be130a0ffc35106960f0433341f78c9a14ec32741ed849e17fa0ebc6190b061ae42e941d5885611420dcc5b9063a1c420d6c3df077a064423e81ef0725051e0a380f50ce5051e153861b054a18bc028867902ba0c741e0866b068a104c20a839505ce111202fc2cf0896126c005814700be06b41c28406836719a41c1823482ef199c1c181e905aa101a045c6770c56022c2c0417187060b3c11a415d853a190414e842502b7003c07ac4cb01e904ce14e813281a31094322407d81a201f412b4129866204a4196414987ba04f4260833c828b0a34167806b044e064425081450896017a010c3bf004101060aa80408247048c0a440418be2010400284e082ab17742f68431077e17ba09dc38b035e039c379838e82470014214410180ee04ec07ac2570829030e24a84ef04ce101c3194059800a016204cc26b0131030606180c081db04f411240e5863a07b205dc34101e902ae09185fa815316fc31986450bb2020c2c4409d803a161204cc11d024a135413986a900d615da03bc13b039e056a029c051039607240ad4051882a104c1d28256809704043154041846613ec2f8403380060d5c16b401d878618bc020861b00660aac32f82a30c82014c00e8651059219cc17480ab05d619aa019c3bf00a6012c00a80328097026402983c3003a194431780410c3619cc03b84a10986012c320820305b20b9c34283c1082219ac1ca80be80970f142dd809900a60f0c00e86510c5e1a0c167804b04b2010430d8673078219ac0eb813d027e17542f681890152014204cc3c30c5e010430d82910512197c320814b013101de225805307860074328862f0d060b3c12c80410c3609940f4815c80a31a1434183c30c5e010430d80530ce601441e0866b04e2190403b80ba81330554341404b8d060fcc1a680050ca1010610286050b4202742ea804b00820f0433580530ce60d1c18c81bb03aa0f1420985bb072a0262020c0410b42014c339809d0baa03b4302801f078a16ec0d9871308ea11a42a980e502bb0f04335409d813a01040c4815d02aa00c625981c7082a104c1818301006105760be8040813b16842f6815d0d0a02741e0866b00820fd4302801f00a619cc0be83c5078607142dd83d30199) (q (ReplayFast.packedGroup 6 0x2c60078194815f003c29140ad801e143a055c00f020502a600783d0814f003c0cc40a5801e181a051c00f0cf5028600785d6813f003c340409d801e187204dc00f0c8502660078630812f003c2c34095801e19d2049c00f0685023e0078484811b050c37c83b681170014000401d86de00741b640898402074a043c13f012211542924021804217ba01fc223043e00fa041c1790db50206271847302da019c141407780ee105203fc3c9015d00062fd80010ca610c4328407b874e002203cc1c3006d0136080804d00b210541d4825680870ff422a8042801718c412c800a80eb03c40e0815080e7002417d803a80df088c10f8107007d01ae0f582cd0d7d01860f7869880af0174031803e8023139427181e308e60142000c00100ae0042000c0010461007608481070039017e0e681be80b717fc218866a803f007c31e40578bf6108c328403f807e00aa012c0310055007600e80250441015600e80dc80a30074037404f803a009416e404b803a00941614019804a007400c4047803a00940934043803a009413e403f804a10da01bc025003a1a4a018c01d004a010a016c01d087900ae00e844e8053009400e8372804b0094293802b00020efc014402b8a660efc21685448053152420d8544804b150429e84310a4d00762b08551086210d4211801d0ac9007e18c863a803b15b4000855a8023004400e4015852a005200ec3bf0d150056030815e801f0efc007802a8023100c1a9800102f9003e1a98001878200740088001001e0ea41d380f504ae009c004400f802200141e183bf0452003c00a802d04ae103c1d2812f012a0d641c1801f005213d40124029812a102c0a58131003a122422a813f027a0084014811300f6171a016c14b0786003c00e8011072a000420a8135004e00241d18241070600b41884027808e015200ec011003a095c1d283a906b20254097840f05ce052c002840b07860efc114800f002a04c4185801f004a13d42778455095204fc09e80210052068c2e585c7011a0b3c0864025880e063c05582cf0061007e0d281ab033a008200ec14b002200042058415026a0f0c1e28131003e01f402981c70396003c04a800904a200ec102801d0856180404b85c2803f0efc0088415026a06ec0a58001003e012c1d3835f00120fb405e81cf02ca0c4c1638025030e00dc0684025877e0c2c1148021027e102c0a583c302620f1401284d9004d009604a8229077e0f141f086cd0c8a19f402782050049009e04a813f0816052c0988027080e13d422d8455007e0dc418d82050b3d012e00f80950452008409f840b02960f0c09883bf078a004420a813500020014007801506b20e0c26c845309de101c16380ab06260c4421580bd04a2095200fc229004204fc205814b078604c41e28011082a04d40138001000a040403881d1023a003c05e84e109b20c4c163801f040a027c01f84f50142101c18c8051070e063c230809c807f04fc205814b0262009c22d847708aa053407f80610429007e26c801f01360e1c36c403d826a1072008c3c5002100c621586508027096c01e4011809a00840138005081600c401f803507860efc114814b001e00542098411026206ac27081bb05ce095c0098011063214e4288855f0c9a012c31e860100f2022c102809a8023001427080210356102c0988455057a12bc22984ad09ea122c23a846700220a4c0c282cf056e101c10e837d06ea0e0a008c1ab040a004407f842b03f20272028c5c90c460a640a482050af5004e00284e1004206ac2058131004e014418c801300ae17e42e486230856052404e40138bea004c215801c80af00842708319057a122c101818e80a314e4288855f0c9a185c315804b0c7a07a414481050d7e126403c401f8c0a168400f80cd0ce500fe01f804d882610440e48256806301f4018803f843600d614b81fb07760022018c03100e2009c00283c30296104c2088257055a02dc19f835f0b92171c2e285cb0ba60c5401b8244806300c40388027000a0f0c1df814b08261044156833f06be0d8418585950b26167c2cb859907be0912018c07d004201c40138031007e01341df814b0069013638285b0807f05a4114403181f600c40b381690b5500c61148413077e0f7c2088301055a0cfc1af8030806b191432080cf0c7d00c6002802700e201f4010803506160254000825b006201d404e8137063610ac30140358caa1944067864e806301ac1858075026e0c6c1b8861908de00d414780868053071c01882af082612f40c4830304ae0c04097807e804f0f8400dc2e3067100061e2801b00a200040e681cf04ae06dc0044001803601c404a80010042014415382ab054a0a74142821b07820efc11483e7007e0134014816b004d013e09b858902d600f2026c29d0266191201fc095081604c400283e10b92171c2e285cb0ba6173c366803703d20c6c0fa4029855600a42c2403d87be0482014c01b00e20004205829d054a04c415382ab000a15dc2bf82150b060d441bf80b0804f086c0dd840b026201ac38081ad08ea09fc2348197034e00fa00dc0010042102c14e82a502620a9c1558285061e006c30786230af618f406d8027023a0f142d8806100520f043094029863207a424b82bc804f0a1414e82a5081604c402881bb0002008400d82a70c1e001431b86230556) (ReplayFast.packedGroup 5 0x4001808b07920924049823b0496062c27284e909c612e4225846901be11cc22e802304b2033400984af07fa180c33c85d30cd219c40328153017600dc033806905020a7c2c140238102171a00cc0050796030c191808b08160f2409883590002000c049818b09ca138c25c844b04f60334009845307fa19e421886028027024c011813d02820c5402585d0800b030c07a807d0092004c1428005002f0bf4382800d007a07440638026800b004c1e580c300fa086c058828b01160964038812302aa0c8c00080030792001431f841f034e114c00784b704c6029a009c0c300e201f409181550796086c07a804906460004001808b0162096400982fd0e0a003401e81d1018e02f4013818b053e139425c8469095e066c0d386b3029a07e40ef804f0165004e06180b100e201f40aa83cb01ea06ec1e4808b04b20c8c00080030026180c2ff860506360d3c03a824680270c8c000805b0646022c12c80130862048c00180cf01961394233818b06421aca009c21b0862069c12c81230006145433c85d50026032c320831b006612dc24a846701da053c129843f00b21684066806b0d66020c069801705520d8c01c8019007e07640ee81ef02e902c61e4827a805308b412f826d005101ce14280c3079212f40e28085001a073c058825100e50346002825d05160eba02fc03501ea0e9c02f40cf8cf2175418d84d6819b0964168812c806f00dc018802d00aa07ac0d040b784b207ac3624091880202440ac40518bda190433985d5016e100417781e300a1032e2f681830cf1032605d810f00ad00060bc800081830bf4103404188020102009c1230cd617b433c85850baa19040a1831b002502de26985ec80f3070403c40b38b0a08242c1406f87fa0dac03d84d106da01bc1b7408580be12f203fc29b013901ee03f807b046d01fe051809f06fe006a03dc0a30702027a03bc0ab0136028401080bf04b6094a007c13f016500062d5817f0aea0314007811f0186000418180770182032a03ac211041d01360e3804c803b0ff400e406582f204ea02cc17b013d015e1ee8074802f005c02b40278192009a004c3fd01c9001603280a48003003c16d8605069216ac0bf8575023e060400180c502ca0f8c1ae82e10202001400081c5006a180c02c812302aa01fc2fc8395063a04fc0cf8085031a10fc24181ef0bea12dc06f848b00720aa434e80eb0012073411c816105ce019c28d40098c0a0024074825106ca085c0f085fe801f047c062800f05c200d405b807a801f059406281810b5605fc2ba80f303fa0b82005c00f0015031600781388187003c1f540bf801e1a5205ec00f01c1))) (q (q (ReplayFast.packedGroup 4 0x6ec0108017034e0ff4050813d04b2134404d80ab011a003c13782610085000e061808b0002028c1fe80bf00f60f2c19180a1027a03141e4809904b2006c05284d100060254056800b08a6120c21f8475092a119c252846b00ae033405b8009000a00ac0168047006201e405a806d0172054415d80ef007d001607381af0aa5000e00080bf00f60f2c06280c301160f2404c82590036029419180f500fa00bc0dd8021034e000c17e8705001a00f40e880c7013a02f40138015053e025a001c02101460ff405f80a1027a096400d84d1013602ac03b80ed095e114c21f8087001e11d4250849508ce11ac03180b708fe034c03780e7025608f4012400181860f2c19183c90002001402f80930006062c03980d08007030c1e58323000a04040268155027e017c1ac81230006022c1e484e5095e096413d400581860f24002828501820342002c0050796030c19180010006022c20583c90026024c0c584e509d2037c029821b0082004425e870501120e5400c84af04b2046431480610c55006602d8319003219ca008c0930316139425c845d09c6127c239800302620144271849f09ca000c257801f0032173c33384c905de004200cc3190819004e00280c3003212f43828013005e038a009c0c3003212f40dd870505fa00141ac83cb0646) (ReplayFast.packedGroup 3 0xf2404c825907960c8c17e81c5010a025c120801500fe00ea002c13f04b2134405480af08a6120426684950122033400e40038186022c1e480010132096400d80a509a20f2c19180a1018a04f4001836b00e2014c04f8093012a02b4010804101920c642298455037a069c25b84670902053423f8193000e017406a804b08ca0152001c0c307960c8c00080a1027a031404583c90132096400d80a500f6028c05f83fd00060a140068095015a002c229843f08ea12dc233846b00ae001c0028009018202541e48099014a13441e58323013606c401b809e801b0a141e580c50792026405280c30646022c07a807d005e)) (q (ReplayFast.packedGroup 1 0x13401a810100be0084091809f01260e5403d80a3017e025409f8007013602a4057800501ee157425684cd0051001e061810100f6017c01a80450116) (ReplayFast.packedGroup 0 0x4783c7023e030c1e5832301160f2400084d1014a026400d82590006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223214 : (runProg 5 (evenMask 217) (s2223214,get4 s2223214 0) p2223214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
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
  intro h64 h96 h120 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2223214 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1794,(R u57 Z3124 57),(R Z4096 u96 96)⟩,⟨Z529,(R Z2221 u123 123),Z3593,(R Z4162 u120 120)⟩,⟨Z1001,Z2416,Z3915,Z1001⟩,⟨Z1393,Z2755,Z4026,Z1393⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1866,(R u64 Z3272 64),Z4112⟩,⟨(R u6 Z635 6),Z2257,Z3718,(R u6 Z635 6)⟩,⟨(R u70 Z1103 70),Z2554,Z3947,(R u70 Z1103 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2843,(R Z4044 u120 120),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1994 71),Z3328,(R Z4128 u120 120)⟩,⟨(R u71 Z726 71),(R (R Z2325 u105 105) u125 125),Z3784,(R u71 Z726 71)⟩,⟨(R u57 Z1226 57),Z2648,Z3973,(R u57 Z1226 57)⟩,⟨Z1539,(R u122 (R u121 Z2974 121) 122),Z4063,Z1539⟩⟩,⟨⟨Z437,Z2130,Z3508,Z4144⟩,⟨Z845,Z2359,Z3854,Z845⟩,⟨(R Z1373 u123 123),Z2682,(R Z4007 u120 120),(R Z1373 u123 123)⟩,⟨Z1693,Z3052,Z4079,Z1693⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1803,(R (R Z3208 u125 125) u128 128),(R Z4100 u96 96)⟩,⟨Z577,Z2225,Z3620,Z4166⟩,⟨Z1019,Z2424,Z3920,Z1019⟩,⟨Z1411,Z2765,Z4030,Z1411⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1890,(R u64 Z3278 64),Z4116⟩,⟨(R u70 Z661 70),Z2267,Z3733,(R u70 Z661 70)⟩,⟨(R u7 Z1129 7),(R Z2565 u58 58),(R Z3954 u96 96),(R u7 Z1129 7)⟩,⟨Z1485,Z2850,Z4049,Z1485⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z2002 71),Z3339,Z4132⟩,⟨(R u71 Z732 71),Z2330,Z3801,(R u71 Z732 71)⟩,⟨Z1269,Z2652,Z3977,Z1269⟩,⟨Z1575,(R u122 (R u121 Z2978 121) 122),Z4067,Z1575⟩⟩,⟨⟨Z480,(R Z2141 u58 58),Z3564,Z4148⟩,⟨Z895,Z2383,Z3862,Z895⟩,⟨Z1377,(R Z2694 u120 120),Z4011,Z1377⟩,⟨Z1707,(R u122 Z3093 122),Z4084,Z1707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1833,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4104⟩,⟨Z596,Z2234,Z3656,Z596⟩,⟨Z1045,(R Z2482 u128 128),Z3927,Z1045⟩,⟨Z1428,(R Z2800 u120 120),(R Z4035 u96 96),Z1428⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u6 Z1915 6),(R u64 Z3282 64),Z4120⟩,⟨(R u70 Z674 70),Z2278,Z3749,(R u70 Z674 70)⟩,⟨(R u71 Z1153 71),Z2618,Z3960,(R u71 Z1153 71)⟩,⟨Z1493,(R u57 Z2920 57),Z4053,Z1493⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2042,Z3373,(R Z4136 u120 120)⟩,⟨(R Z786 u96 96),Z2336,Z3823,(R Z786 u96 96)⟩,⟨Z1344,Z2659,(R Z3989 u96 96),Z1344⟩,⟨(R Z1581 u96 96),(R u57 Z3002 57),Z4071,(R Z1581 u96 96)⟩⟩,⟨⟨Z493,Z2191,Z3570,Z4153⟩,⟨Z916,Z2394,Z3874,Z916⟩,⟨Z1381,Z2730,Z4017,Z1381⟩,⟨Z1754,(R u57 Z3110 57),Z4088,Z1754⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1849,(R u64 Z3266 64),Z4108⟩,⟨Z622,Z2243,Z3710,Z622⟩,⟨(R u6 Z1067 6),(R u57 Z2490 57),Z3933,(R u6 Z1067 6)⟩,⟨Z1462,Z2811,Z4039,Z1462⟩⟩,⟨⟨Z187,(R u70 Z1951 70),Z3318,Z4124⟩,⟨(R u7 Z704 7),Z2299,Z3776,(R u7 Z704 7)⟩,⟨(R (R Z1213 u96 96) u120 120),(R Z2643 u113 113),Z3967,(R (R Z1213 u96 96) u120 120)⟩,⟨Z1517,(R u57 Z2926 57),Z4058,Z1517⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z2070 57),Z3384,Z4140⟩,⟨(R u1 Z809 1),Z2346,Z3837,(R u1 Z809 1)⟩,⟨Z1353,Z2663,Z3997,Z1353⟩,⟨Z1640,(R u57 Z3012 57),Z4075,Z1640⟩⟩,⟨⟨Z516,Z2214,Z3577,(R Z4158 u120 120)⟩,⟨Z942,Z2411,Z3907,Z942⟩,⟨Z1388,(R (R Z2751 u113 113) u125 125),Z4021,Z1388⟩,⟨Z1778,(R u57 Z3117 57),(R Z4092 u96 96),Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1795,Z3158,(R Z4097 u96 96)⟩,⟨Z550,(R (R Z2222 u105 105) u123 123),Z3610,(R Z4163 u120 120)⟩,⟨Z1002,Z2418,Z3916,Z1002⟩,⟨Z1405,Z2758,Z4027,Z1405⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1869,(R u64 Z3273 64),Z4113⟩,⟨(R u6 Z650 6),Z2259,Z3721,(R u6 Z650 6)⟩,⟨Z1105,Z2557,Z3950,Z1105⟩,⟨(R (R Z1480 u89 89) u125 125),Z2846,Z4045,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u71 Z1997 71),Z3331,Z4129⟩,⟨(R u71 Z727 71),(R (R Z2327 u105 105) u125 125),Z3786,(R u71 Z727 71)⟩,⟨(R u57 Z1229 57),Z2649,Z3974,(R u57 Z1229 57)⟩,⟨Z1540,(R u122 (R u121 Z2975 121) 122),(R Z4064 u96 96),Z1540⟩⟩,⟨⟨Z440,Z2132,Z3512,Z4145⟩,⟨Z854,Z2363,Z3858,Z854⟩,⟨(R (R Z1374 u89 89) u123 123),Z2683,(R Z4008 u120 120),(R (R Z1374 u89 89) u123 123)⟩,⟨Z1695,(R u64 Z3071 64),Z4080,Z1695⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1820,Z3211,(R Z4101 u96 96)⟩,⟨Z578,Z2226,Z3627,Z4167⟩,⟨Z1022,Z2425,Z3924,Z1022⟩,⟨Z1417,Z2766,Z4031,Z1417⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1892,(R u64 Z3279 64),Z4117⟩,⟨(R u70 Z667 70),Z2268,Z3735,(R u70 Z667 70)⟩,⟨(R u7 Z1130 7),(R Z2567 u58 58),Z3956,(R u7 Z1130 7)⟩,⟨Z1488,(R Z2855 u120 120),(R Z4050 u96 96),Z1488⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u71 Z2003 71),Z3341,Z4133⟩,⟨Z735,Z2332,Z3803,Z735⟩,⟨(R Z1291 u58 58),Z2653,Z3983,(R Z1291 u58 58)⟩,⟨Z1576,(R u122 (R u121 Z2979 121) 122),Z4068,Z1576⟩⟩,⟨⟨Z484,Z2170,Z3566,(R Z4149 u120 120)⟩,⟨Z898,Z2387,Z3866,Z898⟩,⟨Z1378,Z2700,Z4012,Z1378⟩,⟨Z1710,(R u122 Z3094 122),Z4085,Z1710⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1842,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4105⟩,⟨Z599,Z2237,Z3658,Z599⟩,⟨Z1048,(R Z2484 u128 128),Z3928,Z1048⟩,⟨Z1450,(R Z2801 u120 120),Z4036,Z1450⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1941 70),(R u64 Z3283 64),Z4121⟩,⟨(R u70 Z679 70),Z2280,Z3757,(R u70 Z679 70)⟩,⟨(R u71 Z1155 71),Z2639,Z3963,(R u71 Z1155 71)⟩,⟨Z1494,(R u57 Z2921 57),Z4054,Z1494⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2048,Z3375,Z4137⟩,⟨(R u1 Z795 1),Z2340,Z3830,(R u1 Z795 1)⟩,⟨Z1345,Z2660,(R Z3990 u96 96),Z1345⟩,⟨(R Z1585 u96 96),(R u57 Z3003 57),Z4072,(R Z1585 u96 96)⟩⟩,⟨⟨Z503,Z2193,Z3572,(R Z4154 u120 120)⟩,⟨Z933,Z2395,Z3875,Z933⟩,⟨Z1382,Z2742,Z4018,Z1382⟩,⟨Z1760,(R u57 Z3111 57),Z4089,Z1760⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1850,(R u64 Z3268 64),(R Z4109 u120 120)⟩,⟨Z625,Z2254,Z3712,Z625⟩,⟨(R u6 Z1076 6),(R u57 Z2493 57),Z3934,(R u6 Z1076 6)⟩,⟨Z1468,Z2812,Z4041,Z1468⟩⟩,⟨⟨Z188,Z1958,Z3319,Z4125⟩,⟨(R u71 Z714 71),Z2302,Z3778,(R u71 Z714 71)⟩,⟨(R (R Z1214 u96 96) u120 120),(R (R Z2644 u113 113) u123 123),Z3968,(R (R Z1214 u96 96) u120 120)⟩,⟨Z1534,(R u57 Z2927 57),(R Z4059 u120 120),Z1534⟩⟩,⟨⟨Z425,(R u57 Z2076 57),Z3386,Z4141⟩,⟨(R u1 Z811 1),Z2353,Z3839,(R u1 Z811 1)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2664,Z3999,(R (R Z1370 u89 89) u123 123)⟩,⟨(R u1 Z1659 1),(R u57 Z3013 57),Z4076,(R u1 Z1659 1)⟩⟩,⟨⟨Z522,(R (R Z2217 u105 105) u123 123),Z3578,Z4159⟩,⟨Z951,Z2413,Z3910,Z951⟩,⟨Z1389,(R (R Z2752 u113 113) u125 125),Z4022,Z1389⟩,⟨Z1780,(R u57 Z3118 57),(R Z4093 u96 96),Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1798,(R u64 Z3172 64),(R (R Z4098 u96 96) u120 120)⟩,⟨Z551,Z2223,Z3613,(R Z4164 u120 120)⟩,⟨Z1004,Z2420,Z3918,Z1004⟩,⟨Z1409,Z2762,(R Z4028 u120 120),Z1409⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1881,(R u64 Z3275 64),Z4114⟩,⟨(R u6 Z651 6),Z2261,Z3722,(R u6 Z651 6)⟩,⟨Z1110,(R Z2562 u58 58),Z3951,Z1110⟩,⟨Z1481,Z2847,Z4046,Z1481⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1999 71),Z3335,Z4130⟩,⟨(R u71 Z729 71),(R (R Z2328 u105 105) u125 125),Z3789,(R u71 Z729 71)⟩,⟨(R u57 Z1231 57),Z2650,Z3975,(R u57 Z1231 57)⟩,⟨Z1558,(R u122 (R u121 Z2976 121) 122),Z4065,Z1558⟩⟩,⟨⟨Z472,(R Z2138 u58 58),Z3517,Z4146⟩,⟨Z860,Z2365,Z3859,Z860⟩,⟨Z1375,Z2689,Z4009,Z1375⟩,⟨Z1701,(R Z3076 u58 58),Z4081,Z1701⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1823,(R u64 Z3219 64),Z4102⟩,⟨Z580,Z2227,Z3652,Z580⟩,⟨(R Z1027 u5 5),Z2427,Z3925,(R Z1027 u5 5)⟩,⟨Z1421,Z2787,Z4032,Z1421⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1895,(R u64 Z3280 64),Z4118⟩,⟨(R u70 Z668 70),Z2269,Z3737,(R u70 Z668 70)⟩,⟨(R u71 Z1150 71),Z2615,Z3958,(R u71 Z1150 71)⟩,⟨Z1490,Z2862,Z4051,Z1490⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u71 Z2004 71),Z3352,Z4134⟩,⟨Z739,Z2334,Z3805,Z739⟩,⟨(R Z1292 u58 58),Z2654,Z3986,(R Z1292 u58 58)⟩,⟨Z1578,(R u57 Z3000 57),Z4069,Z1578⟩⟩,⟨⟨Z486,Z2175,Z3568,Z4150⟩,⟨Z907,Z2389,Z3868,Z907⟩,⟨Z1379,Z2721,Z4013,Z1379⟩,⟨Z1744,(R (R Z3103 u123 123) u128 128),(R Z4086 u120 120),Z1744⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1846,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4106⟩,⟨Z612,Z2238,Z3707,Z612⟩,⟨(R u6 Z1063 6),(R Z2485 u128 128),(R Z3931 u120 120),(R u6 Z1063 6)⟩,⟨Z1451,Z2806,Z4037,Z1451⟩⟩,⟨⟨Z161,(R u70 Z1944 70),(R u64 Z3284 64),Z4122⟩,⟨(R u7 Z697 7),Z2285,Z3763,(R u7 Z697 7)⟩,⟨(R u71 Z1156 71),(R (R Z2641 u113 113) u123 123),Z3964,(R u71 Z1156 71)⟩,⟨Z1496,(R u57 Z2922 57),Z4056,Z1496⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2060 u120 120),Z3380,Z4138⟩,⟨(R u1 Z798 1),Z2341,Z3833,(R u1 Z798 1)⟩,⟨Z1346,Z2661,Z3991,Z1346⟩,⟨(R u64 Z1596 64),(R u57 Z3010 57),(R Z4073 u120 120),(R u64 Z1596 64)⟩⟩,⟨⟨Z506,Z2194,Z3574,Z4155⟩,⟨Z937,Z2406,Z3876,Z937⟩,⟨Z1386,(R (R Z2747 u113 113) u125 125),(R Z4019 u96 96),Z1386⟩,⟨Z1763,(R u57 Z3112 57),(R Z4090 u96 96),Z1763⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1852,(R u64 Z3269 64),Z4110⟩,⟨(R Z627 u69 69),Z2255,Z3713,(R Z627 u69 69)⟩,⟨(R u70 Z1095 70),(R u57 Z2499 57),Z3935,(R u70 Z1095 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2813,Z4042,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1977 7),Z3320,Z4126⟩,⟨(R u71 Z720 71),(R (R Z2323 u105 105) u125 125),Z3780,(R u71 Z720 71)⟩,⟨(R u57 Z1220 57),(R (R Z2646 u113 113) u123 123),(R Z3971 u120 120),(R u57 Z1220 57)⟩,⟨Z1535,(R (R u57 Z2929 57) u58 58),Z4060,Z1535⟩⟩,⟨⟨Z431,(R u57 Z2081 57),Z3390,Z4142⟩,⟨(R u65 Z830 65),Z2357,Z3840,(R u65 Z830 65)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2665,Z4000,(R (R Z1371 u89 89) u123 123)⟩,⟨Z1661,(R u57 Z3014 57),(R Z4077 u96 96),Z1661⟩⟩,⟨⟨Z526,(R (R Z2219 u105 105) u123 123),Z3579,Z4160⟩,⟨Z973,Z2414,(R Z3913 u96 96),Z973⟩,⟨Z1390,Z2753,Z4023,Z1390⟩,⟨Z1786,(R u57 Z3122 57),(R Z4094 u96 96),Z1786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1799,(R Z3183 u58 58),(R Z4099 u96 96)⟩,⟨Z552,Z2224,Z3615,Z4165⟩,⟨Z1013,Z2422,Z3919,Z1013⟩,⟨Z1410,Z2764,Z4029,Z1410⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1886,(R u64 Z3277 64),Z4115⟩,⟨(R u6 Z653 6),Z2266,Z3724,(R u6 Z653 6)⟩,⟨(R u7 Z1127 7),(R Z2563 u58 58),(R Z3953 u96 96),(R u7 Z1127 7)⟩,⟨Z1482,Z2849,Z4048,Z1482⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z2000 71),Z3337,Z4131⟩,⟨(R u71 Z730 71),Z2329,Z3791,(R u71 Z730 71)⟩,⟨(R u57 Z1234 57),Z2651,Z3976,(R u57 Z1234 57)⟩,⟨Z1573,(R u122 (R u121 Z2977 121) 122),Z4066,Z1573⟩⟩,⟨⟨Z474,(R Z2140 u58 58),Z3563,Z4147⟩,⟨Z863,Z2382,Z3861,Z863⟩,⟨Z1376,Z2693,Z4010,Z1376⟩,⟨Z1704,(R u122 Z3092 122),Z4083,Z1704⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1824,Z3257,Z4103⟩,⟨Z590,Z2232,Z3653,Z590⟩,⟨Z1039,Z2435,Z3926,Z1039⟩,⟨(R Z1427 u96 96),Z2788,Z4034,(R Z1427 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1900 u69 69),(R u64 Z3281 64),(R Z4119 u120 120)⟩,⟨(R u70 Z670 70),Z2276,Z3739,(R u70 Z670 70)⟩,⟨(R u71 Z1152 71),Z2616,Z3959,(R u71 Z1152 71)⟩,⟨Z1492,(R u57 Z2919 57),Z4052,Z1492⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2028,Z3372,Z4135⟩,⟨Z772,Z2335,Z3806,Z772⟩,⟨(R Z1293 u58 58),Z2658,Z3987,(R Z1293 u58 58)⟩,⟨Z1579,(R u57 Z3001 57),Z4070,Z1579⟩⟩,⟨⟨Z490,Z2177,Z3569,Z4151⟩,⟨Z913,Z2393,Z3873,Z913⟩,⟨Z1380,Z2722,Z4016,Z1380⟩,⟨Z1746,(R u57 Z3106 57),Z4087,Z1746⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1847,(R (R Z3263 u123 123) u125 125),Z4107⟩,⟨Z616,Z2239,Z3708,Z616⟩,⟨(R u6 Z1065 6),(R Z2486 u128 128),(R Z3932 u120 120),(R u6 Z1065 6)⟩,⟨Z1457,Z2807,Z4038,Z1457⟩⟩,⟨⟨Z163,(R u70 Z1946 70),Z3317,Z4123⟩,⟨(R u7 Z703 7),Z2297,Z3775,(R u7 Z703 7)⟩,⟨Z1181,(R (R Z2642 u113 113) u123 123),Z3966,Z1181⟩,⟨Z1516,(R u57 Z2923 57),Z4057,Z1516⟩⟩,⟨⟨(R u1 Z382 1),(R u57 Z2067 57),Z3382,Z4139⟩,⟨(R u1 Z806 1),Z2342,Z3835,(R u1 Z806 1)⟩,⟨Z1348,Z2662,Z3995,Z1348⟩,⟨Z1608,(R u57 Z3011 57),Z4074,Z1608⟩⟩,⟨⟨Z510,Z2195,Z3575,Z4156⟩,⟨Z939,Z2409,Z3881,Z939⟩,⟨Z1387,(R (R Z2748 u113 113) u125 125),Z4020,Z1387⟩,⟨Z1775,(R u57 Z3116 57),(R Z4091 u96 96),Z1775⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1860,(R u64 Z3271 64),Z4111⟩,⟨(R Z628 u69 69),Z2256,Z3716,(R Z628 u69 69)⟩,⟨(R u70 Z1102 70),(R u57 Z2502 57),Z3936,(R u70 Z1102 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2818,Z4043,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1978 7),Z3321,Z4127⟩,⟨(R u71 Z723 71),(R Z2324 u105 105),Z3783,(R u71 Z723 71)⟩,⟨(R u57 Z1223 57),Z2647,(R Z3972 u120 120),(R u57 Z1223 57)⟩,⟨Z1537,(R u122 (R u121 Z2973 121) 122),Z4061,Z1537⟩⟩,⟨⟨Z434,Z2128,Z3437,(R Z4143 u120 120)⟩,⟨(R (R Z840 u89 89) u113 113),Z2358,Z3841,(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2681,Z4003,(R (R Z1372 u89 89) u123 123)⟩,⟨(R u65 Z1679 65),(R u57 Z3015 57),Z4078,(R u65 Z1679 65)⟩⟩,⟨⟨Z527,(R (R Z2220 u105 105) u123 123),Z3589,Z4161⟩,⟨Z977,Z2415,(R Z3914 u96 96),Z977⟩,⟨Z1391,Z2754,Z4025,Z1391⟩,⟨Z1789,(R u57 Z3123 57),(R Z4095 u96 96),Z1789⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2223214 ok2223214)
