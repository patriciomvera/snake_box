import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2361620 : Store4 := (node (node (node (node (node (lf 286739) (lf 66524816023605) (lf 1933476) (lf 14630838362)) (node (lf 10403094675) (lf 96111964126363120197550110) (lf 8255266907) (lf 868406)) (node (lf 6375612447) (lf 7449747535) (lf 3211553) (lf 6375612447)) (node (lf 3288703013) (lf 68725987057755) (lf 3473761) (lf 3288703013))) (node (node (lf 73735) (lf 1548349) (lf 68726792478797) (lf 12886089792)) (node (lf 47832447000599) (lf 5033746499) (lf 69827243532351) (lf 12885606464)) (node (lf 87046201075363972919820304) (lf 62128917192777) (lf 3375413) (lf 87046201075363972919820304)) (node (lf 7449485359) (lf 15101305037) (lf 3375481) (lf 7449485359))) (node (node (lf 1679533) (lf 95509714830349899919622172) (lf 16040706222) (lf 1032209)) (node (lf 1269787) (lf 57730333810761) (lf 3416479) (lf 14630469718)) (node (lf 93469629776035) (lf 12617969311018801217558) (lf 3375425) (lf 93469629776035)) (node (lf 864788446912544912) (lf 52232909938719) (lf 3359103) (lf 864788446912544912))) (node (node (lf 1187857) (lf 139100905971869) (lf 13651140117477859147826) (lf 105565196386356)) (node (lf 4093911069) (lf 5436448837) (lf 3293455) (lf 138553498501216)) (node (lf 11879637129) (lf 1794139) (lf 3440973) (lf 11879637129)) (node (lf 101167217803412) (lf 12986944728738600517664) (lf 14630469637) (lf 101167217803412)))) (node (node (node (lf 1597575) (lf 106115288703129) (lf 66528037642313) (lf 983047)) (node (lf 10182728842672787832836) (lf 105565935485086) (lf 68726792364093) (lf 1032246)) (node (lf 6375858207) (lf 100949364644900102929465414) (lf 3178789) (lf 6375858207)) (node (lf 7315234853) (lf 68725987057741) (lf 3391851) (lf 7315234853))) (node (node (lf 1122439) (lf 68723570860077) (lf 16980484301) (lf 1187926)) (node (lf 86871553228934) (lf 13624729795) (lf 1720444884831944766) (lf 12885819456)) (node (lf 123708011454621) (lf 5839151123) (lf 3424567) (lf 123708011454621)) (node (lf 7449468967) (lf 139103322218653) (lf 3473785) (lf 7449468967))) (node (node (lf 647199) (lf 139101174472891) (lf 13577312605488510795824) (lf 102264782405656)) (node (lf 10404368998033204142098) (lf 99135754527527676485861384) (lf 3383707) (lf 983126)) (node (lf 12148056227) (lf 53332287348809) (lf 3522881) (lf 12148056227)) (node (lf 3691405347) (lf 69825364418591) (lf 3473791) (lf 3691405347))) (node (node (lf 663569) (lf 35738356244511) (lf 1693419988130267224) (lf 123157382692916)) (node (lf 10805813403) (lf 7315628109) (lf 3178773) (lf 16912449642)) (node (lf 1400875) (lf 52232909840411) (lf 3424599) (lf 1400875)) (node (lf 11437260579666835947542) (lf 141302345490653) (lf 983045) (lf 11437260579666835947542)))) (node (node (node (lf 73733) (lf 1531963) (lf 109411845445267746617638954) (lf 10201735192)) (node (lf 10537345173) (lf 11806208975238779568160) (lf 141304224653533) (lf 119859250413626)) (node (lf 12819095703) (lf 13893198023) (lf 3227943) (lf 12819095703)) (node (lf 15906218155) (lf 15101305051) (lf 3375473) (lf 15906218155))) (node (node (lf 9739988966106397196292) (lf 68723839311925) (lf 69826572574827) (lf 868369)) (node (lf 31338296188951) (lf 1614019) (lf 17249042624) (lf 704584)) (node (lf 2617548835) (lf 14765719700) (lf 3522875) (lf 2617548835)) (node (lf 1450033) (lf 53332690034775) (lf 3219847) (lf 1450033))) (node (node (lf 1695889) (lf 139100906021037) (lf 958563) (lf 123155503644696)) (node (lf 102815008776339) (lf 58829979607107) (lf 3244301) (lf 14630600794)) (node (lf 12148121765) (lf 48934106505241) (lf 3342661) (lf 12148121765)) (node (lf 93091568025198314593337380) (lf 122610177917086) (lf 1187845) (lf 93091568025198314593337380))) (node (node (lf 1712273) (lf 69823350956087) (lf 1693419987324829752) (lf 138550545711156)) (node (lf 12684861589) (lf 14832738507) (lf 3227927) (lf 1032304)) (node (lf 10994520702001000833058) (lf 104576584825607806998102042) (lf 3195229) (lf 10994520702001000833058)) (node (lf 1515577) (lf 8302034753247350751392) (lf 10200743943) (lf 1515577)))) (node (node (node (lf 1122437) (lf 104466222637226) (lf 1941613) (lf 1187894)) (node (lf 1237015) (lf 9445602264933595545760) (lf 140754468831420) (lf 12483231802)) (node (lf 53330676293663) (lf 16040845519) (lf 3309867) (lf 53330676293663)) (node (lf 15906349229) (lf 16980353243) (lf 3482023) (lf 15906349229))) (node (node (lf 1417361) (lf 68723570810909) (lf 69826572574767) (lf 983057)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 3195139) (lf 917576)) (node (lf 3422871587) (lf 47834326425623) (lf 3162431) (lf 3422871587)) (node (lf 11215908654132681342992) (lf 69825498701903) (lf 3441021) (lf 11215908654132681342992))) (node (node (lf 1433759) (lf 139101174472885) (lf 1007699) (lf 138548666662936)) (node (lf 1286173) (lf 113263389532354) (lf 3162383) (lf 14630764634)) (node (lf 1368103) (lf 66526963769369) (lf 3490121) (lf 1368103)) (node (lf 93091568025198314593222676) (lf 53332690051105) (lf 442373) (lf 93091568025198314593222676))) (node (node (lf 3422724115) (lf 69823216705583) (lf 8389615675) (lf 589878)) (node (lf 1302559) (lf 15906611405) (lf 3162395) (lf 1302559)) (node (lf 95669055742114) (lf 120960977551514) (lf 3342687) (lf 95669055742114)) (node (lf 35737953558553) (lf 7181459523) (lf 12885426183) (lf 35737953558553))))) (node (node (node (node (lf 9518817198302440767492) (lf 66524279119897) (lf 1605796) (lf 15033171975)) (node (lf 84672462880915) (lf 96114251522628260181950494) (lf 8255266875) (lf 917558)) (node (lf 4228112411) (lf 6375989323) (lf 3244321) (lf 4228112411)) (node (lf 4094042157) (lf 53332555816989) (lf 3490145) (lf 4094042157))) (node (node (lf 188423) (lf 35738222026805) (lf 68726792478765) (lf 589841)) (node (lf 47832446984211) (lf 6644359235) (lf 69826438225983) (lf 119859653066816)) (node (lf 106113677910169) (lf 114912791199888) (lf 3391797) (lf 106113677910169)) (node (lf 3154468903) (lf 16980386013) (lf 3408249) (lf 3154468903))) (node (node (lf 918828892453732484) (lf 106115557187765) (lf 62129856946281) (lf 1187966)) (node (lf 50031738724379) (lf 99135754527527676485877828) (lf 3449251) (lf 15033172054)) (node (lf 1351717) (lf 12617996333166656798742) (lf 3408193) (lf 1351717)) (node (lf 3691421747) (lf 69825364451407) (lf 3383707) (lf 3691421747))) (node (node (lf 139273) (lf 7084401006900703232156) (lf 8389599349) (lf 12080185396)) (node (lf 6241394717) (lf 6241787981) (lf 3326223) (lf 15033417824)) (node (lf 101166882275492) (lf 52233044189259) (lf 3359055) (lf 101166882275492)) (node (lf 103366241058964) (lf 12986944728738600452128) (lf 14630821978) (lf 103366241058964)))) (node (node (node (lf 1597587) (lf 12416622745) (lf 61030211084363) (lf 16912449543)) (node (lf 10268876947) (lf 105015844126878) (lf 14020088513050675347548) (lf 105565599039546)) (node (lf 10805829787) (lf 14027448523) (lf 3227941) (lf 10805829787)) (node (lf 11879686315) (lf 68725987057693) (lf 3457387) (lf 11879686315))) (node (node (lf 1237127) (lf 68723570860061) (lf 16980484269) (lf 14630920282)) (node (lf 1253401) (lf 111063963566275) (lf 1720444884026638398) (lf 12885884992)) (node (lf 123708011454617) (lf 6107586627) (lf 3506487) (lf 123708011454617)) (node (lf 7449600047) (lf 16980353229) (lf 3506553) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 103916399665325) (lf 13577312605488242360368) (lf 10201137176)) (node (lf 102814874558611) (lf 1663051) (lf 3211529) (lf 16912449622)) (node (lf 1351843) (lf 66526963769431) (lf 3547567) (lf 1351843)) (node (lf 3691405331) (lf 105784551419033653416149022) (lf 3506559) (lf 3691405331))) (node (node (lf 1187977) (lf 69823350956091) (lf 1693419988130267192) (lf 12080463924)) (node (lf 10537361557) (lf 100344827939109294114947140) (lf 3227925) (lf 1032298)) (node (lf 58827831877675) (lf 104576584825608357357961290) (lf 3490135) (lf 58827831877675)) (node (lf 11437233557518980268054) (lf 141302345490649) (lf 16912449541) (lf 11437233557518980268054)))) (node (node (node (lf 172037) (lf 94905178124558541550665770) (lf 109412288176133265261412394) (lf 12080021521)) (node (lf 12147957909) (lf 11806208975238511067168) (lf 141304224653501) (lf 123157785346106)) (node (lf 14966841503) (lf 14966972619) (lf 3309863) (lf 14966841503)) (node (lf 15906250925) (lf 123709890977997) (lf 3408241) (lf 15906250925))) (node (node (lf 684626317392527492) (lf 68723839311917) (lf 62129856929871) (lf 1187946)) (node (lf 84628054252200188107210772) (lf 1679557) (lf 17248813248) (lf 14630469704)) (node (lf 2885984291) (lf 14497120404) (lf 3178813) (lf 2885984291)) (node (lf 62125695688749) (lf 69825498701915) (lf 3375485) (lf 62125695688749))) (node (node (lf 1302663) (lf 139100906021021) (lf 958547) (lf 10201415704)) (node (lf 120409073901723) (lf 12175256455500821782594) (lf 3260685) (lf 14630649946)) (node (lf 1417381) (lf 66526426882073) (lf 3211591) (lf 1417381)) (node (lf 93091568025198314593337364) (lf 1843297) (lf 10200743941) (lf 93091568025198314593337364))) (node (node (lf 1204243) (lf 69823350956079) (lf 8523849851) (lf 12080627764)) (node (lf 14832345237) (lf 15906480331) (lf 3375385) (lf 16912449656)) (node (lf 10994736874783114616866) (lf 122610379350171) (lf 3277149) (lf 10994736874783114616866)) (node (lf 35737953558581) (lf 9445746397716005126304) (lf 12080021511) (lf 35737953558581)))) (node (node (node (lf 1220741) (lf 104466222637210) (lf 68727060930667) (lf 12482723857)) (node (lf 17044108140563) (lf 9445602263833815416992) (lf 140754468700348) (lf 138550948364346)) (node (lf 53330676293661) (lf 62127843434569) (lf 3178801) (lf 53330676293661)) (node (lf 3288719403) (lf 14832853149) (lf 3506545) (lf 3288719403))) (node (node (lf 1679505) (lf 95507501207548606221221916) (lf 69826438324303) (lf 1187960)) (node (lf 7969822190145161576596) (lf 12027628456416746422278) (lf 3219847) (lf 983112)) (node (lf 6644097059) (lf 52232641372183) (lf 3277119) (lf 6644097059)) (node (lf 11216124835161333661712) (lf 69825498701855) (lf 3473789) (lf 11216124835161333661712))) (node (node (lf 1695903) (lf 139101174472877) (lf 1007667) (lf 10201579544)) (node (lf 2214830107) (lf 5436448843) (lf 3211535) (lf 15033253984)) (node (lf 1324083581831888902) (lf 66526426767385) (lf 3162443) (lf 1324083581831888902)) (node (lf 103915996881045) (lf 53332690018337) (lf 12885426181) (lf 103915996881045))) (node (node (lf 5570256915) (lf 69823216705567) (lf 8523833451) (lf 704566)) (node (lf 2214846491) (lf 8707854109071898132676) (lf 3195163) (lf 2214846491)) (node (lf 1417261) (lf 122060489179290) (lf 3375457) (lf 1417261)) (node (lf 66524816023607) (lf 7181459491) (lf 589831) (lf 66524816023607))))) (node (node (node (node (lf 1204359) (lf 66524816023577) (lf 15839297700) (lf 868359)) (node (lf 1220629) (lf 106115691405487) (lf 8255135803) (lf 983094)) (node (lf 4228112407) (lf 7449731143) (lf 3277089) (lf 4228112407)) (node (lf 7315267629) (lf 68725718605901) (lf 3514795) (lf 7315267629))) (node (node (lf 319495) (lf 68723839311931) (lf 68727060930637) (lf 1187912)) (node (lf 47832447049751) (lf 6644392003) (lf 1720444884832075870) (lf 123158187999296)) (node (lf 123708011454623) (lf 6107619411) (lf 3424565) (lf 123708011454623)) (node (lf 4228243499) (lf 15101304989) (lf 3424633) (lf 4228243499))) (node (node (lf 253959) (lf 106115557187757) (lf 13577312605488510992464) (lf 98966247473176)) (node (lf 50031738707987) (lf 99135754527523827993837576) (lf 3514795) (lf 868438)) (node (lf 1315075282931302404) (lf 12617996332616565440534) (lf 3440961) (lf 1315075282931302404)) (node (lf 3959857203) (lf 69825364451359) (lf 3408255) (lf 3959857203))) (node (node (lf 270353) (lf 1564735) (lf 8121131061) (lf 12080300084)) (node (lf 6241361941) (lf 7315529805) (lf 3391763) (lf 917610)) (node (lf 96768164659336) (lf 51133398278171) (lf 3490127) (lf 96768164659336)) (node (lf 34638441930775) (lf 12986944728738332016672) (lf 868357) (lf 34638441930775)))) (node (node (node (lf 1597603) (lf 12953526425) (lf 109412288176133265261609034) (lf 1032199)) (node (lf 10537312403) (lf 1581121) (lf 14020088513050675347516) (lf 12482838586)) (node (lf 12819095707) (lf 14966989007) (lf 3309861) (lf 12819095707)) (node (lf 11611234469) (lf 12839366271999406604316) (lf 3285391) (lf 11611234469))) (node (node (lf 1368199) (lf 35738221977645) (lf 138554371571884) (lf 15033171985)) (node (lf 48929945346069) (lf 1613893) (lf 141304224555201) (lf 138551351017536)) (node (lf 7084274890716363292816) (lf 14832672917) (lf 3522871) (lf 7084274890716363292816)) (node (lf 12819226791) (lf 16980353181) (lf 3539321) (lf 12819226791))) (node (node (lf 1302673) (lf 103916399665309) (lf 13577312604388730732592) (lf 10201251864)) (node (lf 120407060603027) (lf 58829979623499) (lf 3178765) (lf 1032278)) (node (lf 11611185315) (lf 53332287348761) (lf 3195205) (lf 11611185315)) (node (lf 1482805) (lf 123710025195727) (lf 3539327) (lf 1482805))) (node (node (lf 1319057) (lf 35738356211759) (lf 1693419988130136120) (lf 12080513076)) (node (lf 12684861595) (lf 14027432139) (lf 3277077) (lf 983152)) (node (lf 58827831894059) (lf 104576584825608357357961242) (lf 3391835) (lf 58827831894059)) (node (lf 11437260579666835849238) (lf 141302345441489) (lf 1032197) (lf 11437260579666835849238)))) (node (node (node (lf 303109) (lf 94905178124558541550665754) (lf 109412288167125515646877738) (lf 12080783412)) (node (lf 12147990677) (lf 7121298999747529801888) (lf 141304224522429) (lf 12483117114)) (node (lf 1318945) (lf 16040714443) (lf 3195179) (lf 1318945)) (node (lf 12684992677) (lf 139103322218715) (lf 3441009) (lf 12684992677))) (node (node (lf 368669) (lf 68723839311901) (lf 62129856929839) (lf 917521)) (node (lf 84628054252196339615170568) (lf 1630279) (lf 3162371) (lf 15033172040)) (node (lf 6644080675) (lf 14765555860) (lf 3277117) (lf 6644080675)) (node (lf 62126769446959) (lf 69825498701911) (lf 3391869) (lf 62126769446959))) (node (node (lf 1433735) (lf 106115557138605) (lf 958515) (lf 10201464856)) (node (lf 120409073868947) (lf 12175328513094859710530) (lf 3293453) (lf 14630715482)) (node (lf 1482917) (lf 66526963769417) (lf 3375433) (lf 1482917)) (node (lf 93091568007182266614972436) (lf 53332690051161) (lf 12080021509) (lf 93091568007182266614972436))) (node (node (lf 1543675923) (lf 69823350956063) (lf 8389615723) (lf 12482723894)) (node (lf 14832607389) (lf 15906513101) (lf 3424537) (lf 1032312)) (node (lf 102815948431523) (lf 122060556427466) (lf 3342685) (lf 102815948431523)) (node (lf 31339772813337) (lf 9445746397715736690848) (lf 12080701492) (lf 31339772813337)))) (node (node (node (lf 1351813) (lf 103366643761306) (lf 62129722712141) (lf 12483436602)) (node (lf 30238650343447) (lf 1597507) (lf 139104060407996) (lf 12483280954)) (node (lf 53330676293657) (lf 53331750395977) (lf 3211569) (lf 53330676293657)) (node (lf 3288719399) (lf 139103053766861) (lf 3391859) (lf 3288719399))) (node (node (lf 1417373) (lf 95509714830349899919687724) (lf 69826438324271) (lf 16912449553)) (node (lf 7969822190145161576584) (lf 113263053914246) (lf 3227907) (lf 16912449608)) (node (lf 11476967587) (lf 12617996333166656897094) (lf 3309887) (lf 11476967587)) (node (lf 12953460911) (lf 52232909938767) (lf 3506557) (lf 12953460911))) (node (node (lf 1695919) (lf 139101174472861) (lf 811091) (lf 12080037940)) (node (lf 6241361947) (lf 6241755211) (lf 3244303) (lf 15033303136)) (node (lf 1368227) (lf 15101272217) (lf 3195211) (lf 1368227)) (node (lf 103366442524836) (lf 53332555800609) (lf 589829) (lf 103366442524836))) (node (node (lf 82814444134824463330082835) (lf 69823216672815) (lf 8523833435) (lf 14630469686)) (node (lf 2214846487) (lf 1695823) (lf 3244315) (lf 2214846487)) (node (lf 3288703019) (lf 1810525) (lf 3408225) (lf 3288703019)) (node (lf 66524279136281) (lf 15906414757) (lf 704519) (lf 66524279136281))))) (node (node (node (node (lf 1335431) (lf 12953526453) (lf 15973531814) (lf 917511)) (node (lf 29139004497941) (lf 106115691405471) (lf 2072701) (lf 16912449590)) (node (lf 6375596055) (lf 7449862223) (lf 3293473) (lf 6375596055)) (node (lf 4094009381) (lf 68725718605853) (lf 3359083) (lf 4094009381))) (node (node (lf 581639) (lf 68723570860085) (lf 68727060930605) (lf 704529)) (node (lf 84023517438318590189256710) (lf 13624713411) (lf 1720444884832075838) (lf 12885770304)) (node (lf 106113677893785) (lf 5839151171) (lf 3359031) (lf 106113677893785)) (node (lf 4228243495) (lf 139103322218701) (lf 3449251) (lf 4228243495))) (node (node (lf 385055) (lf 106115557187741) (lf 13577312605488510992432) (lf 10200989720)) (node (lf 10404224882845128286226) (lf 99135754527527676485877768) (lf 3547567) (lf 917590)) (node (lf 11611185315) (lf 1777753) (lf 3506497) (lf 11611185315)) (node (lf 3959873587) (lf 69825364418639) (lf 3441023) (lf 3959873587))) (node (node (lf 401425) (lf 35738356244535) (lf 8389566517) (lf 119858847760436)) (node (lf 6241624093) (lf 6241755205) (lf 3424531) (lf 983146)) (node (lf 101166882259080) (lf 51133398212635) (lf 3359063) (lf 101166882259080)) (node (lf 11437260579666835947558) (lf 12986944727638820388896) (lf 917509) (lf 11437260579666835947558)))) (node (node (node (lf 873787397950718084) (lf 105565532881048) (lf 109412288176133265261609002) (lf 10200743953)) (node (lf 12147925139) (lf 11806208975238779568176) (lf 14020088513050675216444) (lf 12482953274)) (node (lf 14966579355) (lf 16040730831) (lf 3162407) (lf 14966579355)) (node (lf 12684992683) (lf 12839492372788972978204) (lf 3342703) (lf 12684992683))) (node (node (lf 1630343) (lf 35738221977629) (lf 1957999) (lf 15033573472)) (node (lf 18143619768329) (lf 1459208065340948484) (lf 17249042656) (lf 12885934144)) (node (lf 1335331) (lf 14765719748) (lf 3391803) (lf 1335331)) (node (lf 16040583343) (lf 1826911) (lf 3187075) (lf 16040583343))) (node (node (lf 1433745) (lf 139100906021045) (lf 1007733) (lf 119856968712216)) (node (lf 120409073885339) (lf 58829979639883) (lf 3195149) (lf 123159932829786)) (node (lf 12148056227) (lf 66526426882121) (lf 3227973) (lf 12148056227)) (node (lf 93089501971846011145191444) (lf 123160269275294) (lf 57349) (lf 93089501971846011145191444))) (node (node (lf 1450129) (lf 35738356211743) (lf 13872496542763149099064) (lf 12080578612)) (node (lf 14832345243) (lf 13758980293) (lf 3293461) (lf 16912449648)) (node (lf 58827831861283) (lf 104576584816600607743361050) (lf 3440987) (lf 58827831861283)) (node (lf 11437260579116744491030) (lf 9445746397716005191888) (lf 1187847) (lf 11437260579116744491030)))) (node (node (node (lf 565253) (lf 94905178115550791936065562) (lf 109412288176132714901618730) (lf 442385)) (node (lf 6641530511650192507012) (lf 9445602264933595545776) (lf 140754468831452) (lf 12483166266)) (node (lf 53328528793625) (lf 14966972615) (lf 3244331) (lf 53328528793625)) (node (lf 15906218149) (lf 14832853197) (lf 3457393) (lf 15906218149))) (node (node (lf 9887797121271134814212) (lf 68723570810925) (lf 69826572574799) (lf 1187952)) (node (lf 84628054252200188107210760) (lf 47833655337027) (lf 3187075) (lf 868424)) (node (lf 2886000675) (lf 52232775720983) (lf 3309885) (lf 2886000675)) (node (lf 62126769446957) (lf 53332690001951) (lf 3416479) (lf 62126769446957))) (node (node (lf 1695879) (lf 106115557138589) (lf 1007715) (lf 10201530392)) (node (lf 837756402579759250) (lf 120410416439491) (lf 3326221) (lf 138553095848026)) (node (lf 12148121765) (lf 53332287234073) (lf 3457353) (lf 12148121765)) (node (lf 93091568025196665124454420) (lf 53332690051153) (lf 12080685108) (lf 93091568025196665124454420))) (node (node (lf 1812111379) (lf 69823216705591) (lf 8389615707) (lf 12885426230)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 3490073) (lf 16912466044)) (node (lf 102816082649251) (lf 122060556427418) (lf 3318163) (lf 102816082649251)) (node (lf 66524279136309) (lf 9445746396616225063072) (lf 442375) (lf 66524279136309)))) (node (node (node (lf 1613957) (lf 104466155389082) (lf 62129722712109) (lf 12885426193)) (node (lf 47830836387863) (lf 4765294659) (lf 1153060608667254972) (lf 12885491776)) (node (lf 87045020344130017658339344) (lf 62127843418185) (lf 3309873) (lf 87045020344130017658339344)) (node (lf 4228259887) (lf 139103053766813) (lf 3252619) (lf 4228259887))) (node (node (lf 1679517) (lf 95509714830349899919687708) (lf 13503521126143666798638) (lf 16912621692)) (node (lf 7969822190145161560200) (lf 57729796874311) (lf 3350935) (lf 1032264)) (node (lf 11476983971) (lf 12617996333166656897046) (lf 3350935) (lf 11476983971)) (node (lf 12953460909) (lf 69825364451415) (lf 3539325) (lf 12953460909))) (node (node (lf 927837191354318982) (lf 139100905971885) (lf 679987) (lf 102266661453876)) (node (lf 2214830101) (lf 7315497035) (lf 3260687) (lf 15033368672)) (node (lf 11745419427) (lf 15034163352) (lf 3342667) (lf 11745419427)) (node (lf 103366442524820) (lf 12986944728738600517712) (lf 704517) (lf 103366442524820))) (node (node (lf 10134659219) (lf 69823216672799) (lf 8523833403) (lf 15033172022)) (node (lf 4228128799) (lf 6376005711) (lf 3277083) (lf 4228128799)) (node (lf 3020251173) (lf 53332555817037) (lf 3440993) (lf 3020251173)) (node (lf 35737953542169) (lf 1933508) (lf 14630469639) (lf 35737953542169))))))
set_option maxRecDepth 524288 in
private def p2361620 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc2226fc56306110bae2b082ea80fb139403e44d789ce01f2025c4e10095134e26f804a806f135c01b44d189a200da25ec4d3006d000e25e80028ebb120c3b4473188c61cc2043c467010d1ca623f875c8e1b07dc39445a583f61cf2053c023014d06ee03381ba823f019408f412180ca0482044c01301110aee23f870c8373019c0dc4145802a05120adc02502b50abe01382ba802f005c1574031802200c2191c4730e150af623984a6825b081c2d240a9805e0af204bc0710645006e00d8096806701b40964029805200ca015c02b0151070603781c0854f0bbc15347f786a61df20ffc11d03fe0a423fac5c1094d1fbe093829a8b331c8c236458b8b32162a2dac5b508d916260e885258b4e149226dc5b70b11133e23987f30876012c26d85b1099e1fbc2118421006d16d62da85a289b31364025429f858e0b2414f82ae8fe70e2c3f8c239091d1fbe246848b047208dc1c48036835306ac0d481e68fdb09fc1dd84a8810f021c11c81d28fd703940e944d5806e15dc26a47e9877e1f9e192833c8fcb11d43f1c41b0919165e0d881668b03165c2cc85808fc31dec3ac85488fbf0e2424547dd88e6123225cc4b9000512ee0dc8037097614722a7c59f0a9d1f6e0cf819d03cd1f6622f877c8a9b16c42a647d7885e128c1a187d5856a101a09fc13f04311f4e2e084468f3b1c7c3be45b58b6e16d424645a582aa15e22b3c5a10b86159c2d285a70b8e1e7425247d18732126c1bb8375033203b417880428f9f16e42bf838b091e03841f047cd84fe0f24254459d8e3a1c3a1d5c3ad0756010a1d3c3a70752010a00fc01f080511862ce84608f97052c20041ad805a06b226cc5af09b10a9e15382d88f93006c00f83348f8f07140e847c583861c6a3bac4730ee91f0e239848a89eb169c27a47c1872212523dfc5b90a5207a2296c54b0a591ef623d84a68f770e6424a47b98e4612923c1c3490f051ec621886328f470d6c23844958c8618ac31483bf0c6e125426485b2892b125431b863f0f620df43d147b188c618ea2c1c23108ce123a24ac6250b061254315837d0f620e8c31747b18c8611f431d83d306aa0ecc3d884b28b0718ec2c1862b07a201c4036837d07ea18bc31b862508120c8432183b30f1211943dc840102aa18523dcc4190c6610c43c9877a8f6f16642cb47b583a2050c20047b382aa100a3d3c26b094d160e2c1863a8ea71d4c252477f814207e43be82710efe07a226ec4dd0095160e2c187a7068e0df41d1863f0c4a18dc31987318812152439884688f4f118c1d1863e8b07160c3154797857e0f7a2c1c63b0c8618bc1be83b30c4a1e9c2c185850b960ecc3cb47b180de01b431b84090f0e15fc2c185a70b0a16942e58471095207c413282948f5f05540f147ad84061cea3d5c4c308e11ea620486368f4f1e1c31b47a58b0a160a3d1c6330a9311d420d848a8017002c06a85488f430ac41ff479f864a1df23cec459067d1e6e20c84008f330d3c312473588f21cd21e8c051009a0f3c1c883d08f2f1e3431b4795881218923c9c4450b8317042e185908f23024c05f44c9899217043c6478f883618ca3c6c77b0c651e2e397857c8f130d542048787098611a23c3c32106aa0f7a3c2c15502cd1dee23d877a8f070c841ef478183ce171c294c5a70a511dfe2b585850a55130e26185a48efb028419f477b886212923bcc39906e91dde0fe86188a930b641bd44c7898e15223bac3b509491dce19084448ee30c8422644b98b6212e238cc71900951dbe0e181e88edb105c20782df05a51dae10081c504461c3a266c4cd006d12de0fb8618896b12dc25a476982d605bc1b6836b0186031416882cd0e29156e2d7855a8ecf11cc24785b309921704386425b84ba096a1cfc3a70852125a1cec39f07391d96095809306ba02ea3b1c47d0ea91d862e3874508d1155e2cc85568e53119400a801303861ca23afc15708011d7613b87488eb7122c3acc7210b651d5e1da875584e212a23a9c71f067915a62d385688ea3170c2b345df8bbe02842ec453b80960a0426f858d0a750c0617f83008af3090c0ee44e38af212fe02584bf09c51d3e19083e48e9b0ee4255474b82aa09640ee47078e0e14923a4c3b5095106b60d6805e8987130c2bf474787720f94180c3010949148e2db852289ef161427b4745898616923a1c28d096113e62d784f88e8316942d385448e7f12a418384a68e7b118c23644fb8b6213ea39dc46508d91ce619e830509491cde21b84a483b7076c2024735844a123a399c48f0e63168c397c5b70b691cb61d984a88e5705540ee472983aa130629184c10e4f168c236425b84b6010a392c5a30b6e148c0ea47238b421c862e185c08ab316942d385948a23155c2cc85a883b3167c28841cf839e11540ec44c5898a156238fc5690b4e171a38ec71d0a450bc6178871e8b0f170c2c3470b88ce1c2a38fc2f3092d1c762db85a28e3702840f4439d873a010a38cc4db0e2f00dc25dc4bb099d12d625a80028e2b000c01b84b50b5e1332293c5c30a4d1c4e21580428e2311ec36d470f88ca0742386c277094d1c2e118848c8e13136c0254707898616e2382c14903c11c0e10086768e031c0436183550d611c061a5834f0d691bfe33c834f0cf51bf637d86770402197237dc1f703f6198237cc01b010203ac06b804d0085) (q (ReplayFast.packedGroup 6 0x1b41ca83f3075e0f441a386370c661dec2e3874509f500e6036839500e21e141d783f1068e12b431086430c6e0d7430885670b421c841ba8377009e00e4028803b0c660a9c16c847b08620cd400684a70e821be40bc8265092608621cac39509291e1632184ad0c4218dc037806b0f1a171c3a2879103e208043c286148f2318a405e834709f5132626485a08acf081427dc79508e102f63cc80bc817f1d44390882f086e116425240bd8c4a02f404c84fb0ace168439086330c6e210c05f877a8acf1ea423844fb80da01ac42040bd8c4a02f44218636817b02fc27d833f0686116422987910b42159c3908527095202f43eb8159067218623c8c0bd08d913ee31284e10b561ea4036806b09f611c423281f10eee18543c8861090870df424a8391073218bc31f83b508c61e2205fc07100da0ebc1da83f10c5d02f6036806b009a07c43bb861100ff02f405f807f005521060f880bd0eee18423a0c039007612741bb86f9049e1fe22dfc093066113ee3cc84688673117c19c424d8496093402143db83c20774200840301e20bdc0cc8042833f067c2eb422b8916123c212822b09990f6612380cf01ed03d617c80f500850dc6128849886d70dc41b5810301ba13ea1eac46307b6123c1ec83d505221d0439e43db8b7216fc3a284c708da0f6c148483f894e1cfc08081a10e11207640e837683cf070c0f981e6903306dc38c401d803a206240dc01d10350fd600e83f4805b00740164055803a0152029c01d00a5015e00e8056805f007401743ab803a0eaa1d3c01d074d096e00e825a873b00741ce4043803a010a41ec47d077e12923a5c2070e9511be23085a308dd16760fb81c30b3a11aa408c2ff102120ee1da83de816702840594839877e1dea41bc325077e0cfa410c47d077e12a2147c32507620cfa080c0ff020212a20d3c465104106760d3819c827304e409881d0833b0674147422d8642112a0c0c22d03a2060414748358a160512419c1af051120c6118828e84df070c0f9826f014a07a2417c3c705720cf2416c4310f7920ae254873f06211c1e2338707091910ee21d84d8905309fc0f481070951203611b880c813b09fc04e81e8904f0e6419a4825895a0e8c24d4417814a0cfa11dc4bd0a6a08ea134c269082d1d3621b874c90470ec43c14753878e1d4a410c2270b69207e13e81a9094d1e9e23f87a6903b0c4c1bc41df8126077a40dc25f04c2010a40cc25104a60eac02182f7092d205e0678378831f086c0c7821e902b11142ac846a8347068c09b81709027055420047bf84e2070c3df832290230424384479b83d2069c0f542b7864e0adc1a0435186b60d44364471d8e3a074a0bfc13302fe05ca3a9c43705721d4a2c2c1350289138e0a1879a87970e141c385848623138c1e542a985520c44054480f80d2019c225471388fe09e42ebc439094d0fd6214871287a30fd4036807107a20fda1fac06d00e20fd22a7c5050241045e19083570bae0c741f2838b022d005e00b854f09a108a6114880d884e1232405c7f9066920261fc8002855f0adc157480787320cc2402c52503a51c1e38381d2855f0c9c19e42a5854a0b52151c2a3055d200e13584a8822f045c38c47fd8ffa0dd20ffc26b044607fa400c34906421e0c07183e48fff0c7c20e84448ffb043c1bc47fb823e134c28247f981d6020400d4581804e00842c085fa8f931f243fc82e30e2d1fe625187c9088a1f4617487168f9309ec13c87088b1b071c2c64715811a03da007c615000a0024003800e8ae70e3425e85728e1b0d643d645df8e1a176218ec38906390ca603a8329067d0c0638b870907721c5418083890aee0f92008c0130022177c05a47b985620cba39cc3c70e711c561dc87148ed319ac218866c8e3f1b7421886da89e31abc1338688814f07a40d484f1014d1c5618083de8aeb1a9c21886a8882f088c08c8290805b0024002802c85bf103c16f8416871f00dc2ba838e8c570e6424d849703321f243e88429008603b40788379066a180618982a68beb139410a45e388620aea272c4e50b99175e190835707bd170e1fc832b08c116de3dc846a8b630dfc18ec31d07bd16be37283210d6d169e38f84a48b3f1d240ff84c70b99163613b81e885570ac4155458584f609e438c40c5818a1c522c0c321058d00a63158009000a001c01444fb89f6031a278c4f109b915de08f84bd0a0913ee27d87088ae30c9419f456d8ada15c436783bf0d8515c61d983b50d8115b637186cd07621b622b5c1c703cd159604a825703bd158e05083428ac309ac13b8676803f1574341877b0d01007600e801e8abb09dc254453f80b20f3a079c33301e60cba19cc33903d50f8e1f185810899017e231846a801f175c00740298bc614fa00cc019005100c6031802100610026004805e800f001c02f4005800a017a007c5f5001d14fe300800e80ab0154007405380a6003a017c02f001d00b6016800e80af015c00740378a7e00da025c5770095141e2bb850689df15dc27744d38b1a134a25ec58d0979000e2cf80028a17167c28544f18b3e13c2275c59f09d5152e2d885708a7316c42ae45158b621452298c5af0a71143e2d7850e89af169c26b44618b6e118203ec5b700f914be2db856c89cf16dc29744df8b86137a272c54b0a610c262c2830889c316142b543098aca) (ReplayFast.packedGroup 6 0x1a9a3d8c77b08621f4a3d4c17502811e6640484dc8f2f1bbc21886f68c231844341479584621f8a3c9c24303bd14fe02e853e8e6b1cc419982a70103016c04045bd8b7a1cd2392c72506a20d4c358479186ba16fa2cdc41b088d007e00f87910d291316262859a89e313c434e45098a121bd23c8c77b0d2d1e3e37a84630ded1da607b80068ec71a4c1da868e842f19cc10086ae8207084c08180c8830b112c0c2844482e7085c10a81a502e51d0623c87408e3b119438e846a8c8f07dc10186468ec31a0c33681f703a51d5e0a3814083bb05440ee47438d1609c433a4741844e085a398c375021e0de2395c333100e043e08780808e4b19341a7864a8e331a6c13b868686f7044c1bd47138d9619c4343859d0cb11c0e340841b0d050dee02d810d054e0dea37dc24d03c51be60fd846a8c8704e40ce463f8d32188637386f30dda1884337463b8ed219ca2e9c6990cde071410a40118022174a31bc6eb08361bc2319c1c504460852317c68903ee19ca315c62b0d0a07cc355462b8df61c0a06bc0d7090711fc23d869481af1a7424186ea8103020406b46258c4a18a623184670cdd189637984650ce1188620d80288b07142c2c186f681af03ac06b461d8e021aec36483490dbd1866016849c8b0711cc23d86e883bf08240ef45458dee1b2c1da86e08a7b1bc436383b50db9142e23984750dd5142636483b50dbd12163b084a88877127424b824909650cce40e82a706f10a0e2328335065e02141a384c103a503ce19283b106960cf2062c53d050501ae1aa806b0ee1030e06180c480370ccc079801a87d30fac1f4832e8797142c2684323800e0acc197427b86ba0e8419842798f6619ca12bc43d0875095612b8255000d0676118819d08ce07440c0815b0a120512115c23108e615142dc85c710620a441918583030a20fc07187d0835b118c24285a30b421cbc390871304f206b421b83c3094906b613d81ad090a0f2c26c822a84f3168439087130b461cbc0d6848509521cfc1e284d90e1209e411543f5848e0914003425384a6094400343ab8936125c129839c81eb0b3438c400b801603d200ec00b00390e9e005881a873b002c1fa425b801618aa021c00b075500be00583a6805b002c12d401980160e72004c00b0031001e0058042800b002c01680050012001c01784068737002c1cd83970085185600583ab08590f6e005815507b5184637882710d510e9641083530b310936005824c8743002c1d083a5008511de30886f708ee1b62308c47308fa1b5a287c1fd0cb9142628785088bdf044c1f945d18b8a0aea2e1c26b0cc116f63ac84b6805b002c01645b588c61d0227dc1f909f516760fa87c48ad7002c0758042860311cc180456788c616d200fc47f003d15760f987be899301943fd44b788fe200a1c0c467101908a6232859c835b11e411441a78902170a014c479005102e6034881080db11fc2ae4051801606b2016c0070059002e0058624807309dc2b5400b80a201b401c800b0f7601be259849680a318dc31d84090c66106401c862f06420144314400b801618fa036c63b0c8600e4317806f0c2a0d5405c84630c7e096431b840900da171c3a2847103e21caa05cc643017218da05ec3b307020f7a05cc63b007218bc1aa84950b421c84036406f807218bc31d835508ca18dc24a85a10e42190c036c0390c5e18cc027862880d71564238400b8c6e1e3c00540518c6e00e4317864308621e4c027c3b50ef501361dc8736807711cc3ab402b8126082c0f0400f85621eca005c64300161874007863a8053119c113848c801f189401c862f00de01ac027804d00a20d5401481f102ce055425b800e8053118c23985b5034e088411286150c42055410381dc801700e431786430c4a01bc036806b009e0134028800b0c520d2431d8463017a0d7c30c802b0052059c05c814302aa021400781f703861c9439e402988c611cc027804d00a207c4106820b099216d2005c6430072013c02680510c520f3c2b3800b00520c9431d80390c5e18a41da8625069211cc231848b0b7216f42b487450f4a11a43cb833c8017014401d800a8acf00e4317804f009a01441be83810df200a22a5c27103cd13263108231001d0f46127849c871b070c0f542e585d20b941f3407187661d8a01cc0390c4901861588334807301c401c87430c7601841a7862880c301843144279870e0e1438b40618c6e190c01c863f0c76118c24a85a10e4201843d882bc80c3190c1e883bf07920f1c31d8637007218fc23184950b421c842d487b70b461cbc204847307a617bc03084a304f213243bb87090a9618cc398841b0ffe1234073838c8993168439085a90f6e190c01c863f08e618dc264819f0f1e111a264c5ef00c214ea13cc5a90f6e168c39780390c7e190c23986370bde01842e882790452136411587c901ce1e3c24643d18c7618dc01c863f08c6125432184c90c6d01c631b80390c7e01c403687c107e6190c1e8863b08c60d7430883af068e13242b3478d89520416082833e83db07ec0f64785836a20623bbc43904fa0af23a0c233084e16d239cc7510e421ce237cc0d506ed159e3bb846c872b0bfc1838444807318a41ca863b0f0a190c027804d00a20efc01c802889f709c438d439587a218ec1ca877706ba184224ac40908d10e5631d864300e2))) (q (ReplayFast.packedGroup 6 0xbdc3d94125895a04942f7829880ab10c4376405380a6015202bc2070aca09540ee405580ae015400247438dea195c36a86850d321b241df83250f3a01b239ac4ad005a0a62399c3530f3d1cc6049835d09f51cae23f86ae8e2b0d542344711873620c22d3c023004a0e342fb41ab894a06ac254456b86960f822b0c689107a19ea1b5c3530e790d5e197833105ee15aa19ec11d06ae0f9a16ac3b3096d070621182370fb9064e0c981c085430c941df836b067a0a8416a4441840208aa002c4410009062e0c581648a0320dc1df85a680770ed401d40f988ce09c40f981c301f113ee1d1833087b7081c1ed44f18db2201c39a880489331ccc23543d9876a1a221a6c3b308fa129201dc34d0076171c29485690fb213ea1c7c21d04320434419433989e215843a143278cfa09c4351430b84a6086a184c47b08fa1b420eec1dd000d0946050834d051d07be24c849704a200ba0efc3fb08c103e6118830a803714a41154017909e005c34286f3073e0a341cc874b0cde070c00d83470dea1bb41d786e70ef6172c3d285c90f6e171426d85c70a521b7c21886390bd20d8435d832107be0f940718327089214fc364835f0fa202ac07c81df023e06cc0cd85010e2e0b7420840f981f209fc05283cf03de0c5c42c41df8d7618241d786c906be02ac26482fd05720f3c18482cb0ff9006e1cc8805100e1cac199843b01d60e7200bc017109e1bbc1cf86dd0de21b9423d8683075e0e643a5866d03ee119400d85c70e8a2154236401b873e007c2548249087609941ce80cf0435005e42783af002e0e7c35e86f70dd21b2c204877b069e171c2b4874510ae11a200cc0ff01fa07a200bc3af002e1bdc37486e10ef617242e587b70f4a214437b84310bd618f41b0801b0d79005e4278017003211943a581df045b102433141df875e0d843a5866b0baa184c334863b0ef617242e587b70f4a198c00dc35506421e1c22283e501c60c9a00cc3af0e9600642048701101211b42d087210ef61ada00cc0190cfe1a043bd85c70e8a11a41aa8678803300641cc81df0cd607dc23585a10b561c843d2801f0db616bc124843b07ca0e7408a80cf07b21c54199809106be006a0efc47b08621dec2db85c703ee1d1423483550cc5006638f87110b6e07dc0fe86690ca209640ef4017802e102435f4017909e0064371828d0d7e0d5433984650dd60ebc29f86cd0fa2005a00cc39904b2006424e860106660e741fe81e3019e1cc200bc4690b561e942d087510a4e16a43db86e30d1218341cc862f0ce6070c35f83211002005c1f283b7067a1df415c84c9086a1f6c116401788d216ac3d285a10a4e16a42ab87b70c8217b41b087890642200400b844d064f107420f838e802f0c9c0e186410bda005c16182b50671005e156801703060a0a19cc2c3067221660ac8406802f0b8400b485586aa1ae2429c27f014a20ba427c853109e1bba429c3af109e1bdc37985830d0e1ab43df81fb0b8e15a43a2885510a6215e3128791082521560fd86e10d7a0d54204847090a711ac428c4090d79213e12d839909660fac1f4872b05660ccc0678194907f0d3c23447f78cf607dc33247c98d0607dc33644c1836e107c2234417854e20fa1dbc3b7082d074626081d08e2b033438a46fd8d961964338868704061f22315c62b0dfa19ba287c6470a1e19120a9c15302c5104e22984630d9619643fb86868823104420941d588ca0752170c2e705c20f7a1f9c66b0cda1f94338403387e60d74019414d829a10020cac39d000e12740ca84008417082c1ed4457803a126a208c4570821046e08d8290831b1bec125818d043921361be833082f31cc4198405980b205e410f484b8d9a19cc344859d0cb5212635c84310d6d05d60ba821c835f06bc22047bd88f6103440687bc8e3f1c7c371475988e612a43ac87dc907f065c1ff82f3000d1d6e239875a832f100c0cb83fe904b055c0f147fb85f210b23b7c1f30edd1e560a984008f031e0425341cb8396000a267c03f007a10b20bcc18f02f10c1e190878508950bfe18382ff089110f621e84ce803300643fd472b87321caa1cfc4ad104a0e7c01640bf878e02fa272c47f09c911d623a87948e571cac402406b881201aa00cc019107d1cd619687348e5b11f43964741838a1d0230ac2f90c2915861088560900b0e64197462b839a18aa005c199001505ce03b817289cb09ac3d384e50c65099e0e381f904cd0c2e402822a85db0c2c1768096908f0e441ba45878b0e164200cc0190922055c20247fb866a1fec1ce81db0939098e1ce849d080a0654131484581da001a133c2670e35210e0df829490830e6c3e947fb807a1fea41fc3990936125c12783a705ee0bcc418c731066920be0fb876e903b109440dc3890f85206634781c50cc91c3e0c4870e9023197c25b8660846b0834095829a82170e9c24e40e988e60ee41dd87090e2e0e2c11a848e8067042c0748032901b162c2e448098cc607dc33c47fb812a1fea3c8c3910f211d9e1138766832309140c882188f8b1f1437a480387360dda3adc75b094d1fee1cd83348fc70e4419747d3865e0cd4049835e845b1afc371822d0de115862b084f08db71adc1aa86da8fa30c6422047c981420e323dfc4a90f7e1dec30847c58d0a09c435547c1869e1a823dfc6a70eaa1a023ddc68104e2) (q (ReplayFast.packedGroup 6 0x19603281030c1d04b63118635081205fc31840ef840e03bc27b85ab0486183c320861704e2187c09687ad0c2503be0778365048716ac081c06708da1194105861281df03bc32040658c2e019c0318065020503be3d2806500d203bc31683e504f2189a077c61704e2187c03380ef0c7a118c239846d0b461cbc29183950442090c24686130832070c3da43958c2e09c430f8365041a04ac421838786ba09ec1bfc09106450d9630b806700c6019430780b70142189a077c4ad049207bc077849a85d3102431a4279876a19020a8c47b0951019e30b81f703fa07ec309860f0c3e190431a81510c46102403380690896164439082bb0f26186a0a8c4310c6100ae049802b02a209ea103c627069e188a0bfc6410c6a10c441685c1101d040e05080b681bb067c0dc407b840e15e2014c1bf000d0006397802909c6000411384670a461f1c37681f70d05000613c84e70a461cbc23c822708ce121c0e281cd042200a424787e507020ba403d838701ba1f1c0eb8013097a135427685190002080c31f40dd80f6139c3978467044e1f9423c8381091e00a41748279070e005426a851902fe0d9428681c5072901ee1bf83cb0e5e119c23c8227091e0e043f284e700f603743a0817f026620d428b407b802a1cbc014846708f2089c24782e907021f9413c84e7038a12f426a82eb09fe143428c8461028a05fc03d813302050f2e397846708f2089c247802905d20e043f2827909ce148c0e287c703ae080c00980e5097a13542768519000105fe23c8227038a08543a081a502fd0e562c2846086ff1cbc24381cd0c410bae0c483cb0b0909e631a872f044e119c3f2863084d31d5c24541918dee18dc0c8421788d2156422641918f1e01ac37a86f10dc6064435f840906aa11a42d487b70e8e102437b835508d216a43db87710342168c397838907160a3432085ed0b0612340c184ba83231bdc3c786f50de206442dc81b58a16122a0c8c6e30e8a1afc0b2c4090e2901ae35f806b0dee18dc37a86e306aa01ac3c786f1081211a42d1872f0dee1abc0b28673011e1baa0b2c20b0dea1b8c1aa806b0f1e1bc420484690b521edc0aa86f70ee206c42d587a50b42149c35786410bda1834004865b02ca04740c881590e9e0e2c1c48689072a1e14083810903d901ae259806b036a073413c41b784be024c19a41b584be0acc1d3849a80d715ac34e86af0dea1b8c3398217036a168c291876b028601aa0dac46508da0d5435f406b8ad61b8c25986730dea085c34e86af0de21bac23286410bda183412d86d9080610041568419073a1afc06c8409064201ac2358815036a06dc2d687450866131c13480f50f0a0dfc17547998a1a05123c6c39909390236066808d0666209a3b0c6550d521a0c13386c68e9f1b8c3a786f08e8f1bc43b986e28e6f1b4c21886d08e5319fc371871f057506460c886be82e7118c23286ad065a1982000c089000205ca387c3bd078213722c4c47d086e0f0c2db432d8b12097e021825f065916262028261873a0254130833507fa078a202c3ff080a0254159879f000d101619a82b3074e1eba196c04302ae078c0218157075a0e7419684048ad712cc1b8414782ba051a04fc3250782027c19f4537870e1fc2237c325069e11ba0efc1c903bd0f261e4878c8a6716e42d987450e4211b425486d507661b7a090c1010241141e0fb81c31051140e0e181f704721fac19443c584e2110213ac3c504ea12a2274c3c70e6d12663a88721076e11643f64273887209cc253414d81220e741ff82b30562053400344158822105421a84330f31125627d83a301221ee41ce8323029b0534045447586ba0cc43dc808a83e7119c2c4401b83e6006a21ec46708790d2e1aa84948653118c24c4241838e213a0e0c4670381079e1aa874e81a3034402c408f88ce11d2029c08f00a5032e065805281a30344029408b8116014a06ac0d500a501ce0398052830f1b5c37083b10d95053e42a865c823f1b84356811d0cb103860a78140819b0334029406d8d061bc4376834b00da1ca42e3874510ae11940f3406d80da0f4c29e86f10dda0d2c14686970f2619b423281f70386215c2d185a10b56148c39085270ea21e9442980e108f61b92070c6ed0cda11941a580ab0c6a181c0d583290ec207540c380e1048214cc29b84d90a0e047a070c0e101ce15aa194c1ab06960ca427480e501be15aa274c08909d213ac26c8503023f047c3a3406d87a614f437886b90dda0d2c14680ab0c6a181c2f3847308c6215c2d185a10b561d1429187210f4a1f3c3e681ab00da0c7418086970f2619b40fb81c3046e1c3c2b348578dda11b40fb81e787b619b200dc01b03cd162611582310b11215633082710ce50f6633f83d90cf52146335847b0ce50dc61d5804308560dc2184c3090dd6120436c40f5859e03d2427c2770e35130e351826b0d21020e041805285f30ad442c40ef85f2002c0774495892a130c3a7480d901a103a419c4ad093d20c633283b50ce520161be836c8fb31144227841f02d6103a3e8c3b30ef51e7e215875e8f3b17043bd47578b720cf63a2846a8617099418541918dc61abc378818b86420cf2077c21b032203bc003408d811a014a0a3c14703161d5a392c7250cae0d4435d432387420c8a2f7c40107fe055c1598006850f0a1c00241dd80ae) (ReplayFast.packedGroup 6 0x11c42d08721107219ca07ec465001e19a4339864507460034165839f092e19843368205081211c42d185a109ce1c8409e82530cbe03f4408413d85660bec1f68041007e0c8a07ec36901f9046615983fe8227119400780690cd103f622a844f044200b42e182148163003c23280b10cc619a41ad80690c8903de0ac878081630d1c12f85bf0e49003e1e9861d08ca003c196866480cb097c24d400f865a114c00683b1001e15a419f874508ca1754339866d00ca0a3407b866305ba0e0c20484710c760c84204844f094a17242e587b70f4a06140f380fd0162105207bc3b10cc6208c2bd87210ef619aa054c4e70a5e0094109406588ca08b43158470801f00342e3800f02e61d2c1d88465089e19cc31d84a4801f03dc00783a7056610a4054400f80ca0b74006838308ca19b4331800d0762119400782cf0cd5003e2bf81e7023210242ea8595001e0c1c205866a81ef0034032838305ba0df41d88465093a106413085d50cd619b41678663001f16542bf840903ce003c3b84065851a171c2bf800d07620f4c1f0811d00ca15ac32484b70cb501961d8856f08a6113c1b680c108ca15fc1f0811500ca19b43c1866281c3024407b406584be06dc04982b300ca0e9c0ab8768802f1e1c1aa87aa801f0464174400d88ca0b2c0068017001e0e641bc80c106ea0ebc3fe8497080a038415982fb07d20c341e740e18ce60e643c6822108aa113c30c82530cc2204432f826b0be902a612f8335012a17ba007c4650cce005c2f7800d08ca199c0aa800e802f003423280170cce097c130407b87fa0cd200bc46305960e6400b8374801b118c36b84630c4a02a43c886590596003403d86bd001210643c7844f01c2129c2e385c90e8a1edc37784090f46111c0aa81f10b2d03863cb86e881530b2c006807b08c61ba43cb878f0832113c25385c90f6e118c37086ef02fe1af203dc8130c4900363c784630c4a01ec054800d0e3102a61ba875f073501ee03d84630dd218943c7879708320994228844f094a171426d840f02d202a410c800d00160dd2054c78f08c61c6203dc3af08c60dd41c88544801f0254032400d81c20034159824c801b003c070811306660354006814900f5003600780e102260ccc06a813d02ee08641c7805d001a01440548406827b0034002828906320c5c09f840682270e6c1cb8373049604f2070c00f01c20f3408987d307360e5c1b9813d831a05d4029411381c20f34125884081c30034002800f0a7e0e4419a805302ee057c07040d181ce0b1202cc6e70cd607dc340405580aa1b9a006c0d300b6044c006818f043e0e6c3fe82d901a20bcc09e8400801b003408980d300b1044e069811310060dec0cb41d18c8e0742175c42308420112117c6570d9202842ce852b09c21c9441b411b845e046a121c2430089040e0f1804480430084081406380c60baa20ac0630aed0f16010806307890f2e01080630e1d0e56010806310550d960318021082903d6031802101e90cee01080630a75006e0108063003507ce031802103e50c46031802108810a860318021054103e6010806301f10c1e0108063060d0c0603184ba85d3008403187848477018c11d42c780c6008418840e980c6008407440c38042018c061422b80c6008411542578042018c12b41ad80c600840d640b9804202e208bc02100c6045a162c0630ae50ab60108063060109e601084c8814f008403180a684b3008425c40038042000a121c0210969081e01080630e1107b6010806309b9078e031802109b1072e0108063097d0726010806309a5012e0108063009504b603184d4806f018c01b40b780c6134205ac0630e2d011603184cc804f018c010843c804b0084031875c804720dc0f28820804317ec30480b50c16118c0108023004e181c09684090c0617f41a7883f0b4616a42d085ab0e5e148c2ab875109ee0b141638341055a0c7c22c845f064a17fc0e5835d0be200943d985f2804b018c05a860b0c12009401080450046173c1c08203010e072405b41cb8c1202d43058463025a1f8c30140b58c0e02d43018609039617ec1aa80250bf204b420484650b0217cc2aa82590e421e3430285ff0fa218320e5c0b50c06106430386050c1a10c430485fb06aa10243b984c50b0105fe2048772816b00941cf85f8804b072c29685ad0c1217dc0fd817f0be2078c0f6860b02fe17c430485f703f60094010802308aa11940f585f30a561c940aa84f7016a021403241ed8c1217dc0fd817f0be2118c0e5852d0b5a078e236835b0bf5072e30485f7004a008c0f682710c1905fe30681cb0be6024c2fb8609004a008c13881ed0a5614a427085c703c6180c03885ff040e182c40385fd068e05fa103c1e30c0618242fb8025004609c40f6852d0b5a16941aa85fa83c7072c01585f28397181c30485f703f6169c29685ad08ca1be420485fa839312f42a7412d8c121024096417f8046009c1a183b50c1904b61aa81650a221602081c1c9039503be418866880c7018c31c406986ba1252033c1550126019612f833505660e9c0f140638c4e03bc30d8623069e018c2d084f300c9018e32086170c4e0d3c0bf85c704ee019c23f84a900c601a4293858d04820cec30781030b52155c17482c681df03bc10382650c82189c0bf85c70c6a20b431840ef81de04b20bfc4f50e8a)))) (q (q (ReplayFast.packedGroup 6 0x32425484a701d2024c36b40e980be1a8c01686cf023a1b5410283590db21784231873d07aa14cc2d585ad04661e942638293034203a4172881a8127017c016856b0d2101e603c8092819303cc36b805f01921a8a079c05f0d461b6413586d5005a1b3c231813d044a0f5425480f30b79017e33e83db0cce1b540fb846500be11b42d0872101f604a436c413f882a0f92094c6d10ef61b4a07dc02d0ad9039e1c4827907cd027636a813d0e79017e07d802d8db219f435986d50da6102401686a304e207ec02f866708ca039a02fc6b30daa1b4c204802d0d4609c40fd809d0282017a04ec6b30daa1b4c204802d0d4609c40fd86d70e62193c04e87a2819303241968666803708c400d81c30c85047e132882c8133070c40f402d8da604fc36a84870132199c232828d0bc21b4423b841b0db2047c39b85a30b52168439784db0f6e1c841c087e50a9220b43bd8239001e069409482e3005904a60848045016a078c28e80dd05fd003e207841107f20b74181800f05a5047e09e8148805b047c2224029895a00b439a8297025200a20a0c5a10e4205020a4c6d30daa047c02f412f850a0a1a073c46b013b1684390882d0da10266369813f039a0a3436c812f01ce19f436a813f0db204f4097805f0b42149c243847707a608442c6809d013208243b240e78daa04f402f85a90f6e168c39784630bc21b4439b841b0fca15242cd881501ce060c171823a82831cdc15e413f873e1b5a04ec6910a4e1c8436a809d038e207a09ec13d0daa19f40fe820b0c9d04f636a866703ee19f2098c409107d032614682110192130c36c40fb8d9e1b5406fc3550d65032610880d704461b5410081310b5a131c1488465038a168c29181d301be06043b584e7042618cc09980fb00ee032441a84fc82631b4c36a820108ca047c235412f8daa047e20486b2822712342d98721094a0154287856681fb11942cc40c58096031207bc14d066103d605b813110690276327869103fa090413b81c7013a0e52079c5c70b9a1d14263846d07ba0a42075c1c30f35032e025851e816308343f740a9871210843e1409b84e2006a049c07503d102360c98166810709e41f2407188321e52030c515040d015e21b8206807709f42eb402b805a20ca007c55b008900361ff849d056600b2001c00d08a2113c03884190dce1bb4001802b07fa0574007869902821bd4342816900aa20342f1400f801a003c038839d075a000c015815d07fa05040b486e708320b2c228844f102e1bd436486d500aa203441e402b8006052c2014003801a003c038839d00ae1bb437383ad007619bc2f482cb08aa113c37a805500061aac0158699044609ac27287a7018217141bc84e709b61b5410987d9059a05bc061402b801a003c0388083096600ec33780690dea0e741d682cb102e1b5434287c5045d000e006800f00e2015404184930dda1b9c1ce83ad08320b2c228844f095a1b7c015877b0b8e17142e584db0f4a103c0b480030d32087407580610195000e006800f00e21b9c227841908a2103c1ce80570dda0eb416582110fb2000c16e82cd05b61b541ef834702f1015e37383ad053a0b4404686d48007003c038839d01b200342f480b70dce05bc0b68211075a10ac165845508a6015c0018711066a1b54042809101ea030c26b809b0cad020e038800f073a0eb400686e7085610a420c803b0bd21144227825b07561b5434c82d1059a020c04980570dea0154207858b0b921e9c355802d0935024e1d5869904b61b54337812f093600b435586ed0dce17a437a80550f4e13942e280c309b61f62041c00f00e20e741d6808301e2126a041c071001e0e741d6833480e3003c038807d8f2a010a038c00f00e2127408c825280e3003c00686e7093a088434c803b0cde17a422a8453089e0ffc1598195005a03b435583330daa1bd436486ed00aa09ac1df883909ca17141b380a880af05ac0b780b080770cb4007402b8dbe0ebc1d987790da9003e00786290416003c31481550f660f6c15982b1001e003436486850cae1aac0fc86290e4a0b2c22a84530f1e1f1401d877f00561b7c1d788470e8500ae22a844f0df60254029800700aa03dc3d4400f8de60036231800f0d7a003420486ee801b003c23186bd0c4a003401580571026077403e86ee80af003c312809300ae07c40aa81e080af00ac0068361001e118c0c386cb0c4a024c35e86e106aa0b2c229844f08e2168c2d0852f0ea20a3c079807101320ad40b982ab04121594382805701060cd4060880480e3003c231802b0dc2003434386bd06aa11c42d0872100e21e3a03ec6ad0dc20d5432c811f040a11c42d587a503160d8c0f340578566095441280068057003c23186bd0c4a03f415982b100ae1ab4015865906b6081423885a30b42149c3a886cb001e118c31280570d5a19641028113010a014c097800f08c61af432c835b0bd6003422a84530d0e104c05083690f360adc03e80030795044e0aa86fb0d0e099c34d40fd801e1ecc31240b185660ac4003807301b2090a007c32d001e119433483a301fa1274232800f0cd219ac33981130c8a198c2ea80b1073a0364336863b081204f41cf8172827b0034227820508e216a42d087b70e421304139827501e903f623281130c8a198c058800d01fa0e7412e866b0cda198420482050cca) (q (ReplayFast.packedGroup 6 0x19bc0fa86570c5604ac3768059085a1dec17a83af06ba0fc2023c62b02ce000c33781f50cae050437680290de6011c09581f11086073c01484ce808f099409786990002171401ec82d0dcd00a60b3866f03ea195c001862b03e20e74214825d005212b41d48235037a001404b81248053000c01481af04ca050402c847b0c56059c33781f50cae0e7402a825d0dda106436f84a70b8e17242b487b70d760c8422481b1016212440b3866f03ea195c36485090c3a00f402883cf080e0ad415487e7032900f63158127021a0382014c14100b218ac0b3866f03ea195c1ce812700aa097421486ed03e200a414a86df036200f4023409388f6024c252404788f6106422481db0fe900f619086ba8007037c35d803d01be1bb419081670cde07d42f48141083218ac14681f100b2015423d800301b21bcc09f87e10716011c08f413f807a037c049411f88f61dec3f085c50b920e2439787b707020c042244047864217a41e9804704fa129c3ad85c50b960e2439787a50702142430e813e81b311ec37683210cae17a41e982fd00ba016c20c828d073a10a412e80d9024e05fc0ed84a70b8e17242e585690f6e1e9422481b105360a54248828b0126047c22e83fb0d921874041883b076e0f9419f81b3082a066c05182dd06c9020e1e986c90c3a0edc041411f82fe036423d85e9051a047c165840f02fa066c18082cd01b5076e2148419039a06c422480930f3905fe2c584db0b92164c41684490362073208fc47b0f7a10340e684db0362164c224400388f610642288003081a162c2e480930ef5037e01e841902ce07dc3e4814d08120c8402c863b10a200fc222804188a2000c06f403f82ca15640bf403d8282059c31581f1007e143c0fb87c90cd204ac1cf862506ba00f402c814d0cca0c8c09881bf0332168414a8721023d00f601e809104f500fe36f803f028201541ce86f30c4a18ac0b3866f03ea195c095841903e2076c02081bf02a607340ae875b06fa11d20edc39d02ce19bc0fa8657039f001c3fd82f706ba0cba01fc6df0c5600fc01e839f085907361328277052a0fd434c41bb87a6142425487590b8a0884113872f0d321f0c067837d01c1059e0b3868281cf1a1423281650b421c843a685ab0f4a168c397832106aa1764239817b02ee0e0415e83bb0872039c15641678d121a140b3814d081219742328059105a171c3a2819e82cf18ac0b3839f029a1a1432e84650cfe05942d0872107b205043bd805882cf053434284090cba080c232862b051a160c34381670cfe059419085a90b421edc390817b02321a220bdc68506aa1764094868882cf1a143438265029a102432e84650a1e18ac0f8812b02f604f423485a30e5e06ec14a81b10282059c02c41bb8d0a1a1c2c1865d08ca0884381848c834b0d740c5417b8d0a0534204865d08ca05ec0cfc83f02a9062e1228247064505ee34485830d0e19742d1872f070216843908001021218ac146817b033e037414085310a3505ee25186870b521edc342814d08121c0c223411987760ee425084a3089606140cf80cb01b9042e218844681eb12b401783f681b7033c01640d581aa064a069c12f053101c6069821a80df09f40f1406583ea195a012c0650d561a1401286e7083206dc37686f307461bd43e2882d0b8e14a4037832f0566042c20c8065036e1bcc01283a30dce1bd437687c5105a171c29286850d5614a4037832f0566173426385c509ce11ec20e841f0cde18ac2a584fb010a127433785e90442094c14885d3039e036c07a406f87460d74364865704ce167434c83d10cdd01960128419036e1bcc1d181190055009637a8025037501860d28060804b1064012800d00e2010a012c0650cae06dc37986e70ad6082c33786ab0dbe17a434c822300de0df4021818d02f60ecc012841d0dd901be20c806e81871aec36f85e90d92187415785b1018501960db86f30832062c337825f00c9062e0db86f3039a1bb435586df09660dc434c81ff0a8e1e940c586ba839b06dc379841906fa01ba032c4b300ca0e9c15981db0669071e1658194821f0654087802c81031804153808103250096135847b004a171416a4025838a139c29782130c6600940b7832b018506ee37981b78dce106c3764031816a00dc265855100620a7a0d0c22d0cd9044e314811281bb03740dd402d86f200b20cac3750059064e1bb802c81ab035401640cd819a00b20c7c2d70059033e067802c81a7034c016418d873200b20c3c393005905e61c8802c82ef119c24385830fe505d62338231090e160c247417388fa0a8204cc1f7013105c6231850282db118c13441698dfa1bca0b3c41b0f61005e204801682bf11f42804063802a018a0abc5df0bd105563fb86c8829b202435d41498db61b9a0a0c62f0de904f637f868480bf017c2c1412988ca05943c4834b0b4616842d5838b07121cbc39087a5070206ac08082ac823b11fc25440fb840a0d6423640f38396163a074c6c906a21df206fc5870819032623f826b0b3d01860308170813b0c6418783f081270f4c284402d861200b202fc24f01ad00b636c805f064e00b436786d90126199c04e85a10e421d24360409d8daa017c351820108ca00b436780df08d9024e36a802d0d9e082c32783590126168404e832d0dad024e02f86d90e420c9c36c820b0c9e) (ReplayFast.packedGroup 6 0x16841d1805d0442007406b833900be0e7424b802d018201fc020408d8e760684238407f86721c8429380b100fe20b405c405f81e203b403e833480bb0cb4004820f0746126c24e805f085600b43fc8357066a0fac15883fd032a0b6402e808c805b064c03e83e8803b0e8c129805f05e20074405802c817319ac32986810dd602843dd882e816f11c42d087510b121afc36682b9077a1f9a058c6af0cb602c4344408181020cc2058c69d04ce1b32057c83d094a0ecc361407d805a18040c9407380fa01cc350409d805201aa040c10f01020cba04bc3b107661b3204ac6930e3e1e9a045c4b70aea129203fc7610d2d01f623e83bf0f7d01ce362867b0d8e09c441640718e5a20843614047878e011a032c6f10dea119435f81310b421d441a786eb04220c94038807300ca10cc16783bd05720c6c26f407382120412038c26d0d11019624083250dea119409885a10a4e168c10085ed03da081c06281d90386077c0d382590146056c0f5405f80be1fe4016819305de0fa202fc331066a0fac177819480b711f41d985b680870ffc3ca82b300861862029c1c303a9010640c82150d1d00a639680410052092424184a90e92016a014c05f00521cb40c6849d0082014c254845b089e05442558419051a212437285e5029216bc3a6840902ca0d2c3c482170b5216842d5811501c606c42ab85270f4a0a540f88681081210e400c81e9006209e4057854d05920b8414f405f876a016e29e882d0d8900a6396818d093a064c25480290905014e132872d008206341d784a9090610ec097831301b60e72020c18d0966126c110802f075e12a422d805f090618ac22b828310a100be24b849b033206540c982f1108900a6067839c804702543d982b30562001c0a38052801b000413b85c50239001600085d0800700140018023001a18aa011c02f000b00140a080550046000c020802906fa01661ae83310f2a0dfa01ac03b094a02e425340298046001435d805b000a1bb40a086f30c4a00a400286ed02820164002803480b30c7c18d800502ce189437980410c5604ac1e98583051a07c402c80250a921f843ad85b90b760ebc0f2827d04fe15a43db858b0396012c163855f0a3e01942cd81b1037207340be8187038e1042032c2c1057e0adc1a082d308ba103202dc00502ce19bc31286f302821d9c34c80410c56008c09586ed03e2016401285490eb616ec13287b7089206c40d2829480af052c0ae8162806b0efc36440238282001437986250b06059c3378003008218ac14686df00461b22018c43900ad00ae01d87ed094a10dc13c40298fc21b9a011c6ed0d760c840e185e901560d241da802b005200c43c180bd07ca0c7408a80230b6614843d083810f2a1f2c20083ff00e602dc20a8143056613ac13f8007011206ec24481d680630ed401583490afa15ec3978721017e12641c0803b0eea081c22187df016900a61da802b06920c8401483e50afa15ec3978721017e12641c0803b0096081c28f80b501ba10941c483e2805720043c5817680530ed41a48321004616cc2bd855507020c74018402386921c8405f8499007609e2002c0410156059c315828d03ee19cc01585830c4a19c40a680050cd20d5433280ef0f9210240b28789069612142d0838b04fa09fc05f8278800b05540f8862b008200a4110812b02ce07dc01586250ce200d432f814d0f92019442183a1052a06f4339834f026216843908751004601c4002835d00b6027403f8161080e0ad415483170fd20652032c67304ca199409885a10e42014201ac16703ee19cc13b802b0ce200d4028c63b057900d62e3874502ce07dc3e4802b0c4a1994098814c805700a4110816703ee19cc00180410c560a3401580510b421c843e480350c760aea01ac6730cd2121c32f8035087614d40c6847d00761fb402681c8806b08f401a823e80a3059c0fb866d02ce07dc31d8051011500be001807c805712b411a849f037e00ba014c02b0052059a015c06502ce07dc3398003008218ac04b85a10e4202c42278625094a00ac07740b1816218ac04b85a10e42168c397816703ee19cc00182bb0cbe0fcc25681ee8163025c2d0872102ce07dc33980030c5619a415d865f016219c4124849d069a0632058c16703ee025c2d087210ce619a42d487b70b461cbc315828d08e6123c15e84a507ae04643364097829a022c312819e811705340b381f70ce61f242ea8003008202ac315828d0cca04c41a7844f08a600ac33480ef064212942e385c90b9615a43db87a500b20edc0c283e510021ffc20a402b87460d7419782b3005501963e4805188120532023c2b9068501060b3850f00ca19ba005c31f0899000e0018167001600a60fb863a800705340b3800b03ee214402c850f0006106431581f10f92102401486690ee6010401f402982560d74014842b0852025c07a402986ba04ac2678323037e06640a98197052a057415880510222022c05d400b8282059c33781f50cae000c20c862b03e21bb4014800b095e02c40918005037a016406985b30e42011a069c6f30c4a160c246863f044204bc14b40b18052002c25786f30c4a160c3378003083218ac0f880b10b8a1cbc000848d0d32088406940b180161bb40a08059008f14243bd400b805218940a084190de6011c11087dd0b661c840cc800b02ce))) (q (q (ReplayFast.packedGroup 6 0x168c2d485a10b561d1439787b70e421e9400585d50cd219b40778095019a198c20481e7016203ec213804f03061dc2005c701017611b42d584f70b42149c39085a30a461cbc00b828d0016004401386dd0cfe194436180af03861ddc07080f1010e07241038505016a009421280b30f8602141af884c804f1c0405d846d0b5613dc00885a10a4e1c842d1872f002e009c057804d00a604042d587a50b421c841ec8679019a045a013c701017611b42d584f7002216843a885270e421a0c32a853d0d8e070c07180e1004e158c014808a80a7192c32683b501e9002e38080bb08da168c2d085270e4216a43db85230e5e005c146801300a61b7433f86b50d8602bc0e1877701c21024078801f0096081c28f80b501ba109400540538e0202ec23685a30a46005c00980ab0b42149c390872f051a014c08085a10e4216a43db86790812018a029c701017611b400b85a30a46004c02941018eee038407fc0af02ee03ee0268207103a02d2073c5890086040a052c0310039018e33f8679064203ec08c80e680a71a0c01386e480930c9402483c1014a15c41a2834f054500561148063009d004e009801500a6176207ec6c7069e1ae2049c237009e06240e8401d816a0c0400e844a8113024c04440cf877e0032065c193032a033c20b40a980021c9a049c09901c2095c0f183c3011502261758045070a06d2013c5a30b421cbc3908177004d01be33587bb06221a9a013c1c10152009c0224035886e032c06e40278126009c0458089077201ba00ec01d006900ee00e803a8057007401540fb803a05ea07bc01d0a6d03d600e81288133007404c400f803a003a079c01d022503c600e84e881db00740b64017802e064206ec01d01b9038e00e881e81c3007428340df803a0f2206dc01d08dd036600e817081af007413940d3803a0ca2066c01d0355032600b8712818b005c0b440c3802e133a060c01d0ed902f600b85448177005c312404d803a013205cc01d0b6902c600e8100815f00741c040a7803a159a04ec01d0e15025e00e82de812b00743e74093803a1fb2048c01d0f99023600b842c811700742524089803a129a041c0170961020600e836e80ff005c374407d802e1a1a03dc0170de501de00b86ac80eb005c3384073802e1962038c0170ddd01b600b86e080d3005c37b4067802e1af202ec0170d95016e00e840c809f00742464043803a10941c2816c807f0efc3994039803a04f439281c3015600e4118870b0aba1c1c2dc85b300ea14a401ec721003a09c43aa84a70e7e041c19b80a680731f0434f402f802e1b2c343865902d20be42b1402d803a1d443908325077e20f439c83c9035600ba014c305005d009600e8120803f007411c832901ca1c7200ec583002f005c37a8017003a0a3401286e700aa0cb4342866f0006070c00f80690d920efc192847b0d761bb436f861d009e0c840af87530b8e17242e580a10a5215a43db87a5089220043ed8082803f005c37386bb065a000c3428055004a1bb400e8069031a010c36f8093073a0c842e385c9007a14a43db8699010200e4224835f02b206c4106809100f6058a00bc32d003a007c1068029002e19cc23280690dc61bc40c686bf06aa1024190804308320e7410b825d024e02440d880e1066a015c15880cc8053005c339846500d21b8c37886890dd6007c05580030d7e05942d587a50b421d442048355003a0a3402186cd012e02dc20c832503ce200401f83b7086a09e200fc01f031a005c034801d00860e741af803d09e1007e00b865b00d2005c37186730e1a1a242d0875104a21b3200bc06d00ce005c0c68069005202041a38003005a007a014c18d087600f41ce4017803a01b400b806900521b7200bc00300d2017400b846500b6198c2e383550e8a023200bc3b308fa01b40558069003a0a3400b84a50b8e1d14021808d085618541a380f6802f10c421c843710920524204834b002e121407f80e304f10176001847d00d21c7c02e866880db0cb4034870100060d7c04685a10e42007c034801d008610ac1ce84290c2a0d5c01e830b00e100a603686c6803f01a400f807307b21d8c13b802880e71ca4349406b814620da034c39f00390196096879880bf055c2ea405b8cd61f44334402f81e610fa00ec02f0dea1aac02f869904d60cb43378223038a1b9c23d801d0dbe1b2428487490192171c2e285cb0cae15a427387a50ba6084c060816b02de030c0c6807d066a0244131402f80b61a7c02d801d065a1984357805f0d161cac352862b06aa1cec2d08721005e0ecc3df402f80b6017c345801d0d4a1abc19686610c560d5439d85a10e421cac0c6801d096600bc1d7808a80bf00742b5405d8e0203f4057405b865a0074315806b09660dc406b805b04d6017423281c50446017c04e85c70b8a1734292874509ce131c3b581d3030203ec3198213023604cc0a280770a1a13bc044405f812a1b7435a85c708120cf202ec32d003a18ac331866906aa00b404e405b81ae1a4c32f86950d2e1a3423284310812016c2db818d075e00ba020c15d080d00f6067807d066a0cbc048835e805b1c8c046401d80d200743e286f5065a19bc34286ed0cae1b242ce85290b8e00f200ec01d065a000c392808d0b421c8429380730ce61abc36680b100ca212a00ec32d00061c9404685a309ce) (ReplayFast.packedGroup 5 0x1f5c15b807f027604dc060400180060a3405d8001001e175433686730cca19141a9836b0b421c843a880f100220e941df81ad013e00fc066833a802319b4332864506d6168439080f10ea2149c2d184db06a6175432e803b0122028402581ed0396144c2af8663056e008438d81eb02b2056c3eb813b026e0304335400f8002002c05d800f0de2196c2f686cd06a60dac2d185a90b421cbc29187b70aae149c3a880af0d121afc0e180a10812021c1c680eb02b2004404f8043016e040a008c6f1081217b41e986370dd603b416282e30ffe0b9c21787d50585003e00080bb001e1c9402f846d0b421d440088025081219e4325803f0d6100463638655007e1a0a007c28d0022005405d872508da1684293872101c2070c2d1872f015e136c29180a900be0074204864b0d621adc42480a10b3a021c078841b0ef61524007838d026e018200ec0bb08da1684390803b0a4e03842d1872f015e16a43db852300be036400e802b084a0c7c2228035042d00ae05a802a803b00ec05d86b71092106c2a4801d05c6205200ac011001602ec392846d0b461cbc05785a90f6e017c33c840907a61c0c34080ed014e10c43ff80d0802302ec2f380fd0d8e195423680a90b461684397852309b61c8429387510d06070c05080e10b3a02640438093071a05643eb808b078e07b4025820703b2146405a815b034604ec04b86e4800302ec00085d50cda19cc332865d0cc604c41a784090b46168405f852f0e421d4401d80910396157c0168043035a20e4410806b02e5000600580bb00221bc42f686bf0d121b3420481c302620d3c00f85a30b521684397852f00021edc2938751015e00a41928043016e036c00a80b5006e01142a9855f09f2012410381a90f361f6c05184470b36031c24482a50101004605d8011005a00bc005820d025602ec1ae818b004e0df41d087951086106413280ed0eb61024424402786ba009a012c46b004a010c2d185a10cf604f439787210ea20c9405780f70ac2037c05a8030805f013420480250bb200ba026c6790d62033c346402f88d600940d68674805b00a4005402b8a3a037401580e100760292015c70302161a02014c20d02f211d402b81bf070d004605d85e701fa1b1c23685a30b421cbc39085270d0600a401681c1002100a605d80fd01521a5c005835d02f2009e23a832f00b205740a587a905660232012c1c308d6007c2d185a10e5e148c3908527015e004c01d80e101cd004607b80888017000c005807d00e201b414680bb002e1c0402e80bd08da16842d587210a4e1d443d2808b085e019c0f38801005602ac017400b80061c0400b80bb08da)) (q (ReplayFast.packedGroup 4 0x11b42008419007100360058005000218ac05d846b0b461d143978523011e004c037400b800a08c4000862b0176179c30886830456070c07c809b0a4a14a43a28139033a1dbc03c846d0a8202b401e400580021aa400580010c5602ec23585a30d521cbc2d085270e42176c04186af0cee00ec07080ff0d4a1a842ba80048017102434f40058002022c41e83af02f206540c982ed00660fba000c003001a001400580010dea1bb403d80bb0d0a1b2419283bf0d76015441e85c70b8a15a439780e90cae009c1be85490dcd003600280010dea19bc03d86990d920efc0068684800b000400586f500aa00141e98001005205e435d8725001e0ebc0ca80cb05520c540c7804101a9003e32b868500aa1b9c03d81b70dda19bc2f480bb0ef61f8407985c70b8a08dc2b484db01a203a416e845d00b5001600086f50cde01ec34c80050d09002e00086df0dda1aec19086f50cde17a403d828d0d92142430e86850386002c3ba85c70b8a172c29485690e5e1e940bb80af07ca0c7400c84150142011c07581168017000402a86f48003000402e80bb00e201a403381310b421c84005883900fd002e05d800100e2017403381310b4201a41a780bf00ea149c005807d0e42038401d804b0a26081c29c87510b46136c0148073018a0324050815902b6) (ReplayFast.packedGroup 3 0x88130f66082c06182f70012001c01181990f5d000600180050dea001436486ed00021aac33785e900f602ec34287c501f208ac2928529003609bc2a185410e5e1c8404e8175015e03c406b842501ca040a002c003000a19b411680050ce6000405d846b0b421c8403a814f00a100160028071000218ac05d8067081211ac2d0872100d201f4038800100ee09c4416807e800b003400580010c56001411880bb0bda005c35f86cd0d120f4c204834f0386034c00f82290172029c21282c501b604d4032400d8de2002e000862b000a02ec005800d081219e42ee81c304e20f140f987450286)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2361620 : (runProg 6 (evenMask 217) (s2361620,get4 s2361620 0) p2361620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h64 h84 h100 h106 h114 h115 h117 h120 h123
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u91 := (R u123 (R u121 (R u115 Z3040 115) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2361620 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1388,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3962⟩,⟨(R u65 Z399 65),Z1555,(R u57 Z3122 57),(R (R Z4072 u91 91) u117 117)⟩,⟨(R u7 Z695 7),(R u7 Z1968 7),Z3470,(R u7 Z695 7)⟩,⟨(R u6 Z1069 6),Z2332,Z3761,(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1481,Z2761,Z3990⟩,⟨Z484,(R u1 Z1653 1),Z3227,(R Z4092 u107 107)⟩,⟨Z763,Z2028,Z3563,Z763⟩,⟨(R u7 Z1120 7),(R u106 Z2366 106),Z3858,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z279 70),Z1505,(R (R (R Z2856 u117 117) u120 120) u127 127),(R Z4013 u127 127)⟩,⟨Z580,Z1816,Z3331,(R Z4123 u107 107)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z2194 u59 59),Z3614,(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1213 u120 120),Z2395,Z3880,(R Z1213 u120 120)⟩⟩,⟨⟨Z315,Z1526,(R (R u57 Z2929 57) u59 59),Z4050⟩,⟨(R u6 Z647 6),(R u6 Z1918 6),Z3388,Z4145⟩,⟨(R u84 Z983 84),Z2276,Z3674,(R u84 Z983 84)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2458 u64 64),Z3921,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1413,Z2664,(R Z3973 u124 124)⟩,⟨(R Z443 u42 42),(R (R Z1585 u91 91) u127 127),Z3178,(R (R Z4076 u91 91) u127 127)⟩,⟨(R u7 Z706 7),Z1979,Z3488,(R u7 Z706 7)⟩,⟨(R u6 Z1076 6),Z2343,Z3803,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1490,(R u114 Z2796 114),(R Z3996 u107 107)⟩,⟨(R (R Z526 u91 91) u107 107),(R u65 Z1679 65),(R (R Z3234 u59 59) u64 64),(R Z4098 u120 120)⟩,⟨Z781,(R u57 Z2080 57),Z3575,Z781⟩,⟨(R u7 Z1129 7),Z2371,Z3862,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 Z296 7),Z1511,(R Z2883 u64 64),Z4018⟩,⟨(R Z602 u5 5),Z1825,Z3341,(R (R Z4129 u107 107) u124 124)⟩,⟨(R u84 Z873 84),Z2228,Z3619,(R u84 Z873 84)⟩,⟨(R u57 Z1231 57),Z2401,Z3884,(R u57 Z1231 57)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1537,(R (R Z3073 u59 59) u64 64),Z4055⟩,⟨(R u70 Z661 70),(R u6 Z1925 6),Z3412,(R Z4160 u117 117)⟩,⟨Z1004,Z2291,Z3719,Z1004⟩,⟨(R Z1345 u59 59),Z2464,(R Z3933 u124 124),(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1428,Z2723,Z3980⟩,⟨(R u106 Z460 106),(R Z1610 u64 64),Z3198,Z4081⟩,⟨(R u71 Z729 71),(R u71 Z1997 71),Z3501,(R u71 Z729 71)⟩,⟨(R u70 Z1093 70),(R u106 Z2356 106),Z3826,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z162 u20 20),Z1494,Z2808,(R Z4005 u117 117)⟩,⟨Z533,(R u114 (R u106 Z1727 106) 114),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z4103 u100 100) u107 107)⟩,⟨(R u1 Z795 1),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3596,(R u1 Z795 1)⟩,⟨Z1163,Z2383,Z3868,Z1163⟩⟩,⟨⟨(R u71 Z303 71),Z1516,(R u57 Z2916 57),Z4024⟩,⟨Z618,Z1869,Z3375,(R Z4135 u117 117)⟩,⟨(R u84 Z882 84),Z2232,Z3641,(R u84 Z882 84)⟩,⟨Z1291,(R (R Z2434 u107 107) u127 127),Z3900,Z1291⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1541,(R (R Z3077 u59 59) u64 64),Z4061⟩,⟨(R u70 Z676 70),(R u70 Z1940 70),Z3425,(R (R Z4164 u120 120) u127 127)⟩,⟨(R Z1025 u5 5),Z2302,Z3743,(R Z1025 u5 5)⟩,⟨Z1375,Z2483,Z3943,Z1375⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1476 u89 89) u125 125),Z2753,(R Z3986 u91 91)⟩,⟨Z474,Z1636,(R (R Z3206 u122 122) u125 125),(R Z4087 u124 124)⟩,⟨Z749,(R u71 Z2004 71),Z3524,Z749⟩,⟨(R u70 Z1103 70),(R u106 Z2361 106),Z3830,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z272 70),Z1500,Z2815,(R Z4009 u124 124)⟩,⟨Z574,Z1751,Z3319,(R (R Z4109 u100 100) u120 120)⟩,⟨(R u1 Z806 1),Z2185,Z3606,(R u1 Z806 1)⟩,⟨(R Z1184 u20 20),Z2390,Z3876,(R Z1184 u20 20)⟩⟩,⟨⟨(R u71 Z311 71),Z1520,(R u57 Z2924 57),Z4030⟩,⟨Z633,(R (R Z1901 u69 69) u117 117),Z3382,(R Z4139 u127 127)⟩,⟨Z898,Z2242,Z3658,Z898⟩,⟨Z1295,Z2439,(R Z3909 u91 91),Z1295⟩⟩,⟨⟨(R u1 Z376 1),Z1549,(R u57 Z3112 57),(R (R Z4065 u91 91) u100 100)⟩,⟨Z686,(R u70 Z1951 70),Z3441,Z686⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R Z2327 u105 105) u125 125),Z3757,(R (R Z1053 u69 69) u117 117)⟩,⟨Z1381,(R u57 Z2505 57),Z3953,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1391,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3963⟩,⟨(R (R Z417 u89 89) u105 105),Z1560,(R u57 Z3123 57),(R (R Z4073 u91 91) u120 120)⟩,⟨(R u7 Z700 7),(R u7 Z1973 7),Z3471,(R u7 Z700 7)⟩,⟨(R u6 Z1071 6),Z2333,Z3762,(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1482,Z2762,(R Z3991 u100 100)⟩,⟨Z490,(R u1 Z1656 1),Z3231,Z4093⟩,⟨Z771,(R (R Z2060 u100 100) u120 120),Z3564,Z771⟩,⟨(R u7 Z1122 7),(R u106 Z2367 106),Z3859,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1508,Z2860,(R Z4014 u127 127)⟩,⟨Z590,Z1820,Z3333,(R Z4124 u107 107)⟩,⟨Z845,(R Z2195 u59 59),Z3615,Z845⟩,⟨(R u57 Z1220 57),Z2396,Z3881,(R u57 Z1220 57)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1528,(R u57 Z2947 57),(R Z4051 u100 100)⟩,⟨(R u6 Z648 6),(R u6 Z1920 6),Z3390,(R Z4146 u127 127)⟩,⟨(R (R u84 Z999 84) u116 116),Z2278,Z3680,(R (R u84 Z999 84) u116 116)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2459 u64 64),Z3922,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1415 84),Z2703,Z3975⟩,⟨(R u106 Z451 106),(R (R Z1586 u91 91) u127 127),(R Z3179 u64 64),Z4077⟩,⟨(R u71 Z714 71),(R u71 Z1988 71),Z3491,(R u71 Z714 71)⟩,⟨(R u70 Z1086 70),Z2345,Z3806,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1491,(R u114 Z2797 114),Z3998⟩,⟨Z527,(R (R Z1687 u105 105) u113 113),(R (R Z3236 u59 59) u64 64),(R Z4099 u124 124)⟩,⟨Z784,(R u57 Z2081 57),Z3578,Z784⟩,⟨(R u7 Z1130 7),(R u106 Z2372 106),Z3863,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1512,(R Z2884 u64 64),(R Z4020 u100 100)⟩,⟨Z612,Z1852,Z3352,(R Z4130 u107 107)⟩,⟨(R u114 (R u84 Z875 84) 114),Z2229,Z3620,(R u114 (R u84 Z875 84) 114)⟩,⟨(R u57 Z1232 57),Z2404,Z3885,(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1538,(R (R Z3074 u59 59) u64 64),(R Z4058 u117 117)⟩,⟨(R u70 Z664 70),Z1926,Z3415,(R (R Z4161 u117 117) u127 127)⟩,⟨Z1013,Z2297,Z3722,Z1013⟩,⟨(R Z1346 u59 59),Z2467,Z3935,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1450,Z2724,Z3983⟩,⟨(R u106 Z463 106),(R Z1612 u64 64),Z3199,Z4082⟩,⟨(R u71 Z732 71),(R u71 Z1999 71),Z3505,(R u71 Z732 71)⟩,⟨(R u70 Z1099 70),Z2357,Z3827,(R u70 Z1099 70)⟩⟩,⟨⟨(R Z189 u100 100),Z1496,Z2809,(R Z4006 u117 117)⟩,⟨Z550,(R u114 (R u106 Z1736 106) 114),(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z4104 u100 100)⟩,⟨(R u1 Z798 1),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3598,(R u1 Z798 1)⟩,⟨Z1167,Z2385,Z3873,Z1167⟩⟩,⟨⟨(R u71 Z308 71),Z1517,(R u57 Z2917 57),(R Z4027 u117 117)⟩,⟨Z622,(R Z1874 u5 5),Z3376,(R Z4136 u120 120)⟩,⟨(R u114 (R u84 Z884 84) 114),Z2233,Z3644,(R u114 (R u84 Z884 84) 114)⟩,⟨Z1292,Z2435,Z3903,Z1292⟩⟩,⟨⟨Z368,Z1543,(R u57 Z3106 57),(R Z4062 u127 127)⟩,⟨(R u70 Z677 70),(R u70 Z1941 70),Z3432,(R Z4165 u124 124)⟩,⟨(R Z1027 u5 5),Z2306,Z3746,(R Z1027 u5 5)⟩,⟨Z1376,Z2485,Z3947,Z1376⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1477 u89 89) u125 125),Z2755,Z3987⟩,⟨Z475,Z1639,(R (R Z3207 u122 122) u125 125),Z4088⟩,⟨Z755,Z2017,Z3545,Z755⟩,⟨(R u7 Z1113 7),(R u106 Z2362 106),Z3831,(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 Z273 70),Z1502,Z2820,(R Z4010 u124 124)⟩,⟨Z576,(R Z1769 u51 51),Z3320,(R (R Z4110 u100 100) u124 124)⟩,⟨(R u1 Z808 1),Z2188,Z3610,(R u1 Z808 1)⟩,⟨(R Z1189 u20 20),Z2392,Z3877,(R Z1189 u20 20)⟩⟩,⟨⟨(R u71 Z312 71),Z1522,(R u57 Z2925 57),(R Z4031 u127 127)⟩,⟨(R u6 Z635 6),(R u6 Z1909 6),Z3384,(R Z4142 u117 117)⟩,⟨(R (R Z921 u20 20) u51 51),Z2243,Z3661,(R (R Z921 u20 20) u51 51)⟩,⟨Z1312,Z2442,Z3913,Z1312⟩⟩,⟨⟨(R u1 Z386 1),Z1550,(R u57 Z3116 57),(R (R Z4067 u91 91) u107 107)⟩,⟨(R u7 Z688 7),Z1952,Z3443,(R u7 Z688 7)⟩,⟨Z1057,(R (R Z2328 u105 105) u125 125),Z3758,Z1057⟩,⟨Z1382,(R u57 Z2506 57),(R Z3955 u100 100),Z1382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z3969 u117 117)⟩,⟨Z421,Z1562,(R u57 Z3124 57),(R (R Z4074 u91 91) u124 124)⟩,⟨(R u7 Z703 7),(R u7 Z1977 7),Z3472,(R u7 Z703 7)⟩,⟨(R u6 Z1073 6),Z2337,Z3763,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1485,Z2767,(R Z3992 u100 100)⟩,⟨Z493,(R u1 Z1659 1),(R (R Z3232 u59 59) u64 64),Z4094⟩,⟨Z775,(R u57 Z2076 57),Z3566,Z775⟩,⟨(R u7 Z1124 7),(R u106 Z2368 106),Z3860,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 Z292 7),Z1509,(R Z2880 u64 64),Z4016⟩,⟨Z599,Z1823,Z3337,(R (R Z4127 u107 107) u117 117)⟩,⟨(R (R Z868 u20 20) u50 50),(R Z2196 u59 59),Z3616,(R (R Z868 u20 20) u50 50)⟩,⟨(R u57 Z1223 57),Z2398,Z3882,(R u57 Z1223 57)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1534,(R u57 Z2950 57),(R Z4053 u107 107)⟩,⟨(R u6 Z651 6),(R u6 Z1921 6),Z3403,(R (R Z4158 u117 117) u120 120)⟩,⟨(R (R u84 Z1000 84) u116 116),Z2283,Z3686,(R (R u84 Z1000 84) u116 116)⟩,⟨Z1328,(R Z2460 u64 64),(R Z3929 u117 117),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1418 84),Z2721,(R Z3977 u127 127)⟩,⟨(R u106 Z454 106),Z1587,(R Z3180 u64 64),(R Z4078 u100 100)⟩,⟨(R u71 Z726 71),(R u71 Z1993 71),Z3495,(R u71 Z726 71)⟩,⟨(R u70 Z1089 70),(R Z2351 u42 42),Z3823,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1492,(R (R Z2803 u117 117) u120 120),Z3999⟩,⟨Z531,Z1693,Z3306,Z4100⟩,⟨Z786,(R u106 Z2161 106),Z3579,Z786⟩,⟨(R u71 Z1153 71),(R u106 Z2374 106),Z3864,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z301 71),Z1513,(R Z2885 u64 64),(R Z4022 u107 107)⟩,⟨Z613,Z1860,Z3372,(R (R Z4131 u107 107) u127 127)⟩,⟨(R u114 Z878 114),Z2230,Z3633,(R u114 Z878 114)⟩,⟨Z1269,Z2410,Z3886,Z1269⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1539,(R (R Z3075 u59 59) u64 64),(R Z4059 u120 120)⟩,⟨(R u70 Z667 70),(R u70 Z1935 70),Z3417,(R (R Z4162 u120 120) u124 124)⟩,⟨Z1019,Z2299,Z3735,Z1019⟩,⟨(R Z1347 u59 59),Z2478,(R Z3937 u127 127),(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1451,Z2725,Z3984⟩,⟨(R u106 Z466 106),Z1634,Z3200,(R Z4085 u117 117)⟩,⟨Z739,(R u71 Z2000 71),Z3519,Z739⟩,⟨(R u70 Z1100 70),Z2358,Z3828,(R u70 Z1100 70)⟩⟩,⟨⟨(R u6 Z261 6),Z1497,Z2810,(R Z4007 u120 120)⟩,⟨Z551,Z1746,Z3317,(R Z4105 u100 100)⟩,⟨(R u1 Z802 1),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3602,(R u1 Z802 1)⟩,⟨Z1172,Z2388,Z3874,Z1172⟩⟩,⟨⟨(R u71 Z309 71),Z1518,(R u57 Z2918 57),(R Z4028 u120 120)⟩,⟨Z625,(R Z1875 u5 5),Z3378,(R Z4137 u124 124)⟩,⟨(R u114 (R u84 Z886 84) 114),Z2240,Z3652,(R u114 (R u84 Z886 84) 114)⟩,⟨Z1293,Z2436,Z3907,Z1293⟩⟩,⟨⟨(R u1 Z370 1),Z1544,(R u57 Z3110 57),(R Z4063 u91 91)⟩,⟨(R u70 Z679 70),(R u70 Z1947 70),Z3434,(R (R Z4166 u124 124) u127 127)⟩,⟨Z1035,(R (R Z2323 u105 105) u125 125),Z3749,Z1035⟩,⟨Z1378,Z2486,Z3948,Z1378⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1479 u89 89) u125 125),Z2756,Z3988⟩,⟨Z480,Z1640,(R (R Z3209 u122 122) u125 125),(R Z4089 u127 127)⟩,⟨Z758,Z2022,Z3546,Z758⟩,⟨(R u7 Z1116 7),Z2363,Z3835,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1503,Z2821,Z4011⟩,⟨Z578,(R (R Z1794 u100 100) u107 107),Z3321,(R Z4111 u100 100)⟩,⟨(R u65 Z824 65),(R Z2191 u59 59),Z3611,(R u65 Z824 65)⟩,⟨(R u84 Z1194 84),Z2393,Z3878,(R u84 Z1194 84)⟩⟩,⟨⟨(R u71 Z313 71),Z1523,(R u57 Z2926 57),(R Z4048 u91 91)⟩,⟨(R u6 Z642 6),(R u6 Z1914 6),Z3385,(R Z4143 u120 120)⟩,⟨(R u115 (R u84 Z928 84) 115),(R u106 Z2262 106),Z3663,(R u115 (R u84 Z928 84) 115)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2448,(R Z3915 u100 100),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z391,Z1552,(R u57 Z3117 57),(R Z4068 u91 91)⟩,⟨(R u7 Z691 7),Z1958,Z3445,(R u7 Z691 7)⟩,⟨(R u6 Z1060 6),Z2329,Z3759,(R u6 Z1060 6)⟩,⟨Z1385,(R u114 Z2586 114),(R Z3959 u107 107),Z1385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u84 Z1412 84),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R Z3971 u120 120)⟩,⟨Z433,Z1563,Z3158,(R Z4075 u91 91)⟩,⟨(R u7 Z704 7),(R u7 Z1978 7),Z3473,(R u7 Z704 7)⟩,⟨(R u6 Z1074 6),Z2339,Z3801,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1488,Z2768,(R Z3995 u107 107)⟩,⟨Z496,(R u65 Z1673 65),(R (R Z3233 u59 59) u64 64),(R Z4097 u117 117)⟩,⟨Z777,(R u57 Z2078 57),Z3572,Z777⟩,⟨(R u7 Z1127 7),Z2369,Z3861,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 Z295 7),Z1510,(R Z2881 u64 64),(R Z4017 u91 91)⟩,⟨(R Z601 u5 5),Z1824,Z3339,(R (R Z4128 u107 107) u120 120)⟩,⟨(R u84 Z872 84),Z2223,Z3618,(R u84 Z872 84)⟩,⟨(R u57 Z1229 57),Z2399,Z3883,(R u57 Z1229 57)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1535,(R u57 Z2953 57),Z4054⟩,⟨(R u6 Z653 6),(R u6 Z1923 6),Z3405,(R (R Z4159 u117 117) u124 124)⟩,⟨(R (R u84 Z1003 84) u116 116),Z2285,Z3716,(R (R u84 Z1003 84) u116 116)⟩,⟨(R Z1344 u59 59),(R Z2461 u64 64),(R Z3931 u120 120),(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1424 u91 91) u124 124),Z2722,Z3979⟩,⟨(R u106 Z457 106),(R Z1609 u64 64),(R Z3181 u64 64),(R Z4080 u107 107)⟩,⟨(R u71 Z727 71),(R u71 Z1994 71),Z3498,(R u71 Z727 71)⟩,⟨(R u70 Z1091 70),(R Z2354 u42 42),Z3825,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1493,Z2806,Z4000⟩,⟨Z532,(R (R Z1718 u42 42) u50 50),(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z4101 u127 127)⟩,⟨Z792,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3591,Z792⟩,⟨(R u71 Z1156 71),Z2382,Z3866,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z302 71),Z1514,(R u57 Z2915 57),Z4023⟩,⟨Z616,Z1866,Z3373,Z4132⟩,⟨(R u114 Z880 114),Z2231,Z3635,(R u114 Z880 114)⟩,⟨Z1290,(R (R Z2433 u107 107) u127 127),Z3895,Z1290⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1540,(R Z3076 u59 59),(R Z4060 u124 124)⟩,⟨(R u70 Z668 70),(R u70 Z1938 70),Z3418,(R Z4163 u120 120)⟩,⟨Z1022,Z2301,Z3737,Z1022⟩,⟨(R Z1348 u59 59),Z2482,Z3940,(R Z1348 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1453,Z2726,(R Z3985 u91 91)⟩,⟨Z468,Z1635,(R (R Z3205 u122 122) u125 125),(R Z4086 u120 120)⟩,⟨Z746,(R u71 Z2002 71),Z3521,Z746⟩,⟨(R u70 Z1102 70),(R u106 Z2360 106),Z3829,(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1499,Z2814,(R Z4008 u120 120)⟩,⟨Z552,Z1748,Z3318,(R (R Z4108 u100 100) u117 117)⟩,⟨(R u1 Z804 1),Z2177,Z3603,(R u1 Z804 1)⟩,⟨Z1178,Z2389,Z3875,Z1178⟩⟩,⟨⟨(R u71 Z310 71),Z1519,(R u57 Z2923 57),(R Z4029 u124 124)⟩,⟨(R Z627 u69 69),Z1889,Z3380,Z4138⟩,⟨(R u114 Z889 114),Z2241,Z3656,(R u114 Z889 114)⟩,⟨Z1294,Z2437,Z3908,Z1294⟩⟩,⟨⟨(R u1 Z373 1),Z1547,(R u57 Z3111 57),(R Z4064 u91 91)⟩,⟨Z682,(R u70 Z1950 70),Z3437,(R Z4167 u127 127)⟩,⟨Z1041,(R (R Z2325 u105 105) u125 125),Z3756,Z1041⟩,⟨Z1379,Z2487,(R Z3949 u91 91),Z1379⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1480 u89 89) u125 125),Z2757,Z3989⟩,⟨Z481,(R u1 Z1644 1),(R Z3210 u122 122),(R Z4090 u100 100)⟩,⟨Z760,Z2023,Z3550,Z760⟩,⟨(R u7 Z1118 7),Z2365,Z3854,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1504,(R Z2829 u51 51),Z4012⟩,⟨Z579,Z1805,Z3328,(R (R Z4112 u100 100) u127 127)⟩,⟨(R u65 Z830 65),(R Z2193 u59 59),Z3613,(R u65 Z830 65)⟩,⟨(R u84 Z1200 84),Z2394,Z3879,(R u84 Z1200 84)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1525,(R u57 Z2928 57),Z4049⟩,⟨(R u6 Z644 6),(R u6 Z1915 6),Z3386,(R Z4144 u124 124)⟩,⟨(R u115 Z937 115),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3670,(R u115 Z937 115)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2456 u64 64),(R Z3919 u107 107),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1553,(R u57 Z3118 57),(R Z4069 u91 91)⟩,⟨(R u7 Z694 7),(R u7 Z1967 7),Z3446,(R u7 Z694 7)⟩,⟨(R u6 Z1063 6),Z2331,Z3760,(R u6 Z1063 6)⟩,⟨Z1387,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3961,Z1387⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2361620 ok2361620)
