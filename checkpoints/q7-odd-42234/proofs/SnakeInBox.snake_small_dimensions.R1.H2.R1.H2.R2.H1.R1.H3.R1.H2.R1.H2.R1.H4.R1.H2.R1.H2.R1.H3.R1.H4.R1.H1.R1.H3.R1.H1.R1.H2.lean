import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s1473396 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 128657088397396) (lf 141841429446674) (lf 141841429446674)) (lf 132503030849709) (lf 123709622493385) (lf 1908953)) (node (lf 84628054252196339615170568) (lf 68723570860061) (lf 9298167940976408625308) (lf 3195149)) (node (lf 53328528777241) (lf 13826064583) (lf 1612349146718289990) (lf 3375445)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 647199) (lf 138554169589866) (lf 647199) (lf 647199)) (lf 93091568007182266614972436) (lf 122610379350171) (lf 8255266875)) (node (lf 120407194837147) (lf 1135011022027194524) (lf 123160269275294) (lf 3277083)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 132506789388489) (lf 3342685)) (node (lf 837765199746654370) (lf 132506252353743) (lf 132507192090831) (lf 98967321215016))) (node (node (lf 84672462880915) (lf 1396146674166186006) (lf 68725718605901) (lf 139104060407996)) (node (lf 10805813403) (lf 13624729795) (lf 141302345375905) (lf 3375413)) (node (lf 125905692565667) (lf 129207314768067) (lf 131407411765419) (lf 3457383)) (node (lf 12685025453) (lf 46734814781461) (lf 141303419347177) (lf 123157382692916))) (node (node (lf 954848893111279762) (lf 94905178124558541550665754) (lf 139103053766869) (lf 17248952545)) (node (lf 4228112411) (lf 125908377215173) (lf 107598382910851810972958756) (lf 3178813)) (node (lf 385063) (lf 14832738501) (lf 68726792429613) (lf 3506547)) (node (lf 11879702695) (lf 1540282755513466950) (lf 1007715) (lf 1785946)))) (node (node (node (node (lf 13020446866) (lf 125358956118106) (lf 13020446866) (lf 13020446866)) (lf 131953275027628) (lf 119311307448473) (lf 17248886969)) (node (lf 101715631349897) (lf 11658900734477227884572) (lf 6510338127) (lf 3326221)) (node (lf 123705863938201) (lf 40136939708425) (lf 1612349146315407398) (lf 3490133)) (node (lf 8560118009301034107016) (lf 1712209) (lf 8855504637150434525356) (lf 92369177608216))) (node (node (lf 1695903) (lf 101716973625493) (lf 999920078253801626) (lf 68726792364093)) (node (lf 120407194820755) (lf 4228341791) (lf 106390194929471084095537232) (lf 3178789)) (node (lf 1351717) (lf 8560262142083443769480) (lf 16175145161) (lf 3440993)) (node (lf 1417261) (lf 1008921229322191048) (lf 131957436039342) (lf 116559507521576))) (node (node (lf 46732801187861) (lf 3825639465) (lf 53332555767837) (lf 1720445434587889726)) (node (lf 10805813397) (lf 46734412161093) (lf 9445746397716005126304) (lf 3506485)) (node (lf 125906229469349) (lf 5436448837) (lf 129758144315562) (lf 3441003)) (node (lf 15906349229) (lf 102762974708232082422267924) (lf 141303419314385) (lf 138550545711156))) (node (node (lf 1237015) (lf 105016045559963) (lf 123709890928845) (lf 3195139)) (node (lf 6375858207) (lf 1026937276696404162) (lf 130307766132933) (lf 3547567)) (node (lf 11678310562) (lf 6376005711) (lf 132507057873101) (lf 3187075)) (node (lf 12819226795) (lf 1540282755110715414) (lf 811059) (lf 1966192)))) (node (node (node (node (lf 13423018121) (lf 125359358771296) (lf 13423018121) (lf 13423018121)) (lf 3959857203) (lf 15101272217) (lf 1024123)) (node (lf 7969822190145161576584) (lf 139100906021037) (lf 6510338079) (lf 3260687)) (node (lf 123156108116120) (lf 99135754527527676485861384) (lf 7047258153) (lf 3424599)) (node (lf 129204361732267) (lf 62127843418185) (lf 1957999) (lf 109961363914776))) (node (node (lf 1543675923) (lf 101167217803412) (lf 122060489179290) (lf 114852675792889672121417788)) (node (lf 981871590655615122) (lf 12819316894) (lf 123710025212065) (lf 3424553)) (node (lf 55528357437477) (lf 58829979607107) (lf 1080992018976014504) (lf 3391845)) (node (lf 4094009381) (lf 696403) (lf 111225898279995991999184944) (lf 128654135607336))) (node (node (lf 99516339626131) (lf 101716973658265) (lf 68725718556701) (lf 2105473)) (node (lf 14832345237) (lf 11953940561512800755778) (lf 7181475939) (lf 3424567)) (node (lf 1026919682362613922) (lf 7315628109) (lf 68727060930667) (lf 3408241)) (node (lf 4228259887) (lf 120960776315076) (lf 8892402629997261095088) (lf 119859250413626))) (node (node (lf 2080563219) (lf 104466222637210) (lf 139103322218653) (lf 3350935)) (node (lf 14966595743) (lf 4899528771) (lf 129757943210180) (lf 3408201)) (node (lf 89464347826474012186542088) (lf 7449731143) (lf 130307900350637) (lf 3416479)) (node (lf 16040583343) (lf 5973385241) (lf 8389566549) (lf 123158724870216)))) (node (node (node (node (lf 1679517) (lf 128658162139236) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 52233044189211) (lf 1007723)) (node (lf 50031738707987) (lf 851282596235411612) (lf 778319) (lf 3277077)) (node (lf 6644080675) (lf 114912455598217) (lf 62129454227529) (lf 3359067)) (node (lf 102816082649251) (lf 12396716465226540220488) (lf 7584210991) (lf 125354526933016))) (node (node (lf 82814444134824463330082835) (lf 3422871575) (lf 68725987057755) (lf 141304224522429)) (node (lf 4093911069) (lf 5033730115) (lf 141302345490593) (lf 3195179)) (node (lf 95119098552483) (lf 129206375243971) (lf 109412288176133265261609002) (lf 3539301)) (node (lf 11611234469) (lf 745555) (lf 132507192107217) (lf 1474612))) (node (node (lf 117108525703317) (lf 101716906541208) (lf 123709890977997) (lf 70926889525345)) (node (lf 2214846487) (lf 125907840311491) (lf 1876069) (lf 3359035)) (node (lf 2751782947) (lf 15906480331) (lf 62129722662957) (lf 3359091)) (node (lf 4228243495) (lf 990910679573102740) (lf 1007733) (lf 131953878499386))) (node (node (lf 10201784466) (lf 33539064504365) (lf 8265136760400524181660) (lf 3514795)) (node (lf 12819095703) (lf 581699) (lf 129757741613220) (lf 3162443)) (node (lf 97318121808009) (lf 16040730831) (lf 132507057823949) (lf 3539325)) (node (lf 62125695672361) (lf 53332287332425) (lf 7852433461) (lf 138551887888456))))) (node (node (node (node (node (lf 1335443) (lf 131955623329876) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 15101272277) (lf 1908921)) (node (lf 101715094462601) (lf 68723570810925) (lf 1826911) (lf 3244301)) (node (lf 1297054836638056472) (lf 13826056386) (lf 1612349146718289958) (lf 3391829)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 139104127590573) (lf 3473791))) (node (node (node (lf 647215) (lf 138554572243056) (lf 647215) (lf 647215)) (lf 93091568025196665124454420) (lf 121510733373595) (lf 8255135803)) (node (lf 102814874558611) (lf 1564735) (lf 122610177917086) (lf 3178785)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 15638241481) (lf 3318163)) (node (lf 1053937981860438178) (lf 123709085556937) (lf 132507192090799) (lf 102265856147496))) (node (node (lf 1220629) (lf 1396149973103722518) (lf 68725718605853) (lf 8657952863)) (node (lf 10537361557) (lf 111063963566275) (lf 9445746397716005191888) (lf 3391797)) (node (lf 125906229436579) (lf 981897982156300482) (lf 130857723322570) (lf 3506535)) (node (lf 15906250925) (lf 51133264076821) (lf 132507057856721) (lf 125356405981236))) (node (node (lf 954862087250813074) (lf 94905178124558541550600218) (lf 121510733455517) (lf 141304157569248)) (node (lf 6375596059) (lf 125908377247941) (lf 107598678058756990325784612) (lf 3277117)) (node (lf 96218610196643) (lf 15906480325) (lf 110016382146554406048989228) (lf 3539315)) (node (lf 12819243183) (lf 1540282755513466902) (lf 1007699) (lf 1835104)))) (node (node (node (node (lf 40134926082057) (lf 128657491050586) (lf 40134926082057) (lf 40134926082057)) (lf 131953275027624) (lf 14564368537) (lf 17248755897)) (node (lf 6789122479188201341064) (lf 103916399665325) (lf 794719) (lf 3162383)) (node (lf 88521290514584) (lf 99135754527527676485877828) (lf 1908841) (lf 3539285)) (node (lf 1400875) (lf 53331750412361) (lf 9298240007368015970476) (lf 98966247473176))) (node (node (lf 1695919) (lf 103915996881045) (lf 122060556427418) (lf 114852675792889672658419804)) (node (lf 120409073901723) (lf 516143) (lf 106390194929471084095537184) (lf 3227941)) (node (lf 29139809902627) (lf 8560262142083443753096) (lf 16175145129) (lf 3490145)) (node (lf 3020251173) (lf 1080978823360118984) (lf 131407344681134) (lf 119858042454056))) (node (node (lf 10182981046451145187346) (lf 3825639449) (lf 68725987057741) (lf 1720445434587758654)) (node (lf 12684894365) (lf 55530505183301) (lf 9445746397715736690848) (lf 3522869)) (node (lf 125906229502117) (lf 6241787981) (lf 130857655943338) (lf 3342701)) (node (lf 8707709976289488486564) (lf 102762974726246480931749908) (lf 141303419117745) (lf 1523770))) (node (node (lf 1677910035) (lf 103916399583387) (lf 139103322218709) (lf 3219847)) (node (lf 10805829787) (lf 1026937276964839618) (lf 130307766132901) (lf 3178821)) (node (lf 1384489) (lf 7449747535) (lf 132507057873069) (lf 3219847)) (node (lf 16040452267) (lf 1777753) (lf 679987) (lf 2064508)))) (node (node (node (node (lf 13423149193) (lf 128657893703776) (lf 13423149193) (lf 13423149193)) (lf 3557187619) (lf 14564270233) (lf 8389615723)) (node (lf 7969822190145161560200) (lf 139100906021021) (lf 778331) (lf 3326223)) (node (lf 1335331) (lf 128106595147973) (lf 7584161865) (lf 3473751)) (node (lf 102815948431523) (lf 62128917192781) (lf 7584211051) (lf 116558433779736))) (node (node (lf 1812111379) (lf 103366241058964) (lf 1810525) (lf 114852565098911132447113276)) (node (lf 981886983952629915) (lf 105015844126878) (lf 123710025179345) (lf 3457321)) (node (lf 55528894308389) (lf 12175256455500821782594) (lf 1925227) (lf 3424613)) (node (lf 7315234853) (lf 6107603027) (lf 111225898279995991730552880) (lf 131952670539816))) (node (node (lf 117108525670547) (lf 12416622761) (lf 105180088500219139439820828) (lf 8658067569)) (node (lf 14832607389) (lf 117111478853827) (lf 876643) (lf 3473719)) (node (lf 1026919682631049378) (lf 14027432139) (lf 68726792478821) (lf 3441009)) (node (lf 7449485359) (lf 120960776315028) (lf 9445818464107209818288) (lf 123157785346106))) (node (node (lf 188435) (lf 103366643761306) (lf 139103053717709) (lf 3416479)) (node (lf 10671579287) (lf 5302198343) (lf 129757943210148) (lf 3424585)) (node (lf 89464347826477860678582280) (lf 7449862223) (lf 139104127639757) (lf 3441021)) (node (lf 8781505959783715651750) (lf 6510288969) (lf 8389566517) (lf 125357748158536)))) (node (node (node (node (lf 1679533) (lf 131956697071716) (lf 1679533) (lf 1679533)) (lf 93089501971846011145191444) (lf 104576584825608357357961290) (lf 1007707)) (node (lf 10404368998033204142098) (lf 1135011022429913260) (lf 778271) (lf 3490073)) (node (lf 3422904355) (lf 128107668906181) (lf 62129454227497) (lf 3391835)) (node (lf 129204361715875) (lf 12396716473473078771788) (lf 909419) (lf 128653061865496))) (node (node (lf 10134659219) (lf 4228177943) (lf 51133398294605) (lf 140754468831452)) (node (lf 4093878293) (lf 6644359235) (lf 123709890961617) (lf 3309867)) (node (lf 99517145063587) (lf 129207314784459) (lf 131407546245323) (lf 3359079)) (node (lf 12684992683) (lf 680003) (lf 132507192107185) (lf 109963242962996))) (node (node (lf 117110136316053) (lf 1531963) (lf 139103322218715) (lf 17249050865)) (node (lf 4228128799) (lf 125908377182403) (lf 59930162520101) (lf 3391803)) (node (lf 3154452519) (lf 14027432133) (lf 68727060930637) (lf 3391859)) (node (lf 7449468967) (lf 5973270551) (lf 958563) (lf 138550948364346))) (node (node (lf 10604445847) (lf 33539064504349) (lf 9298167940976811344028) (lf 3547567)) (node (lf 14966579351) (lf 647239) (lf 7449944135) (lf 3178833)) (node (lf 101716705222793) (lf 13893198023) (lf 132507057823917) (lf 3359103)) (node (lf 1369121227842879528) (lf 53332287332377) (lf 2105577) (lf 119860995244116))))) (node (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 132503030833321) (lf 123709622493337) (lf 1777849)) (node (lf 119307817394325) (lf 68723570810909) (lf 6510338139) (lf 3260685)) (node (lf 123705863954589) (lf 1646665) (lf 1612345847780524070) (lf 3424597)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 9298240007368016167116) (lf 3506559))) (node (node (lf 148439304618014) (lf 93091568025198314593222676) (lf 122610245001371) (lf 2072701)) (node (lf 120407060603027) (lf 516155) (lf 1843297) (lf 3277089)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 15638241449) (lf 3375457)) (node (lf 1053944579064430763) (lf 132506252353741) (lf 131957436268750) (lf 1376296))) (node (node (lf 46732801122323) (lf 1396149972701069334) (lf 53332555767885) (lf 7449862207)) (node (lf 12684861595) (lf 1613893) (lf 8302034753247350751392) (lf 3424565)) (node (lf 99517413531813) (lf 1053955576194228418) (lf 130857723322538) (lf 3539303)) (node (lf 12684992677) (lf 102762974726248130400632900) (lf 141303419347153) (lf 128654940913716))) (node (node (lf 954862087519248530) (lf 94905178115550791936065562) (lf 139103053766861) (lf 3162371)) (node (lf 4228112407) (lf 954875284611965122) (lf 107598678076771388835266596) (lf 3309885)) (node (lf 11275657378) (lf 15906611405) (lf 132507057873125) (lf 3252619)) (node (lf 16040468655) (lf 1540279456575832086) (lf 1007667) (lf 1867876)))) (node (node (node (node (lf 110512261243017) (lf 131956025983066) (lf 110512261243017) (lf 110512261243017)) (lf 131953275011240) (lf 15101272265) (lf 15638143161)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 6510338079) (lf 3211535)) (node (lf 123156108132508) (lf 99135754527523827993837576) (lf 7584161893) (lf 3359063)) (node (lf 10994736874783114616866) (lf 62128917192783) (lf 9298226494919463764140) (lf 102264782405656))) (node (node (lf 13825851550) (lf 103366442524836) (lf 999920078253801626) (lf 114852675792889672658419772)) (node (lf 120409073868947) (lf 516127) (lf 123710025212113) (lf 3375401)) (node (lf 55528894275619) (lf 1663051) (lf 132506789159081) (lf 3514795)) (node (lf 7315234859) (lf 1080987069898670284) (lf 1974385) (lf 123156577386536))) (node (node (lf 99516071190675) (lf 3825541145) (lf 68725987057693) (lf 1720445433782452286)) (node (lf 14832378013) (lf 55531042054213) (lf 9445746396616225063072) (lf 3359031)) (node (lf 810742502202319010) (lf 7315529805) (lf 1941613) (lf 3285391)) (node (lf 1433647) (lf 121510599237829) (lf 9445818464107210014928) (lf 109963645616186))) (node (node (lf 2080579607) (lf 105015911211163) (lf 123709890928797) (lf 3227907)) (node (lf 10805829783) (lf 1026937276964864197) (lf 128108474179749) (lf 3342661)) (node (lf 26940786663461) (lf 5302214727) (lf 139104127639781) (lf 3375485)) (node (lf 12819226791) (lf 6510288981) (lf 13651140117477859147826) (lf 116561655005256)))) (node (node (node (node (lf 147339658756124) (lf 131956428636256) (lf 147339658756124) (lf 147339658756124)) (lf 3557187603) (lf 1008925627771322520) (lf 8389615707)) (node (lf 1269787) (lf 139100905971885) (lf 6376087631) (lf 3522835)) (node (lf 2617548835) (lf 119311039013061) (lf 7584161833) (lf 3490135)) (node (lf 129204227498147) (lf 62128917192777) (lf 7584211051) (lf 119856968712216))) (node (node (lf 1812127763) (lf 846777897163456660) (lf 53332555817045) (lf 114852675792886373586534460)) (node (lf 4093878299) (lf 12819218590) (lf 141302345490641) (lf 3522857)) (node (lf 55528894341157) (lf 113813212455107) (lf 59930565173291) (lf 3457381)) (node (lf 7315365933) (lf 5704933443) (lf 132507192107241) (lf 138549740404776))) (node (node (lf 117110136283283) (lf 12416622745) (lf 105181121531399715726917660) (lf 8658067553)) (node (lf 8117414157133615939732) (lf 125907571876035) (lf 811075) (lf 3506487)) (node (lf 1026919682631073957) (lf 13758980293) (lf 68727060930661) (lf 3457393)) (node (lf 3154468903) (lf 118761551593620) (lf 9445818464106941382832) (lf 125356808634426))) (node (node (lf 253975) (lf 104466155389082) (lf 139103053717661) (lf 3449251)) (node (lf 12819095707) (lf 5302198343) (lf 1062977070777794724) (lf 3457353)) (node (lf 128104447402149) (lf 14027448523) (lf 139104127639725) (lf 3473789)) (node (lf 1450033) (lf 6510288921) (lf 7852564565) (lf 128656283091016)))) (node (node (node (node (lf 13691617436) (lf 138553766936676) (lf 13691617436) (lf 13691617436)) (lf 93091568025198314593337380) (lf 104576584825608357357961242) (lf 1007675)) (node (lf 87421711769747) (lf 1135011022429913244) (lf 123710025195727) (lf 3522841)) (node (lf 6644129827) (lf 128107668971721) (lf 62129453998121) (lf 3440987)) (node (lf 129205167055019) (lf 123709085573321) (lf 909391) (lf 131951596797976))) (node (node (lf 10403094675) (lf 1396149973103820838) (lf 68725718605909) (lf 140754468831420)) (node (lf 6241361941) (lf 13356277955) (lf 141302345474257) (lf 3178801)) (node (lf 125905424130211) (lf 120410416439491) (lf 131407546245291) (lf 3408231)) (node (lf 15906218155) (lf 679955) (lf 132507192074449) (lf 116560312827956))) (node (node (lf 117110136348821) (lf 34638710399019) (lf 123709890977949) (lf 17249050849)) (node (lf 6375612447) (lf 117111747322053) (lf 107598678076773038304280644) (lf 3440955)) (node (lf 335911) (lf 14832771277) (lf 68727060930605) (lf 3424627)) (node (lf 7449600047) (lf 6376022039) (lf 958547) (lf 1638472))) (node (node (lf 10604437650) (lf 68723570860085) (lf 9298167940976811278492) (lf 3383707)) (node (lf 14966841503) (lf 113812943986883) (lf 7449894983) (lf 3211601)) (node (lf 128104984289417) (lf 14966972619) (lf 139104396091597) (lf 3383707)) (node (lf 1369155862660497452) (lf 48933972287513) (lf 2105561) (lf 123159530176596))))) (node (node (node (node (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (lf 97318457409704) (lf 14564368585) (lf 17248887001)) (node (lf 101715094446217) (lf 11658617006051033448476) (lf 6510338139) (lf 3293453)) (node (lf 123705863954585) (lf 44535120453701) (lf 1612349146718060582) (lf 3473749)) (node (lf 8560118009301034123400) (lf 8781650092566125297862) (lf 9298240007368016167084) (lf 3539327))) (node (node (lf 1433759) (lf 103916265447573) (lf 122060556427466) (lf 70926889492573)) (node (lf 120409073885339) (lf 4228341807) (lf 53332690051153) (lf 3522851)) (node (lf 93469629776035) (lf 8560262138234951729288) (lf 128108474212521) (lf 3408225)) (node (lf 1053944579064422562) (lf 132506252353737) (lf 131957436268718) (lf 109962437656616))) (node (node (lf 46732801155093) (lf 1515577) (lf 68725987057749) (lf 1720445434587889758)) (node (lf 14832345243) (lf 55531042021443) (lf 9445746397716005191840) (lf 3473717)) (node (lf 125905692598437) (lf 7315497035) (lf 1071986469458493610) (lf 3391851)) (node (lf 15906218149) (lf 102762974726248130400632852) (lf 132507057660081) (lf 131953475846196))) (node (node (lf 954862087519273109) (lf 105016045559979) (lf 139103053766813) (lf 3187075)) (node (lf 6375596055) (lf 1026932878649893058) (lf 107598678076773038304034852) (lf 3350935)) (node (lf 11678318759) (lf 8707854109071898132676) (lf 139104396091627) (lf 3449251)) (node (lf 11745452199) (lf 1540282755513368598) (lf 811091) (lf 1917034)))) (node (node (node (node (lf 11275534473) (lf 138553095848026) (lf 11275534473) (lf 11275534473)) (lf 434227) (lf 123709622395033) (lf 140753059381432)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 6510338127) (lf 3244303)) (node (lf 123156108132504) (lf 99135754527527676485877768) (lf 7047258185) (lf 3408215)) (node (lf 102816082665643) (lf 53331750395977) (lf 9298240007367613317292) (lf 1245208))) (node (node (lf 1204243) (lf 103366442524820) (lf 120960977551514) (lf 114852675792889672658288700)) (node (lf 837756402579759250) (lf 12819316910) (lf 141302345490653) (lf 3408169)) (node (lf 29140078370853) (lf 58829979623499) (lf 15638012073) (lf 3375461)) (node (lf 4094042157) (lf 1080987069898653896) (lf 111225898279995991999184976) (lf 125355600674856))) (node (node (lf 117108257235091) (lf 31339638497305) (lf 68725718556749) (lf 1720442135247568958)) (node (lf 12684861589) (lf 55531042086981) (lf 827491) (lf 3408183)) (node (lf 1026915284316102818) (lf 6241755205) (lf 62129722712165) (lf 3375473)) (node (lf 3288719399) (lf 121510330671253) (lf 9445818464107210014896) (lf 116560715481146))) (node (node (lf 204823) (lf 104466222637226) (lf 139103322218701) (lf 3326211)) (node (lf 12819112095) (lf 1630279) (lf 130307497435301) (lf 3375433)) (node (lf 89464347826477860678582308) (lf 6375989319) (lf 130307900350669) (lf 3391869)) (node (lf 16040452263) (lf 5973385289) (lf 8389566565) (lf 119860189937736)))) (node (node (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (lf 483379) (lf 1794139) (lf 8389615675)) (node (lf 50031738724379) (lf 139100905971869) (lf 6376087583) (lf 3227925)) (node (lf 2885984291) (lf 128107132035269) (lf 7047028777) (lf 3539287)) (node (lf 129205167038635) (lf 12396644407632502292552) (lf 925807) (lf 123155503644696))) (node (node (lf 5570256915) (lf 4228325399) (lf 53332555817037) (lf 141304224653533)) (node (lf 6241361947) (lf 4765294659) (lf 123710025113761) (lf 3162411)) (node (lf 10773132750418941878306) (lf 120410282221763) (lf 109412288176133265261609034) (lf 3506533)) (node (lf 11879686315) (lf 5704933395) (lf 141303419363565) (lf 102266661453876))) (node (node (lf 99516339658901) (lf 12416524441) (lf 123709890978005) (lf 8657969249)) (node (lf 1302559) (lf 117111747289283) (lf 811043) (lf 3522871)) (node (lf 1368103) (lf 14832738507) (lf 62129722662989) (lf 3482023)) (node (lf 4228243499) (lf 120960574849172) (lf 9445818463007429755056) (lf 128655343566906))) (node (node (lf 87421443301523) (lf 1548349) (lf 9298167940976811344076) (lf 3482023)) (node (lf 14966579355) (lf 598087) (lf 127558718357668) (lf 3490121)) (node (lf 128104447402121) (lf 14966989007) (lf 139104396091621) (lf 3506557)) (node (lf 62125695688745) (lf 5973286937) (lf 7852564533) (lf 131954818023496)))) (node (node (node (node (lf 385055) (lf 131957099724906) (lf 385055) (lf 385055)) (lf 93091568025198314593337364) (lf 122610379350219) (lf 8255266907)) (node (lf 102815008792731) (lf 1135011022429847708) (lf 123710025195679) (lf 3162395)) (node (lf 87650737709102135901454371) (lf 119311039013001) (lf 16175145189) (lf 3277149)) (node (lf 129205167022243) (lf 132505178595529) (lf 909359) (lf 138548666662936))) (node (node (lf 10403111059) (lf 1396149973103820822) (lf 51133398294557) (lf 140754468700348)) (node (lf 6241624093) (lf 13624713411) (lf 123709890896033) (lf 3211569)) (node (lf 99517413499043) (lf 129207314800843) (lf 130307900137643) (lf 3424615)) (node (lf 11879686309) (lf 1744981) (lf 132507191877809) (lf 119858847760436))) (node (node (lf 810733705035423890) (lf 94905178124558541550665770) (lf 121510733455565) (lf 141304224686305)) (node (lf 2080595991) (lf 125907840344261) (lf 107598678076773038304280612) (lf 3522875)) (node (lf 319523) (lf 15906513101) (lf 68726792429645) (lf 3473779)) (node (lf 11879702699) (lf 5570617367) (lf 958515) (lf 1736788))) (node (node (lf 1253401) (lf 68723570860077) (lf 9298154428528259072156) (lf 3178765)) (node (lf 8191210140627843104918) (lf 13423403202) (lf 6644359207) (lf 3342673)) (node (lf 6789194545579406164104) (lf 16040714443) (lf 139104396091565) (lf 3408255)) (node (lf 97318524526761) (lf 53332287234073) (lf 2105529) (lf 125358553464916))))))
set_option maxRecDepth 524288 in
private def p1473396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a335c6110c5919a6334800083f707ec00a866b0d7d27060ce826e937f09dc13749bd8a5e26ee209860e937300f40618064936f048c0a949b5824a09ba4d9c00d082602424d8c615087218aa4d7c06f0f2526b60ab81809357222438649a9837209ba4d3c59b0c8d26960cf826e928b16bc39dc9450e75268e1dc87fa93431dbc3a8499f85be13c235ac27504de031442145878af61ad22c2c5850036161a4cec4cf1337165c2814999842e0a9413049978032005c2c4499588c218fc158c42b084e0724062886d00390abe1588027055d264e3b98729089a18bc05c84aa93230ab424d864a931f01bc1fb83e4931b2584324498b88ea11cc00e498988de11c400e49878032006c14c4985872a164c28985510b5d260e1f68912930308c411680cf00c11d6e3ad85ec92ff147c3f2497d827a13ca48ac3f9076624524bdc0c5003925e62fc85f70ffd224e0998893125d25de062842e8d171da43454893912608724bac2bf068925ce28088c709b925c606788aa923b17b448e83e092df084410e4707878a1c1c271496d92b60f824b5c20f10a925a630985530c55259e308890492cb184431549638a1a137241ac77d106922ce45983c48e0b1d9c38247338ece1cca4b0c9610f05251e30885551162251c31546f38ece1bca36bc6e90dad25863a0850092bf186432448f3899e1554479495d87c214044adc7410e25256628688b11242192a493c3f3124d1d5e49086468eab1d5c3aa489786861522384c709112e087a4abc59705ee23343234955847e21a411e468f8d1e00924a9c5910ba51cae396872a92a3184c2a8862a921300140568908929f09dc317494d8c2e09f4317494b91921c924a4c9210a0d251e441876c928b1df43a749438b52150a4a0c05b012524fe468862e927b2344323493b8ede1c9a49cc593126f134c2804935812a1072498c043126124ce02a823292630b141ea492f8bee04cc43e490f8c32243a0b6c16d0b6124b6441870092570574281492987f2249e1ca84a88ce705742f685030ce61d6a492c23d12471e04368c7670da124863c0873f8ece1cfa48fc7150e5a1b5248ec70f0ee21d6a48dc3b112330bdc16683e1109e0f12465c8cb1219245e2fc88f68e1b01bc1f1467d8e0201bc33e870d07c52446488821e922b0b341e2491387620f12488c8c90d81243e2ca8646921b0ec41e3490b88b618fa484c3450861241e2cd8500920b122c32346758cea1cca481c3950b5d24062cd850291ff0b2c26e48fd8776199247dc5530c5923e61f28309010119a63b586688d1b1a3401246b3808e1aca33fc67f002923de1d888f5808e0f1a479c2cd09b9199e151826e8ccb199c33248f185ee0f8237cc7690df10a7615f835505d50a6e14e8017053523be31f863d08ea22aa3bdc6110c5e1db433e877b106122de1d288b691db0d7c1ad84f091d721b41a148e986ca0074238858c91cf0d8417248e58a2e1454288881b074e1fca471c36105d5238628785110f4d21262338848881f103c26548df8bae23760f285cc91b7071c00e46f58eae1bd246cc54d09e1235e15288ae91ab071400e48d38c562346448876c919f122c45788cd91120f82388c7670e21232e42783e091931df438648c791061cba349c297052a1a4a462c2f70a010dae1b4836a91870f3c11946938afa0072338c0250ce21a4a460c73b0efa1bba381c7030ee21c9a45fc59d0c8d22f605682748d6b15e400e467b8cf61ad2358c7670d6122ee448872e917322d431747358e6a21fa45bc5790bad22ae2be88aa916b19d436248b38cea1c12458c597099e1402273c4cf0a09138627085db09cd22be245864a915b07b4016484d909a1dea1b5c36b0c8d1b8637082888d871dc436147318ee21cc2455c57f00391ab636686ac8d371cb434d48a98b361422453c2dd07a11a7e3b4869e86e7192c1b98648914b0f841b8864691470a3c13848a185c60072359c3b1079119de33b86b2913f160c00e476f8ee21dba44ec6cd0d8119ce339873c9137115c21546cb8cf61b2a33cc6790e111cd61e487078e6a1d5c383489984421c2444bc72d0d9122563b887029127215c36348918efa1dea112c4390c5d086e10d85df0449223e12f86d98cfa1b6237bc6790ded22362b6863c9117193c444c7110ece1e02443c21104fa0872442c20f0492057411085050d82220e3be873a91030d8400e487f8bea0b34271487d899e137a436c35710d921ee27b84f306c615ec00e487989ee13cc1b182e490ef067c2a5487589a2154c29b487383e200b2438c359037a0072437c359085d21b61ac863a90d702ac016486980ea01cc43148678f2e011c3e048658da61d063ab874090c7057c0b0882d905a0002430c043078d217e138885d81fa10aa42dc0ad085521661be802c90af19dc39a485580de08fa429c24710a3057411e484f8e1a213633e8700909713e42788525029920de0008135106d2126232801c908f0a4c419484585260a4400e48438a8a152c0e4884186b2007241fc33b00391a363468681802a19ae3358680907b164c28146658cca000241dc3410a9120e60008837802a19943b4867e8d9b1df436648358e761402419c5750ae60072418c2a50c9120be17e833d058520b601286690ed61a32415c68d004919d633a877290530afc2a1482780b60f52412c0c30039) (q (ReplayFast.packedGroup 6 0x160444f42c985920c2a546c4d30e312a2e00a86fe89c30b3c2ab84e09513153c26e4a87808e0f22542c3f305ee2a0e28085e707c12a0622682810c5d29fe13f855d8aba18b20b6c99d0aaa05b443e415989ae05642814a7d857e29ee1aa82e694f329841eb4a7194e20c2a53bc2f114e914d623083d2823b047429a496189e613e429182e4916b22d410f42f58b3a0bd44b088be94eb0eec1f04a73934e1f9a49dc94d127612a2538c8c90ddd29be1d883e0943f187450f49e18c3a2782536c40714ad298e531842694d715942784a6989f2299e3b0854894cb002c1864a6381ee10ba530c0c3007a017a52fc8330c8129762b686408d7320ac35c818c94b709fc31681ad04bd04c62b081309437085c50d4a5986a60ea23fdc4470ff5223e21c87e08d472344325410382061a2c35140df81be00d404d471f899e14442714453842209f44a6862d06a2223c22980b7017a098410f86c50db9114e229866f0e3d223e108888e871f112c1c745358a6a063252bc2e107a120e6095883894ab0b6c1e84033842209e410f866f00661a8404d4a53808a088a13dc21104fa00941b987810efe1b143b786db04f609e44a68261089e294c34f867e804b084413e80250d161a8452a894d0c5a113c228867f111f09e40d6888f0d81295610887730eda1b1436c826114a7084413d821f008a026a528c3b7008a0f1a523c7410d09229624c88a4919b126446688be891f123c52341db83b61ee2527c43304ee18fa526c63f0c7a160c4244a4b891628f20edc1db0fc5292616284f694871abc0b741db8c3a290a0e9c1d303b605ba523c36b0951290e52187a4942b28543f34a458fca147c5094a438916287a520c7e70b2a1fa213cc279025e25ba352c6a5095528fe0ca8544947b0ec41f14a3b87621a4213dc21104f6012410f44e182661382158c63f056218ea4cac8330c7925de230863f0c7607244ca89770ada160400e80c5019e10bc1eb8a3986fa25d251bca3704c125de230863f0c7607244ca8977019e0074436842f007a27924bbc1c908c20f4c1eb840706c60b9c00e82bf12ed28de36f8786946b11242228680878308842f383c109c52266023889911e90ed61da83b70cc928ce1ca83ff095123d61fd88f488eb18f431f8475106524c639886c309c624c41104a3182b605644164437886e0e3e1c784a8945f13dc27881c7029923b647683a891d715b4475898b0c7528b60ae89009457207c1ca87f491d7160c31e81c5037613e42a2854905b60dfc47546f98df219fa514ca130c8d0b461f683b10f021e14382871105a21a42513ca190fcd289651287fd07de1fc2512c3ed07e61fb2511c3b112ad28864448646943f2784152824902ba248c5014a1d85ee257250dc2a5047d2866269859b0e32285e3bf8646942b243c3f44a138b2e1fa2376c51f09e50aa615482a70d191bae10b8a0c85a31cac1f082bb0951000616880010dd90aee15d83c7078a011418383490dd5284610887188dd70b4437584d70cc9283e1f687e2941b1c643bf4a0b90da0b0c1b183610c751a96081866f0d49282622282cf0789281e30e861b0fa128162458493100d280e10b823c94030ddc1c0832893ff1e9428d87e893fb067c35a49fb87260e3434649f980de0f9a4fbc9cd0a8527d6015837d0a961d8c0d049f38c2e184c3eb49f187020df416149ef8f3a26143c849ed81f601ea4f5c38106052406269890093d327843e549e78b2614da4f2c0f7015d278e267855309b9246e48d881f0aa6206a4f0c2a50c95277e1c285a912cf009c250494781f601f248dc5510aaa206247dc06f0f2923ce1ea80d107a11dc622f87709163185430b87d08ed7000c3b5489384fa185c2aa877d116a18b21efc3df04811d8609187608efb04cc4434771883e118c3b1801c8ed701543b4c231045e07140a7476786820cec20f82e707a11d961a082c28ec7150c0de854a8ec306e40a64131826221f23afc653128d1d7628888928eb717c4479475987de246a3a6c65512cd1cb628688b08e37184c47d46e783be277a00ac6e7002900063738000804b1d34012466f8e9a19ba336c7650cd91aae3b286aa8d2f1d9434b46b98ed61ae235bc7690d6d1a463b386908e331dc43ad47158ee21c6a36dc7710db51a263be86888dd31df438c411f8dd2047a01cc6e900711b7e37486de8d3b1ba434e46a78e5a1c522f6c7630bd91a563b085ec8d231d742f646898eb217b2342c75f0bd9047e353811e80731a5401c40258d22009200ac68900291a0e34180148cdf1a1400a40018cde0002336c66d0001251e2868946912717dc44947078bea1c1a4b9c4cf12e523ce28988f2923717d448d47238be61c8a4c2c659130923ee2f788fa91af187446b48a989a622a24dec25713792676286899c9367095c4d9494d8be62532497c511125d221e2f988869063187441848758c2621d24dbc1b9136d25d61aa897493bf06dc10449dd8ade13ca4edc0d30902276600d82a093af0e141bb85d493ab173c1bc85d693a70c1c2d749d18a7e10ba362c7670d891d1e3b88746939f03dc13849cd8ad215ac00e49cb832e09ba345c68b004927260de81a2926f0bdc49b4723889a0a143174491855a12443254687802a1c8c34349c78c2627162a8862c8ff710e43fd49c38b9e0d7c2ea46bf841e01bc1258241123e) (ReplayFast.packedGroup 6 0xa2c146801c958708c411684f309ee033c1b18ac18392007255fc273084a1522140c62b0c5e156c140867e950709c413a80d303760072440c88311922a0c1f083e70b3a179c1dd83bd11012a0e44188c915052af61298255001d105620a800f0649245e1f8891691ff0d94069801c913b1d2c238898911560a4431e474b8c7e18ec14988aa8d1b20cc14b863e8abf0f5c277823288030e9c20084c2871f17bc2af88fe826317bc098438b871e12a4255838b01721a322b1c0150e96158a416c82d0855111610785f711390e4e1c98445058d29d6067805e83b3176c0ec42b7856e29d255dc27704452ae61b182e6956f186c2498646956b10240464ab386aa0d0a558c1c104112abe0dc81a0955b031c058411786d2045a555c22f0466094c0a742c7891612a20b6c2cf058e05b2554c10b0991074e0ad81d30a052a9e249890e954b16e42644aa38a220bdc1668a6495430ee424983e2953f186c249864a953b0ee424283e2950f111c4894a3787621c62518c42701bb0e142a140db81b603743254a1f8c2e18b24e9c28f0465266e21984c291f3184c54648f787e21c3241cc5f1087a18543174045876610f41e34039808a00e2364c1f1056904be097883885e7126417983e08b2b16544af469b81da01f2229c3b107e2011c2fc8453043e1b0436488c90d3623e2384c04707e21c2447b467d876617e41f888f7092619f21b5c15d06d51afe17b86be92a714a430748b58be622d431640e7855a08fc073864a8abb0a0c2ae4927890e186c325841d05460254138489d899e2472199c89d043d0ae615c83328dc71b5c12046a980ea0f8a143c66f0dc60a1a339c59309a619ca1dac485124d0d2e1a4834b12250c461da86a9026d05ce267815d14061b3c36987310cee1bd43a084dd02e60c44281854d03ea0e244a9494b8992181c26249398d2a1a9c4c7491185ee24e247ac5f907620fc402389110e1923061d888f1129624a2449c659124e1ca439387110ede0f842f1862a910314140368a30907b1a243b6483787da0ec4386884f11e920b61be842e8f0f15c42b7801c8ef309543b3c05b045d1d7e00c80170b191d461f2874f92b6141236fc2f70a2e002c28286d991820c3a35cc52906551ac617c82fb10591a6614a82970039166631e863b052a0a5c44045278c7a18ec27980d311a9125e1488293092d129e36b85ec892f262c00e83630c7512564bb84610c7e18ec148829306c60072244c3b107e22a1a229c3b107e2011c38483c888870e9c1944419857a0c0a1c8c3a709990dce1fa848913f10dae39e8502860f09c413a81bb05410bc613881bb04e90a9e28684cf125e05743978883133509ee138827303d2272213cc14909e507662f4821c83ab2a4c22b8a6108561d9c21741cf89861334078810a83570d5c00e416d825a20da095c5ef0506158431640e98ca618442aa85ef099e14342cb816d0c92191c07481ab025614044b9875f0e7a1cfc1a787310ede1d4c43e862d0b5e02fc0d8867f06d61a2a095c6530b2e18440b686490356191c28684cf0aaa17bc0e787530ea21ccc3b7887d09ba18ac316834f017e06c409541cf8c22194c2cb816d0c8e0dbc0ea8649035603a428684cf0aaa17bc2d7868b0df6073c26e88570eea18ac1a584a7072d073e1b7834909160e5a0b6c5970a1a133c32986110aaa17bc3c0877f0f061ccc39f876f0eaa21f426e899d02da18ac31685b103620d3c0e780bf03f507562cb850d099e194c30885550bde075432387810f061ccc3aa89d309b907560ea85970a1a133c32986110aaa17bc3a987510e9e1ccc3b7889110fa1374315862d0c9206c416580bf035604ae340812a83ab165c28684cf0ca618442aa85ef0b5e16c41c8830709ba1cbc42b88910eea1924315862d035604ac05f81af0d0106ae2cb850d0ca615540ec81d1133a1cec2d8412b86de045e074882a816f0eec17883e4812f0f4c1ea80d3114100ce293800d064d0096269883c804300843d24023822e06ac0c64021943e076c01987e9054a092404b827d0c3a0844010812b012e00943608022804b253421e80248047025c4a684510c3a224c227827d0c5a153421e8211110e04a43bc861d01c6098436f87870c921f9452284f2804318740108023092a09ea04bc27d0c3a08442528097016e04ae3b9876d0d8a1b64448888704f2097c13082a70c9204ac07185950d7102de30e841908a5025e30e849506e62344229403384fa187410887e9054a192c3c0877f0f061dbc36d8755129a18b453f825f04c215342ad85550aa20924362821104fa087c443812b025202dc35884a50cde1a1c34086990d761bf40c6801f004616640fb81d5006610f404b84430a1616cc0b9800b072d110e27987e4888322445474419892e125413e861d0422253453f84190882110c13086810dbe20ac3c382a68ef309f430e821104f600cc51b82a6804b09f430e82110db2224413082a706e6038c01240998dbe1de204bc099012e012a50fca1f0f492a6e33c8694952f0ec43d44a1f83b6287c3f5848304b6197454b840d1532116c31d863f130e072414c80c5019610b4264837507552a5e32e848304b62a5c54cc4930fc12a5e22d84c70c7618fc0658a9583920a62549c45707a52a464ca84710c7d2a3e2cb864684bb097432442a78c3a0a9c2cc8648913f))) (q (ReplayFast.packedGroup 6 0x137440c89110fe52f36129822c9797246c40f881b176a166c5e4c5ef12e52f1e015802905692f1640e87b50f9202ee10780ba97872ef45df8bc18916205a5dfc0e917552ef624588149777208440b8ad912212ee63ab881e976f0bdc3ee4bb585ee1fda45dc8231042207440288170a9e17d426e88bb0b4d2ece26784d310312ec6329865510292ebe0b38126975b22ec26e4bab891620425d4c44710212e9e2f785f10ffd2e965d2879307ea1ff25d2c3ed07e21e5a5d1c0a7019e09ca5d0c3650a852e7e00e833b13ed2e762a28569139a2d465628b5081e703e40798274973707b415a403f81e600fc03e4b9985ee0ec418586f70d292e5e1ad836109990a5614a857f0c792e564168975085d2e4e2308a4d0c7615b444f80c5019e2e46416842f12ea0f5a53dc9f7139a29ea207c3a7081d026613e8a510132098202fc3d511e6017a5c7c43307a12e360f185d290e70e1407e8872838717542e681c3040d1aae355868297170d045b14209830e06140df82089713007417183d0970f10145b683d2970b052c56084f896af127c5ab434b87622472164c34b05912e0e02b822e907f10ac21380a7107d272e14889ca9703188430f87d08d2723bc3498b7f8c7a18ec23986988eaf166c3ab890096fb04ec1164b7b8c7e1a4c31d419b833600b236ec6dd04bd17262e484c696f309cc07a80b096ef0a444c5489d8cbe22725bac19304dd2dce2f785f30f852dc61c2802c916316842d1802c844b105c4588224850f06d41434aad84e609bc07a8aac96df09bc1388197160f029c00e4ae988c6117c00e4aa58772121447849cf81961d9a268c4d115d1268634c863d038e08ca13cc14904f213dc1b18ac0931b176c2ec85970a262632370c5f300411b3626384cb06ba0eaa11ac1c9038e08d233dc8330a8916de2db8aa48a0b17c432a8b0686e326842d741d381fa273a05dc24902ba144426785f70266138c397873911061b3433d86cb1606141411e824103a605bc10e822106e203940d780bb0d161b82538ca7107c92db6234846d00392dae1f988f096d319344908b0296cf117c2174b658c22186c4074b638a92150c0f581a096c31194233869913291a36346863a96bf0b8452b84f109ee23cc1b288da95b31d043c187430d4e165c1f9865709162b644784b5d8916255a5adc15d0a2e14125acc2f707ee24444adc95b07cd2d5e19d801d08ba02842154b2781e62c9a2e2c4c70b8a13125a9c0fd16a52d5621e896496a703d42154b51814e09ca570c59b0f8914b62968ae0969f03e40204b4d8a9a0e242e64a8b888e122c3ac83ed076218443c0877f0f0a1c14388876f0e56244c48683e112ca18bc16382cf01760bec2b08a8a960b2c140bd800e94b30dd452c4b4b854a085c1224b4980ee00225a3c611127a25925a2c5cf036e081a5a1c7190efe193a5a0c613127a25a259fc2a104dd2cf60e2826e8237046c0c64b3b8112003a59cc49d0059189e16683ef0762133c47886270e1d2cde16683ef0762133c17b850f0c4e1c3c39e88f10c861402313c731112a137431383c4966b0bdc2a9897296670b3417b850f12e52cc6294840d06412cbe10b87b6965b0d5c1a24b2b907a18aa153c7d90faa0a9c3d14b29802e1202593c03f015d2c96287850d0fed1d6e3e387bd0eb61eea4b1c4cf12c51fee3fd87fd087a201a1a9c37506a60eb2591c29d0862109c06383610901043e086810f019200340474b21833a1ad258cc0cf054125561d883ed123a17b417d82f90dae2552589c3ed0762143417b82cd072a29c4478433386662152570c00d030d25ae0f7802c8577179c15d42a78aaa0a9a339c5150ce523d610788f48b4f195c58c45a5849625aa23dc5a50056169a23bc477003211ea15dc5db057524c62fb893095a717bc57040218432008252dc61714b522662fc88989433186450c4335866a2b4a551c3f115451c262fc87088dbf0fdc36f48378bf220da47ac24b11e92a062f789e28abb17cc2ae451b8c2e2a02270c51b09c129fe30b8a7e93eb0e144fa490789a6241a528c617162504c6288813092d317bc4b449118a2624424afc59b12bd01162f88044933317e452841ad8c3a266208ec1ad02392abe0918aae963f001c0a64b1d8006050c4c04b1b8ec209ba58cc48b121d2c5e579874c916b185c13e88b4962b011c125821e962717cc13e862c96231b8c3a24b0f8246053a586c28f0c812c2e10782408d5b09043568170961324fc3244b07888e2592582c6b908320ca2581c4cf0a0505560aa812694970fb45254b018bde154c268871b09be09dc094822c95ff18041e84afd8ace18ea0bfc16902fd2bee24583f510aa247c4fc4af98772124c4784af7800602ba57ac2f711021bba452c8c911222292579c5f10f021dfc382876f078a2bc631582c511b12bbe1a0842695db05643324aeb815a09ca574c55309bd2a2e545839895c3155457084dc95cf1d043c1874c943b0ec450e49038a26240a572c0ad085d2b8e3b7895095c3215c3ba862a95bf085c5234add8e321b3c42a4adb8772283454f4ad98bc6191a01dc093012200ec03e4ad780b60f4a56ac32908320caa569c56f05b2150c1c182c295a30a3c13743df8bd60f7a53dc82914f52b3e51687d6959b03444738acb800a0182564c19f0a912b06118822d019e2b02563c22d158b) (q (ReplayFast.packedGroup 6 0x9b415f815506c20b1417685290a5e142c6028433054631ec5d38c0918f931fe24e838698fb2f542908bb30dbe0acc39e8c4a98f70a442fd863c980b0a8c424801d174e029c22e84311836120c6024c11855e05541b08c79182231f42768c7b12c131f6608815506c231e415782eb18f731b45744c1190e60ad4157815506c231ec276896108ae304263dc15506c231e41578433058a142c17582e708ae0f3c230852f18f62b14301822e98f7306c290825b05462dcc5ea86df178931e628f852905cd31de0f481e303952dc62a887e884db0afc2a48bfb105209b421880fd16e131d60cb854898e7122c4094c71856a21ce07e8872982300ac0138c11094224240044c2b805630ac5c64c6f8f9216943cf4c6d97f6065c2a2854918d70cfc2d446bf8fa61e8c3db87cd0f1a057424583f30d7d31a620f8543070a16a2633c7e30cae1fa2632c45d003926363f6880305ee2632631c3ef1225318606880d30465317e037878c98bb20843fc89111045316e093800897e7076c5f987da98af09f43dc4c41808200225c6c1f1171930563f586550fc52ec629089f3176218ac60a8772856714841594873805203d44ba84308dbf2ecc31587730eda1ccc44884dd17a61922159c7310ede18ac544415582aa1b7c1598c4117f621cc16d8b5318ba3162439cc410a46315c36f8c4510e531565628232988331545a982b318ae310462686df02aa316c169800898bb31340044c5b94fa21ca62cc85b0011315e0aa86df0566216c577800898ab1b7c14e842710e721cc2a14c39988a30e417242b398822d4c1594c53884e10ac53e8bf106360f4a620cbfb0dbd30e600d8b628dbf055436f84ed055e310461c82b498a324844af4c4f90b630d42134c41805607a40f1897515ca10bc0048269014e0b646204c4d805a0df45724a658fea1ec4532879a9897208451687b49893312440285f90f9131262f985f10f79307660e820f00421f5c5f087a30ce61f6260ec7c70f6e1f143de8c1d0f4102661088098959f2b3c3d14c478fb600843e44c4586aa0afc1724c43902a204c61187ac9883072c00e4c3f80a20102532c2f714c930f6490890696b320043f6879316b2200a61dc7dd12221fa261cc02912ea2fda605c95f0fcd2f7e0a28bcc8dbf302c1578155172a02b461a8427090609a432080a704da096c5a982a3058a0ad436481e300120b4c16b801d039617ec36f8531028a30245d646df976604a45ea850b0a56174c0a883890ef22f7c3fc87b50f3e057436f4bdf97be1e046184c378b36193a61ac2bf00112dce5b98c34924720843e4879f0b361694491864e92e70bdc4b94c35903a17dc3e44c3380aa0022618c64f185f166c3f34c2d8b36208240cc7f310322d643cc425184a208ba615c31706b60ea2614c3b112b9178e44888c90c96178c3f1861916d61fd2605cc0b053a2fdc15a4c27885e30960568008984705740124c0b855e096c14e82a303e2078c217842704d2190460982c50a16308c294852f1815308e5d3848318463024285853117662f545d6864b179a1e04094873317be2a22611c5fb0ba5308617b834a983f187430c87d697e300f45f849f393e61f6c3108820983b085c1d8867298372ec44118657102d2a2640e88211512208a48dc91b0c59305e0ed87ca98270c5c1ad82ec915b006400d829e86270c4c15e82e882ab2f1c5a9802d115a30445fd8154982313b46074155915a2f1c0aa8b53005a2e54134864112ea109c24180a704b6078c0f481f1000e0a8c1628c11175a19445fa8c08975b2ecc5ea850b182614ac60b881d1042208c3e4864b0a9e17dc5d64c198e66137260bc91b16e6192c3c08c158e6613743f24c1397aa2f143258c030f021ccc5ed4c11800e17ec5fa8b7d0a620b7400e813f03952fd629485d306b60b9a456cbc716a600b40f488ad17ea13b40934bf98ff22084411879f16b301bc5ac4bf597f6009c0aa8bf50636000c5ca8bf107a52fd6013800700060b9c00c80af1729148648d8bf9103913462f784d082ab2f1c0038bf502aa13b4607802d015603f421489750676067c17285450a4216a2607c1ed181b0664093415597ea2f1c00382a3058a142c175829d05d2006c564842701fa00b445681990a5e14a46058b0d02a9302e2418ba7180a30263f58c078ca61fa2602cbd51766300c32587810e66137448d8bf99042153c4114bed9766300c2718bf90e5e2fb44104c038f5e20644af8c01924228b25fcc4e30e5e2244074895f103d2fd65fc852317e92ffe308861d0fb52ff632586490b2e2ef25fdc1f103d215125fac00705d60a7400c8bf4974f2e9c40e85f510092fe600382e500320d545facbf517ef03f407a842897eb000c057842e97e7076c3ea80e90fb12fc606180ae97df142c28f852517762ec40ed87cd0fae1f4c3ec82f715b2241a5f4c7c10f8e1eec56c8be897db22444af4beb97b6195440849858eae208239dc9110e7626125f4c7c512221eea5f3c08f012203240324be58762200a5f1c15d0f592f861d887ce97532ea43ff4bdf97661ccc39f8bd90bde138a5eec7330e7e2f645edcbb316e62f5a5ecc8190fe60bdc4834bd789c62a043e281330f612f56308861910412f4e2cd881897a314945d74b7d84a62df25ddc7f91776208a5e7cbb3123618445e58653151e1e04399873f16e6) (ReplayFast.packedGroup 6 0xc4c2018a9300aa01740aa8cad054e2f3c62d82e706b6300a62dc2dd158a00745ba8008979f13b41718603158d1dd63f286358aa61f9a189c31311c6148c4734313854e05545e78ae5161a0b142858c5b05d60ba46098313174e006400d85290a5e333c0048ac919b609dc5d98521174e306c3f284dd10ae1dd431a87ea99b709bc0918cbe8c6b1c6c31a8cd18fc6111c4004ccf95ca2c34663800915922ecc5ea847b18fe00b40cc826f04ee08346048a4103e6055c28187eb0e7a1dbc48d4675950219d438d4cc78156127c2144c5b854e05545e78ae509da147c4b08019197e09dc5728b0d18a610bc1358c5b19531fac653c5f10fbd327e5208bd5131a19242f887810e7e317262dcc9f02ae316a64fc50b17aa30243f387e90fd627143b980258e7e0092647c7810e7e2402606cc0d0059314e56480089873150c64c85a8979f0d5414e8ac509da09bc1388c55015a20940c98c34854f3074153887319892ec62f787e4854f2ec460e82a70a5231e453e8bce92cf00ac4b34a3f982a28fc60ccc2f12090a9e5d88c1d054e29f41738bcf86c230625dfcbbb17962efc5e74c198c020c5a5f9c7810bde306218bcc8107a50a9e29782a7183a2fcc5d88317079e2ba4567c60318720714117431786362ec41e98317199928fe5d687810e661cfc56787e715022fb218bcbb105ba0c6c1e9805d003a01541538c1d18a600244ef8a3e854f2ec42018a93183a1b7c1538529062d0a9e5d884031526307436f82a7062f29f464042a7983a14bc18b8c0919ae329c15343179762100c549805d183a1b7c56b8317180717ec0e74bf398362fca5d8cbb1183a0ba42978529053a238c665850b1812333a5d8cc1d05d214bc29482eb11c6142c64782c5053a2ec25f6c2a518052ec600d88ad18362e9c6638129029e048c2a48bb3175a2fb45d882a51951323e60e82e90a5e14a418d8c1302aa238c14e82eb00360064456820d198e053c09181210006152464f8c8f08f612740f9802c983b307466885fb172533660ae87a499a3307429188e7198b17ec31d4c2b948220c4379c78106171bcc39f8c430616241c5da873f05ee331260ec4ed183a30ac1e78c3919a1335e59787db10461ed43e489e302ba165c41882491249335637087c70f421e2c0ae8597049a0a94492883099a7306c0ed87cd0f461f4c3ec82f715b205742cb850699a3147c22b8c1b0a4a33263dc8cc90f9527be4f98c1b1776290448287810efe1e0c368873f0ede1d546218acf19661f9c15285df13dd30e63018230985730e460e82e30a46149428f84ed0a1630246158ccf975a329c3e54ccd99022e544ba802917e130ae6048c2b0816100c0ed86be994f1b843dc4c2b94620f4c615842b18120eac00985fb0c06329c3dc84a101e203ec04886bf19931b843f54ca79462329c26680c90216013c0cdc19b001130e660e851f1872332c5318cc8999732645188942987313b428f8523183a0b8c61c8975005233224f7c85513dd33265ca8bf10c020f4a61cc33f075618042fd860307a62b5c116805d18560a7c0e7842b0376277c2a24c1d8a46147c276896111ce30e42918c4511ce13b44f985250a3e30244568cc718923072663cc8104650a9e15387b6998b1fd461187a68e0f0ec41f687069987111c3f54cc19046111c40a4cbf846608b412a8060997b18443174cbb8c2232e63178cb798ae1f2a65ac9f318ba32ce3158b710fcd32c630e8a28995f00843dc4bad989624845d64cad880a2b5a655c7d900421f1a654c7db0fa6111c3e74ca3992e191a64ec059170d28c619f8a308337066c65140dd867e0372615cc2b17e130e662282e51872150c2a48c990032000c64e80290b51329e652849f185610aa652c33f093a109a651c54512d6316a515c7df0fd62a1c3f1430b8fea28ac17b830a84cb1c343cd418d84ca09840eb818c8143028400e46ab8ffa2dac3f641378d5604da650c0730d61327e24f8c8e993b02bc0cd83850859326e3ff8c85990a201264cc54303d6152264bc59713c21f6264ac1910012058c0934c7d900a1f24359879e9857009c2d48c2a98a7109c19f83d318a631f401385a8992702a40044c918aaa2942647c42d098a03ac0574c8d828a08b2645c7e50fd6322607487e8990f29443e04c8581d2200a608c4dd17511a8e3518b9518220f4a59cc49f1671320e0ca8548985702840548c2b003924163f18bff120932062138c11085d31f62158825007a30ae51f8008965f083c5974c1181ee2fc2602c7f913c62314490864e93c70a943ed476b854a278a34dc0930ed61a6c0474bad8fb620842cd883093c71f544f187d6925329f41738361084d21ce23088e28dbf115c47146a3884e314c014897489631f944b487e682ab142c0aa8361055e304400282bf04da21cc36f84ed05aa0b6c28f852512520ad40098433054631dc13b8269158a0a442188c4913b62f5460486010c06120c258807d01222fe4351862e925310cc1518849003a2f54053845d0862306c241864b0f021cfc62187850e561f7c3f489290fb91b7e1578c1104da21cc15f815506c210cc1628c0508ae0f3c2308ae905a630ac15a8bd518361484151850b0a622eb40a28b730dbe2eea5d6c25b0546315463b8bad04d2120c2184c2b855e30440aa8c0508ae09b443982b50bf630aa602c2af1822)))) (q (q (ReplayFast.packedGroup 6 0x14ac22b846115d20f3c2198155058a142c4148a3f04b630544d487e5178a2f745838773091625a440948298a3e14a453e809706c231e422b846115d2142c4148c750b222f443c0873f0fba1f945ebc4cf11892f4660a8904979f2ba45dfcc7508460bc20bac09706c22efc5e4817518ce116c6044bc98a3e14a41764bbf812e115c2308c1502e9256e0dd8548926f200c3e385f919551c1e49b82f712b507d63fa8813118220020bac09708420d840aa81f51092116c230817505da14bc1788c170bf61662220cbb30fca1c1c3ef430b92f21ef42fa87c282eb025c0fa845b12ce05d4241852318d229041858c1f14e6191a185c09703ea2124210815505e107d60ba809709060d840fa8bbf12ce110417582ed0a5e31a41854441977e025c574844105a607d40ba84830866142c4ef8bc917662eec49e8a4116822612220c097084205542204bc9812e107c4148547032e0a9a5dfc1f502ea025c20f848308660b14285845716722e9c64c8bb317aa300c159877e83eb05d404b841f09060d84292852303ea277c2a18bbf06160b925dfc0970842055416d8ae908830bc415341f58a4605d404b841f09060d84219815508ae117424e849f05ca30e40168bd518061e043bf873f0ede31740fa8ca7196907d629281f482eb025c28f83610a520bb42308ae9079e14ac210848302aa0b14285817505e22b3c2204175812e147c1b0852905da115c2308ae918f2120c2858829107616440cb89050f021c4439f87dd150a1f8a04bc097057e33140ba8426975f102c56b4377880617220bac17506ee025c15f819b175d2ee60308768975f2ebc64549e5976627925d7c2d51812120c4f98ba9980629ce3c0891b8e7e29ca185cc1b061505d61bb81751836246a539cc3b0fcd246e0ba8097057e0ddc0cd8483057e10bc053891b19161494185491b858a142c16d82d305ae00745df8531158a2f7a185cbd5058a142c60187810efe1ccc39f876f18960c2c2908ba7176630444b2430b8a160b1416a8a25061505d61bb8c09012e0afc531849d005a066c0aa8bd5085e029c1bb8483058a142c0ba891b0a5e14942908ba71766300c3c089e58e661cfc26e8bd892370afc531849d005a10bc0538483191607d6003850b05aa0b6423d8165003a2854520818f0f021e0c0f9873f0eaa07d462e87e90b621a8e2a887e682eb0b1428582db05a60b5c00e853103fe11ec0ba8277158a246a1bbc097057e0ddc294851f000a1a8c176801913ca10ba351c601012e0afc0cd83770a3e1a8a220c9f314e61faa1bbc3770cb618ea1bbc51f0a520ddc176801b012e0afc5318ba90a56128401585fb08810dde04b82bf085e029c16b801d14c6066c5d48155058a305412d852b0a52147c241850b09422c1c56285fb04de06dc1bb4b0797aa2c1a5d4c6610c76025c15f849f093a00b464c851f0a520b1428587eb0fca1f9c3ee85530b360bdc5e44b758fca1f7c31387dc967f0fbc1f88790966b2cdc3ee4b07978a29ce5ee878114e517262e484c4951f0bdc1f78c2895131ef409987a893b30ec44784175831e05d40e54441805a081c1bbc377070a174a18dc73f1189066e5318a31193200b204bc19b0ca218ec04b842706aa31e460440978336194431d8c09054e0b14189819b0ca218ec04b8a3915ca002421780a714c60554285851f0a5631e400d8b3f04b60664016849d178a2fac39788830caa204c5f1890083370a9c0cd831b0882109c2158c4f160e25d413581c500562f44494852f175d11066628440930b1fcc40d8bd915b2204249ec7f51026207c5208ad911891106153831b033628e4217831304ee2cd41358483058a142c220893d12372dcc5ea8bb31482191c3c0877f0e661dbc48d8a88927b120c28584ed024e055c37948bb97aa2612379cbd517722a3c64787e68883066c1538313063628e421780a713b231e218dc19b054e0c4c0aa86410636313c5ba8b06863728e421780a714c6120c162850b17aa0c6c59a826f0326066400e802d093a1bcc5b98521177e2ecc29782dd117624f43158ba9179e2f5c220872e8de700745ea82c50a16149429182e3144a29043798646966b28e4613431b8906096c162850b0a3e14a429582e9178a18041e9804316e60c6c3e187bb0f8a2b8459a431b97aa2dcc5ee831b0f02269c3d8431b97662f743c0864717a6166c09987f505ee22120cdc2a718b20c6c42d8427085620fc05581c5067e066a18dcc59054e055463e809705260a4400e8355184d025e62c8155054e31f4613809702aa0a9c1898425053a29f418d83d3019e0c1a04bc155054e0c4c2918c5b188a109413a81970c020c1c067809698b30a9c0aa89a518b2055415389a5184e10941384c7d9592109457a4c5b885e09ac2a44c039482191a583c42708560d545834bf98492002c03786ac97eb064c093493d948224f2496cc4918ba24b463e4bf3841e19ca5aec7f5103e2d74409417582ea07ca5e7ccc110052bd60cf827486270a9c0aa831315ea0d841e78ae913532b144d48c5495eb180418983d300aa002416282a706262c345e78c0315ae05541e98c5b1252120c53e8ac917e60b9c00d8a63094200ac1c28bf494cb1fd43cd87b115ea29925fac52b0bf6081c5fa4bf397aa2ecc2858521183629043238bf917e6206640c881a98b7015402e8c5a9807) (q (ReplayFast.packedGroup 6 0x2e9c5d989f30fb630a451689e3118a1cf43a087310ed61b341d882cd19ea1a1200ac01507911f6e5d989f3174e30a451688c519ee1cf43ed8a37100928b63d387f50fda1f341d88adf145933de462873d0e8a1d0436b87830c92193c1ee83b1166e1c6467ac2170fa90f763e78313042e09141ee8684985333bc6788c290b360ec417b8ce90f6133ce5d988c50e821e0c3244cf18b361fd2677c59b100133ae39f8cea99db0ec43ef4ceb918a1f7205ec58108ca18ea00ac0bd002933a610b8ce7948e2d6a060c0c102190cf60148005067a02bc2184ce594ba10ac4bdc1c512f52d5e35e8b57084d338e0dc883a99a333442a249e789a6279a670c2fb19bf0be4434429f908606ec14f4cdd81de03e40484a37842e28da662cbe519892e8619d8ba08133185c04c4bf186ca109a075c0eb17e1336e3e7831314050c3e30b830e99a32abc27c4ccf939a13b2662c2170e3133066688820996b0ef44314b918fda1eec1d88b9099672f5c3f64a1f98ae287a0cdc34103350d2600b8348995720ec0044c9f88c218fc31d828f0d320d8c1ac8c8f99020f5a646c83308ce31fe423863e98fb0ec450b4c7b94c20f4a63cc353075a0de42a141e7832e2baa092c1e7024a05a250bc61d142e284630e8a108cf7016454941ff8aea1b9c0ff867b0a920dfc2d449d1814e27441cc4c7389161f8a5b0cb610d191c8657483d088ab03a440a4015802a1c8422a4c658192032c1174c5d88b20e8c2614a818ad22a0262cc14f02461bea32fc65f12152c3e2e18b0f11550f061078619099e04cc1248a2d07821cf261ec1e904e12e46108868897171b5c1214b51831e09ba542c46111de2bf431d88ab12e203145c843c18e621b0c1e08718934f18644d341a989161fc205fc7f50b36191c05f8c3c81b30bdc2198ae9035227843c0877f0f0a1c4439f876f0e562a141f38cbd0956167c06c838a85531cc43b7838f04ff09fc154436d874a0db2131c56b04c515861458c8c84ff158413f866a832b001c5c54139827206540e54b4f8d7a20fa587c0cb09912a0619d8ac890eb034400e471b93822d3c01646fb87320cec2a446f9868213b44b4809687332d4400e434f874a0d3a131c28b040a065c0a281ca82371a6431f40e38e621b6c09886870d021aec41580e304c6046c130434d95d220fa167cac516dd036e25584a901b61a2c37d8399059e0d3426e44d18d321902154c51b05510db62b48025069d0d9e0ad859f16050d3e2b4833b08b20d9a15cc1b9161d02fe30c86470efe1d1c3b787810e662d042688a810e3621d41a781b1017e0db437c82b896031cc43b78b00988703ac61dc0c1021530ae10787188803115c2004b8580362e12614c59b0fad307602a83d6982330440a5884914b930460e2856d02861a6419d8b62980721243204a3f90621f62413c49f08551bfe1a08b2715de10c4063878688131024413467189d615bc560439b97a22ba453c434980ba28fa186c6710dfe0c32187c27d0422097a186c30d061e0d241cd4beb88ae32b2274c4e900492f8e5148bdf8c221faa5eec1bd04dd2f46574842a979f05741214bcb868a2b925e4c7ed088e1fc25e1c2f70ff12efe0e28c6d177e29724afc2911091178e44885e312be31ca5d6c27503e621aa594cb0d02962122593c3410586150c1c18c38960f2b240cf8127067e15140f785a895a7234c3244a3f95d20f5a19bc42b084e029c19b801c938302b442d82f104e210c457486bd01a60d5c240482f905e002218ec4c9063a131a4b4c5a3033a151235fcbfb13811af622c8c6489db0cfc2d0854288830a0c31741fd8d161af40fe420b838a2ba20d3c01b165105d6138827303d2068a0aac1c50541025e01680ab086100962768175004a025c1b0815505da0bac2978bc9053a10c422d84671092001c0028433058a142c63386bf015e00a40138c390416069c60b8699039604a43f28441125b17d43ef44418fca2ecc271872f1106110462146bf812e13b463d884889db009404b836102aa2f246454155812e24b422d802502aa307416a817508ce0afc2188b27144a0d845e48525000a02bc013820b000e03ac014884909da0b146338c39034e072c34c80650026142c300808d18561afa496c09706c205d40128155183a0afc16a8bc90a4a0014219850b0862031c05780291872307c6048bad075e32cc64f85f10d9b0a943e743878c0217ec36641558a3e13b40128175012e0d840aa82c50a4a148c4b08c45000a0af421880c70156007463a86f3070e0a442fd8a4c870f031c00e8481007e0e1a379cac5197d0e1e23d800702ca001403286f3070e00b40c781f31053070413746f39892004c21984bb097e02343798805167e24b2379cc0917aa32cc1d7c91b0ee50c4e0ae87a885670e8463f42a7828a08c2012c175012e009422b882918ce11842318433058a142c15982a7000a0afc1698431015e00a461c8bb317aa2eec5e58ad313090ace04b8361004a115c4148c6708c22ba41e7843302aa0b1428589a916e62f3c5d98bd505661dfc5e18c02804b025c22b882918ce1184574817506c210cc0aa850b09da148c16d83af054e0c4c5df847b17aa0bc4056842301560bfc5dd8be912d20e1c2f98009031e3034137815704ee1bcc3178bbd0ee600943f3496988f60bfc1c3802c9053025c1b0851f0a52) (ReplayFast.packedGroup 6 0x147c6338525182e17ec18e43239482307c63384b109a633ac3c08c7314290c7652680bd0d310b5e036832305ae197422d890b0c762c3c0e489870532162406280cb085a132419f831d07550b5e191850b05ae14bc2958b2f067a28941b587d50fe61ffc408861d054a195c2e0433d8fb2200c40d861d099e17d428142d7867a14a416b45038fee20541fc8bbd176a0d2a280ca9b07890cf603685310cb60cf432f845b161e18ea19ec06d0a62196c191850b05621f942198a25067a14043ef87dd099e0b34489875905ee1c0432188348a03076c3e787cd0fb61f4a19ec5f70bea1ef2191c06d0a160c4419e83230a5e04560b580bf043206a408a433d80da02fc28587d91006206c19185f5099e14bc31487f68623197422d890b0c761a641ac8bf0822b26146338114835319c410c8b610ca2197451281150faa1fcc5d587ff0c3a288a08ac597022a1f3419e87d2822b165c2678a250c3a20c43c087110e7e32cc2808503022a06a46708a3c822b17d439982cd10fe13740d98115042e0c443484671817e1f64401881b0fee17d42678629817e085c30e8803198a2f9438783ef054e27645208bbd0cba2d822e0c3b105950f762458b1286d7165c3ee87e3067b2b645eb432380da02fc298832305af319c16b43238cba10344858c5d0d310bd64008a4b10250b5e3e587e30a160a563f287a514260a94245815d16d102fe32d829510922dea036c2f50a4a148c27480bf00da142c16b855719a50b5e17a8525017e01b462482d71812311a16bc06d017e0bd43dc87cb1812149437042a7948e231214fc823103a1fe400a81918b2e208a0bfc9b703221b9c0bf425d8fd203a43f242358eb61f0a06cc3650b1d02fe12e80bf09d2155c292852300da142c1b580d9048e183412a8b8f13dd036605f84e904ba18045c28720817f0c8c129852f04ba01b4285823513e61614012855718362ecc20b8985127a2eec52080d9017d08d6129852f00da0a7c53e8929004a109c16b858f079e08d214fc52f04a601b41a4833d054e002409d8b7d0c020f4422f8ae9158232546418c6b053d0a9e60e8055054e2ba219ec765067a0c02191c25d00da142c1918585004a155c60d87e514821fac07483dc864701b42988323004a0b742c781c70c062b02191c06d0a62101c2ab840907a20f54007845f15d2015430185c1045a2b040dd8c79164e1524191833f060517060e3813f164e00222abc4570aa7100c1e8451b9002146c3f640e385ee0ec40ae80e28a371cec3fe43e790621f2a1eec81f0f66300451f427f8db2140212ec7eb07ce27cc17a85250a4601b42858a4104fe194c1ee825d0fea134c516425d8f96290413f86a304ba1f9a13fc7d9103e200c26985f104fd097632984d312221cf43a0876f0e8e1e0c4e2825d0a7112c649e85e716b90f9e17a806d06d50f762f886cd13190dae2928523002613a430186010dfe2e1433884f902862d8c19f833b06d60074013800918ca0144052803b06e301ec020436b8b52334217ac2f50fd500561d882cd07de2f5c4b9873d0ab2155c00a42f585ea1f9218dc3710c550bd60368c8884ff1ecc662836a81d72e9c3f28c1b190a03a440a8bbd04fd01b63f5806d01d614ac28f85290f96305400981db02e61f743d282f7054a1e3c10b824d15f61f8a0b9c05b04aa102c34d406d8a3e14a45d3806d0fca2cd43ef406d8a3e01b43f240e3931e01bc1268b8b0e2d01b603682f50a3e2e9c5ff81730f9614a43ee87df099e1984299850b059a0ec41f78b2f01c61a445cc84110ee60e244cd8cba82e71f2c28f852b00da0bd4294850b0fba0a942678661174e2ffc17b87df19da33dc1f78591063605cc3c4821712710e3e353869482e70fbc16681730f1d0c6e12a841106360a7c22e8109098d038e267852b0a160bdc1ee838f059a0ec446683e70d12038c38086b30f410e3e3d483130f7a2a245fc879281c70ec416684cf0a162a8c37886ef0e62225444188c9071e13744898bd706ce23c422886290c8a038a1f3c78b0f12084409986890e5e21fa1eec3ef07ee1e4a18dc4cf05ee0c6c54b83b10d9a2d6c3a287410dae1e0c1ee89e08637133c18d8ce90f510c6e166822f045a010c094873485eb14a44bf87dd05521f8a165c2f7119d0aa63ef84470fb509fe54589e082630bdc24589f880db1fac03685c1004a198430386510a3e0aa41e8843309621db44488c1880db1dac28f8bb313e614a4285806d185a2f0460240d9918a2c0439e406d8a1614a428f852b0ed6154c44d85ef176627cc20b80bf06361f5c40983f30916195417a80d903b62ebc32a848b07e60bdc3d885ef0f36299444082cb0e5e1db4098827f0a3622bc33f87810e221cfc1f3836700da1a2a18dc4170a1614a44f9876b0a3e14ac44d8bb3017e166c60a890506361e0205fc7f10352195405f489b8faa204432a8bec8aa71dac3f582a98a3e14a428582a882e7002c152824d02e50aa65d389f30552154c3fa87f10fe62f2467881a90caa2d022a9ca251766154c5e98bab1439154e1668553102633043edc48b0eb1154e5d385530b3625ca154cbb30ffa1f3c3f687ff19de122c3a6865505ea1dfc1548cf28ed71dac22b840309860f442e18024802b225400a89128ed7147c29585290a161daa1bbc2cd17b503ae22b889b08060ddc07583d28ed7))) (q (ReplayFast.packedGroup 6 0x279c2a6899f09a10d4e03680af063e12c432e85890fd20b1c1608a250e110b06209842706a60b021cbc0af096219743288b2f0f661f3c3db85f9072d1ece2588651063e29044188781165e1f7c60f83b10fce134c2d286908b1302bc258865d063e162418f80af0962197460f8651054a2ff43c087df0e2219743d3c78f00de292c3f1477b8f821e2c0378a4a8e43206c2fa8cc48b132e943e98be10fb21e343eb848b1356169a1cbc7d317c20e5a211c3590b110b1e05784b10cba194418f806d0866212431c863708460b1c28187cb0fbe283c12a8a4110621e043ef8705045e010c3f285f512191c26191850d0e410b1e21184b1015e18dc424806d058e140e0a584f2871b0dec19442c7896202bc18f84330cba19443e58a41174a1fa43ef88310f0a1cac3c0873f0e221f8c1d8848b14960b1c1f0838d0e1a1e642868cdf16050dae286836a867b1f64108833c884712c4057863710921974328806d08461f2c0ed814709e5108e05784b10cba108a258c0af0a0612c2310c5150ead140e22d8311121618ec0e48503053112c605782b1015e01b423284670962227c29345a58fbe17e43dc4531964a0daa258c0af08ca0c7c21184b10d322f3463387e30f961f943f482958a1a0a52211c30b1766307c18f8c67165e1f2c3ef82a507621c643bf8bfc863f02bc036865b0b4a1bf4041c5670cb618f457e8849037620ec22d877b0382275418185cf0b460714439831f137a104c0b3860f064e020c0438549024e108c620431f8cb62bf42b3863d109202fc597845b0ef607040e28277086614c42eb831f048e188218fc60f063e06222d2c0af0cb6169422d890b0c76140c45546218fbe1ee4384878e8b4b02bc05f865b00da1694310877b0dfa18a63e58b2f183e0a94314477b88ca119c42488ab0c7a07043ad462986162ecc4de84130c1e1f7c123862909162552314c30b0c511d6e2eb89d50751169605780bf165e196c03687cb054a1bf405f865b0c4210cc2338849115618f40e081c50a62173c4ea85ab03de060412387df07621692310c65b056114c629887b88b4b0c2c5d986210b4a1e3a310c78b0f8a188442a46fd817a15dc29345a58fce1694310c621094d1b1e43285068d6f1adc28b85130f651ade3fb85150f4d19c61de88fc8b67050c5614333808e092c19943db87da0ec4223848b15e6325c3a643978fae122c50c40af815e1faa0fbc75b106904762088452815f1f2c036811d0ce202bc35b8ca71812184425287e90fbe284c1d8821710621e043c186d10e7e1a443aa84d509ae15743d2851502ba2d2c283807500e60f6c17b82fb0d6219a457981f70dfa113c1cb85b28d6f01b433087a104361f2c34fc55d054a038e3ef878f0fba038c3d2455d8292094c561421b8822095430740df808e0fc438286c50d661b1c10d40af815e302462487cb0c22105c62b87e90fbe1ee450983b1054a20c43bd87810efe1144227876f0db61574528867f0d3e1adc06f4861899230ec21440af8ce202bc08e48358aca13c42798c4514cd02be03687a1015d114e12b860e815f2cbc3ed89b9007e02bc3e587df0f1e1f743dc8c5700de092c22940af8cc2104430782570026023408481070b0e02bc2788005188a239c21347db885610c435e8c450af613c23d0c661081a0e9c30784cb09861e2408486bd0f3721ec2c381bf0bad19c633887ea8eb7159427884f3188a051c09e8b628e77050c43c46ef988a1b9e64c8aaf0a9119c63e5806d023a1f7c3f18c150c2214061f6844707622bcc46b440f98922e943ef87e3182a1844223840f0ce215942f384f1058a1402207cc15088e103c33846c782522922280c5f1116632e2207c4d30fcd047608e87ea84bf0fbc1d884cf0d8d06b6330840d0c1e103c3c4411d8a021f9206fc6d1042e06b4348825f01be04740b08b4a8a03140464442c1853a0c84160837b0605197e1778389064114063e587e5174e197c280875b099e185c3ef866100da0ec43778255165e1c6439e840f0fba0fbc373440f8cc20e9c20784c301121ae419482bd0dbd1bbe30b82470cc201b43c48b3f0e761bba3c4c661074e132c26180cd0d7a042c0148027160a1dae2eb85d50ad616aa3adc65f0a021f7c0368ba70cc20fac206861708221bbc123873b854a085c1d884cf15b9140628087ca8ddf085c267879107621b1e52386e68a031f9432f806d0fbe19843078411081a0fac5d384cf0d8e1bbc21584330c2e085c3ee83b10a011b1e330860f082210341f58b2f0f721b1c39ac24b0f1d1b1e62b84cf0c2e1e3c023821f0d8e1b043a086e717211c8628987f28cbf197c64546ff94761e0222ac81708aa2042378ca110efd1bbe36c822f046222b44bd46e78762133c3428857059a143c5eb8b9909ba16445a646d9807a030c030469b91c21f92345c5eb10c208ba338cbff0f7208443f58cb914761dca32fc5ad0cbd1406166850085531f7415487e48cbf1f8c3e58c15174e1f7c3f58611054a22bc54587e48c5320443fe87c10f5a204c28883c08b830d942e04607939a12042e0c35d0bad0b5e28b87ae80db01b416b897708c2181c1e9842b07a2030c0128833199914c63f287df0f4a1f8c3c781330762092444c44b188ca212434c81c70c790b5e03682d70962197422d890b0c76227c281c0c5085512c603682d7085b) (q (ReplayFast.packedGroup 6 0xb1a08ac0830fbe09e43dc80eb022a094c0368967085a05242d9816903022ac41164115810601b43ef82790f7203ac6338483058e0c8c08a85130fb90c8e0788322858f187451487210efd03ae13c806d0906198c3dc82c7071e0954209860f0a4603ac3f544af912a1dbc38c894f0d1509e6036827909061fac2f883b10c2e30541c8c6eb13c10e3e1528c15071e205c3fc83b10c3a0b2a1c7c6170be2085c1c842c78fd62e9430b85f10f1e0ec414dc217071e1c3213cc0bf0f7103562f887ea810701b404182c701aa1f2a0fbc4cf0bce178440e881b0fe6194c1f7895681ab035422d865d0c76134c13c829c81ab120c3ef85e90bce176c2f0849d0432133c26980d503ee302465880210fca1e04292871105360f0e29887f8853732c43bf876f0f021b1410c827d129a287c2a684f109e631140948c390446207c3fa83c312ad07de3f2851f03ed037e444853081ab133c24187df04320a6c2f485db093a127c3788c09196200843c0877f0a5e1b143b780df097212bc14e87eb043209f450f854d09e213cc16f82d50252051c09e8223003a002402180a501a9037e297840d0c1e26f412387e50fd609f406f878e8de3134c14e84530aca1f9a229c2c10059103e2958452858f1f2c036808309060b1c20787df0c3a0ec43ef85f904221c643bf82a50de21fa237fc2590c1d1bc62cb864e8c53144c462440f8cba116c31f82190c76072414c80cb04221bf42b38979183e1f7c1a5839187621a5435383538a621f721a5c40d07210b1e0368083093a127c241821918921f7c1638c0906961fac32883b1042209f430b86950bda1a9c36b853106a610443f287dd0a3e26f430787a5054a214a1a9c8f50f1d0d2e604834b0fd61044328821104fa189c01687dd0a520b044de860f0a9a1e94123875c869730243f586510762084413e86170c4e1a2436087dd0f1e1034023821f048e254a163c3b1042208643f586170d2a1a24353876d0a62287c016854d0fba0d2c160c6610a520e9c46f42a9840622ca041c06d0552020a15dc5e70bc2208c4ab87f885531f2c10c82a918ce076c2f085e709a6133c15d82c701e228941a9852505822d721a9cc6706a6206a163c21918ce076c3f28525058e1f9a15dc7df099e120c63382bb0fd50aa626984cf05521bf43f242a9843230540ed852b081e03c415481f783ee1f9a154c81d05522042207c2190fca103c3f542bb8fc6179c2ed85e104320fb42238cb912761dcc382871105760f8214ec4cf0fc9020e04187ca82c305840af8ca08107020c6338083053a1f7a078c413001a14bc50084a101f603c44d9434b8de232c214ec5f90fd2165c14e42798ada1f9a0b6c8f5149e20da041c7cb00da120c10c82110fbe17e413c8651182a1bf40b68083144a1f7417b861d0695020e37e8529010618a20b6cba5182a19442fc821107621f8c3c787e50c3a284402385ed0d121c3c365870107c6226c10a891700d610cc0b68abb0c7d09e603687df04f2120c2fc821104321fac37e81db0a56020c60f86ff13d11bf632d851f0df909e63e5862504f122ce29585ce84f330543ef83b104f21f8a1ddc3bb05f22472456c5f91629226e2fc804908920f1a384c5f90e1221f43408a3500920f1a43ec559026a21f200ac5f5002922665ea892290e717bc439428194fe0a021e0c5f90781189e28786269127186c56d4333841e0cca3abc6190ead0e4e32b83929103143c5eb467b8a2a308a244c3ed0cf508562fc84888073085401c4519972623aa168c5f905a1005628c801490e7195454540df8bf2037a432c52317dd0a0630b8280907b0fcc449425f8bea097a3fbc9d100391c6e056871a8d17177c34542cb87e60b2a3e3c017169d0b261f782c88c4f17bc31343f987f223023dbc2fb11990cce2fc83328f67006c4d047a38be22cda1c9c3ed07251dee2fa8b3286cf14441b347098bea2822377c01b13511ace1e78ccc8cf717c454346218be22d521dbc211116900e61db80388b13101433d453187de2762268cc4d10b512c61f98aa487bb0e9c598439788c20f4219ec3cf15990c7e15f8ab28563072447f4279842217e42238617107a25320ffc56d09e506a624589a6815f1594276406d815e01b432e845b056101b618f80af04f207fc03682c1067a319c3f483970b2e20c43c0873f0fba144c0d487e5099e24aa1cbc7cf0fa61f341ee87d4867b319c19e8353861628942cb85310ffe2eac3f987c30762255c3ea85e1142d0cf619e87c6858315b427886ef09e507fe13c831f015e01b41608b6102fe07fc18f87e90f96319c191c7df0b2e20c43c087110f4d0b060578279063e319c03682c1058e04e460b42c798ce1f2c509856d09e20b143ef8ba510621e0438287110ef617e4359878e85830c7c63387e90fca0c2c3e58597099e1f7c3dc829d8fc6122c63e41ff84aa0b0442486390c6e08bc116804d037204fc655417f8ada30442794139827215b427884f305be051c4248ce48273095c209800d137a0b042328467109218e431b81ff027231e40bf832b053a152213cc31f00da02bc25886510cba16241cb8a4104aa0b1c60f87e906a60c8c13c84d10fa61f5c3d1848b02ba1882268c8310efe1d1c268432386a601b4057831f096219741cb82c7144a1c240a486b706451c262138c4509ed1346213832d0fce) (ReplayFast.packedGroup 6 0x3ac129814503f2002405682610df6084c06e84a11872074c19d8ac484c3163c06c886e842702b441f89c10862099c19d8875045d07e61a081f90b1e03641b18aef14c607ee4f884a083f30d046658b27193231a459141d7851e2d840eb81f58bfe08b20ebc1d7029e071c63689ca83af05140e8c849161a15cc3fb41598032005c2c540e1872a1f72024c0eb00660564024851f03a20384003814310f60064630828d014e0e641388199056a00a41a28bf681c30744070815a83a3005c0a5887a82b72b1400e80a702e903862bc80e082030bdc5ad40e189e20d540ad404982b20124075803301c21f7c3f1848b142a1e04388810109160ec45d2870d0f1d04063318bd504aa04045128bbb03a2146c40141d18fc617c41d88a410e9a0744223877f103e134c25741d18be21d3424584470efe2b8c0fa415981d600cc07081590a3e02bc05c856512d213cc0a1814b03a20b3c562801d04da0ad40e9800900a21c6a0e8c33b02b70b641b08c2682b300cc07580e1009204e408f81590c061f8c3ef8cc307da0ec43f487eb0b2e184458b4159958a2b1c117814b0db20e6400e80d100a20984217411f84aa047a09cc56f0676326461c8ccb18d20cd421880ad18a504d6292855c823f2b14563822f0296015c00e41018a4626ea072c56f0731038618e828f01c2039431b846508ce21245948cbf158e02b457586091146063c63884f481cb0a3c586889f0b02160c0538399114609ec0cc885d056903862b68b2901b713e401284f2817b0adc01cc213000100ce3f180eb007200cc05e8c490fbe1fac3dc83ed0b220ec426c80490916167c308859b142629143f38565015e02e44b485430a8a0c8c01682c50e1e035c130848907c200bc38084fd0d62084c34440bd8b221bf4520856d017a150c2a28c45032e067c42540338fbe00e407580330f021f8c06d874d0fd5036e3f183ed0dfa1fa402485a709161f9c32385e1017a1f742898a1c817b15b429181ff09e20b7c5df8845180501d617881a28093305437e8c6680671f7c1d8803901d61c1436887110e7e1ee43f185f907da00cc03a87a50a2a1fa437e87eb14560b1405c87e709a6184c02440758a161f8c03a848b0a6101d63f183ed0f7217e41d887dd0f4e104c12b89bd0ca2083c078848b14960f8450c806905de1f9c05e89b3015e1bf4140810e80671f8c1f687b90762122c5258b6b07c20bbc01987a502b2083c124807502ba01cc11e82ab0d6100ce3ee852300d21f8c1f685f900de1e3c05e84130dfa00cc1628a2a817b095c0068413136600cc194810f05be00a41d640b98a3e29aa038c0a704e901261078690808f02f442240398f721f943ef842d18ce036c312830b01d6096c3f187e9142614341d8848b07da011c3d2813300e21ca43a987810726191c32685e50202156401c80490892226c255870b017213ea01cc13307da122c26783b112ba0be417d86810d0e19fc3728289007220ac1b3815b03ae1cf43a2811f0d86294c332403981ca038452587130e2e1d0401c8aec82030fb41d8850d125e16bc2d8872f0e6e07440fc88c90cf2292c44d80e513f501c628683ed0916133c1d8895d05f20bec39987050e221cfc43e84e10e12226c525836702b21a0c41580710cd9011e21687e90a1a1f7c3f183ed1426122c26783b112ba0be417d836b18ce036c312830b01d6096c0b584810e521d4c3c083930b4e191c32687e70bca04e43c78047020204d42d885590d0e1b9414488f4826b074409a81fa8203112408084aa826b143409a887d035e1ce427dc6cb04451206388873f149621a44ce41398a5e03c409c43958b260e5448885131289114631d895f0c79036e3dc842d0616036c3f5444f8682025a06dc45519361f9460d80e901b510b6075842d0cb61d2c2328467108a22ac31e442d8f721fac60a830b0fbe1f942d687e301b71844223887301b61d321edc64b0c8e0a8c2c889fc81b722bc245875907620fb43db84cf041e1114348868909f60aac394872f01b50e4650c87e68503009c055842b08620d5c4ed81a7090209cc068871b04c20d1400381a284c30d040cf800880db01b43e540d58a520a6a036c7b904c201b432e831c80db03541c8806d0fbe30243f582a5090632c43bf86db0ede1e0438886d10bd2176c52d84d709aa176c3f483db00e619943368281089e114434143db8bce0fa427f8b4a81ab0e4403684830fbe0ec460480d5071d0e46036849d0cc2147c10d869f0537198420683a70c1e2af456a42618f7201b424187df053602fc22d865d0c7e1a3413b86991766307c4368a4107620a94327877f0db60e442ef8261012a10ba1c8c2a50dd6193a14dc61d053a322c3ef806d09062e9c1c887eb0cc20ec43f286270fba14a410d878f07e20a6a1c8c3b1071f18741c84323888e22543b78af109110a560a485b3030b06240c281e102d109e639e8b5a81d71f2c07584cf0bd2179c2ed85e100da120c041827918ce1ee414a87e5085a05fc513429598ce133c2f385e10fbe1f9415287e30fd60b2c1ed85230fb909e63dc80bf0fbe133c3f2851f182a17843f185010fd503ae07587ca822b1e043888a4a81d71f8c08a808300da1f7c13c87b901d6319c2418295085a05fc60f87e914521e0439f87e7058f19ec3d24295822a020c03687df04f2319c24187e5052a))))) (q (q (q (ReplayFast.packedGroup 6 0x239c17283a50986104443041cd8a3e00cc05587da829320143fc8821185a00b43da879f07620bdc26981cd0a2e002c483827f12ba1d0c1b4849b0dee0c32041c033029201b6041806c82fb1c44257414980660cb424f849d0906129420b81490866108422d8c0902fa00b45d38c9b053e07d40fbc277063905f6019814908b61af4196845d083e120c2238177832e1e1c2a44149865a120c0fb8447065a120c0fb847b029200cc24e865d0c7e18ec149828f108a15341ac8ae5128e019411a8411085e09a413581770d6e1f7c5208bb3151e1f720bbc2570c1e023c0be8177175908d65208b5910321dec3ee41f7829200cc196849f093a120c252841709a200b46048ba71936067414f8be303ee1e041d8871111ee0e1c12a8235158a0e6456381c7157d08d600d833b0df6152c2a686c9137e0f0a0fbcc9b174e30245f186110f020ec43998235041e07dc34844d18cba069a0a4c32d090600cc0238149088d12be40085310fe9111e5ea8c09175105260198047065a127c2418139029231142128447056a2fec18e854d04ee2b1462483c398122f8c3c0877f0e221dbc33583c31009011e32e80470c7d1226216884109e111563088ad2875f083c45643878f3a03a43cc405195de216c629805108510cb6019835f094a105c1968ba71936097414f432d870e00cc1af8455065a001405689c110b610c415a845900560d12196c03306be0e1c22a83af084e0cb43f58bd514821fa43f384d30aa214dc48d8748875f00cc219845908ba1af41d7848182961bca1d7c7eb181231243f487e7075e254222ac03308aa0ad45fd84678ae22d3a22ac139006627045b782cf08aa002457a80a70f0e05544b0445586822bbc35e82b118e911463b6889114261922227ca410c91112620880e2888f2bd416782f104ea14fc425438780660d7c60484a5082e00a4055842b086210cc22c86bd150631140778387085a2e9c64d829f088e2f5429083af0c55111e6368197056209ca216c4f7038e13c220ac0ab104d0a7e40e8b25053d0f061ca80ab13822bd40044395804e00a4227435f8cba116c4858451052621141af886d0992130c663841102150dae3da815d11750cd61b2858a864732fc053831d987a09ca185c5d70b9a07941034185900a20743fc82cd1789054e0a9818485f320743fc88210a1e21fc463890085b30ca4193835b07590b1e50d87ca852b27843e542898a4a094c14a426d88622cb4215426798a2241a131c7b90f4a0f043f34067819e019a130c20f0f71084e4d387e683f71e943f3815d0ead07d63128611127e2f8a0ebc1c9054106a61b182ec834f323422841499996014421740eb924a192205fc2b904dd01460538786809305245e640338fbe012401980eb017e2e9c0288c150fd62f543f187e5088e18d4315876d112206a43f340f18fce25443b9873f058d03ae028804918ce07d407880eb00660a3c0d3800308ce212409f8cbe834f0124078803301d60a3c5be87e30916319c02887df07da1f942fa800700062ecc586854d132e32fc094813f02460e642118ad106c60d7c1518bf7056a075c015878106061ccc38881a709be142c1908413082903c66338051009203c40facba70a42115464d8bd50fd6111c315876d1122122c5f141d78916075a0d3c3b10bea0f8426f850d176903c60758033051e014407880ad15d605d413d81b903ea18f2078c0eb00660a3c6338051009203c43ef81a7014e32fc15c814f15a2071c1518b0d0c7a10cc3f285f50fc60fb42ff87690086122c48687011122075e520864c834f05d4139801b002e0ae437940f181d60a3c5e681451092056c0ba8b0d06c60d64055842703f60022028c0eb0066075c0288097833e0a045ce85a1005a02ac1398a81158901de60a8bdf0c8d014601981d7017e0124075828101e2025c05682d904c200a403b828900a2069c2ff82670c06079c13882070c0e2d4a0d3c28105b200a405680770512010c5d28ba7158e08b419d827705f22b9204bc0f101d600cc0eb8281017e01245d38009068209b453180290866069c04b814f040e120c0e98c61158a0d843b282ef060214a430385ff0ed2010c3ef8a0f0762232a078c0eb0066075c14080bf00922e9c129826301e202b416c802900ee084c5d28289179a2b1c02182770ad20cec62d82f988661f7c60a890d0e0a1dcc65e87ea85b302b415a802d09a209c415884ec842702b40148077051208ac57581d304250a26056804113da1c6a03bc04d00ee0102078c0eb0066075c140800919da03c2140c5a3033a2e72078c3410066075c05f80eb04da00a453180970906074c5628ba106c216443b282ef060203c45d283e10e221e043f5874d0fc509b601682b5199e00641674267815a2b14113833b008227b421842618572053c0e28aea83a30a3c0e881f983ce00220ebc04901d600cc0eb819f03f22c1c093826102ce07b40f786b484c303ac5e6828b051a0ac4130884283f303ac019804903ae07e40cf813b027e31641cc80d906b221dc130c9df107d07e60cf8003051e2b445be8273014e20cc65f8c6d18b1075e075803303ae099c130822d0466095436c827304e2065c0ce82b503f200a40048b530b5201445d0801c84c32b14145833b03f2002405682610862037461c426781d6099c0a782b9038e0714636826e84cf) (q (ReplayFast.packedGroup 6 0x38c285807900560c0407f80830066227401f89c1039a304c05f82638fbe098c3f241f98e661cfc1bb8bd8839b198413f86bd031e08042e982b104dd038e03c80ff0026020c019803f0cc2038c0f185cf0512061e3ef87e511c2098a071c033012e0e94013889d0cc2270403e80e308ba12fc25d8065011a1bfa071c3690856029c00e82010b9e07cc0eb89b502c902fe4fe87650011025e33085d504021af413f407981fe00fc0418033113a198459c818700f2038c2de8097056a270413f845908ba2b1405f86f2812f16d401285bd0052073418085ab01de025c1b6876512962b1400481e70d79038e0198083007e03fc03c8b39030e038c1d283a1005a2b14055841504e6117435e82b9032e242465f40e3913a198407181f9056a270414f827f0ba6116422e86bd0567071c37941f98cc200a40fc80ef1296132c22c845d0d7a104430689090de604fc5dc41f981560a7c13882f104ea174c14686bd10e2331a071c09706da0a2456285d30df207e410340798066020c59c81870cc201e407185bd056a03bc30084ca81c701e41518033010603fc59c82b501de0acc07f808300662ce40c38079056a03bc07c80290546004c1d285c3082a117435e84bb05d22424032808d01c50ba60cb8544856700cc3308449099501e60198083113a00fc07f8b39030e142c5d3825b0cc201e42de81cd04fe10cc0c2802d0b421f743ef87e5059a0ddc39b867918c501e60198083113a00fc07f8079053e00cc15983a100590ace0198b390cc2174c144875f03ae0acc137427f84fe104426142b3939221c4003802d05fe0aca144c7c7139901e60418033113a2ce44e08187015601e401980ab0822041c2e4820385e21af20c3c0ff007e020c019889d0cc2061c10182b5005202ac14485ab072a025c1748b5300120d3c35e8ac503cd0a260e183a5158a09cc5a281bd082d080e01980830cc2061c10d80ff007e22744e0829f0406073401683a113aa168413f875f0d7a018437742039386173c56282cf0b1a1d7c0e38cbe830f03fc0418033113a198414486ff030e0ad401480ab085610c435e84bb03861dac2d58541038209ca0c3c29f030e073401683a113aa080c13f430d900a20743bd87f8851303fc00980830066227401f8ba704b61984208818505120a8c15a80290156041c07c842b011a10cc22c845d0d7a019448481e7139a09dc0e085cf0b220aa43ee87e5060f1e8c3ef42a98c222c22144c289053f0c341034289830e073401683a113aa130c101c6bd05622f720e6c029078216aa0c3c1c313860e84435832c81ff020c01986610a56047400880ff093a127c0168203039a094c3078187096607bc2ea41cd810600cc44e86610a56047407f849d093e00b41018011007e0a7c15186c9173607a415485d51386060c1c481c7003a029c13982770fbe073459f83b1051218443ee825f0fc90a7e44e8661040614ac14f82a913860ccc1838275033a1d7a07fc03301061984295811d0022227407f802704060f0c129818703122e6c0b1814513820c8a1e1c08301fe080c01380330cc214ac08e8011007e22741e186c917360aa44e18183038e105e35e883f0b190f0e04180ff00661984295811d00222274101852b053e0aa44e1832d0667029c00e81d716a10cb6541842a853f009c01581eb12d609d41378183014e055207fc03301061984295811d113a03fc129860f053e0ad44e08981028a04ec191c6bd06590a7e01480ab08561af425d82050ed503fe01980830cc214ac08e889d01fe0ad401683a104fe117435e820513aa06f40fbc1d704dd03fe0418033005203fc2d580ab0a562274330841508ba1af410285cf037a075c13940ff8066020c07f82a3015600a4330852b023a00fc5ab8205032e1dac139838904ee1f7c59f83b103ee0ccc3c74289841e07de3c587bb0f8601bc17b82cd0a1e29c20e6c8050f920ccc3cf40ff81561984295811d113a02e64e0807980f203fc0828306807f00cc04186610a3e00fc24e849f017207dc01681cd05121b240f181e9116e173c2bd839885130a2405386d90b0e1bbc00e83a511ba22da144c27104ea2b140ef88b6839b127c28f86610dfe12cc0e686c9046b078c2ea41f7817200cc01f849f093a020c28f8661043620d401681cd0d92078c2ea88b70b9e12b42c380a7085e31141a28007145d073644e81cd014e21ec0aa8b1a839b0c1c13a845d033210bc6228a2e817300cc01f849f093a020c28f8661023a00440168203116e08d405381f7010600cc01f86610a3e047400882890906198408e87df0f1e23d43dc403f8106147c0198661039a02e401583a1056a0a7c01f827f08ba1af42c389d5061b06dc414429f8742147c330811d04fe117435e8587040a275213fc4c9188610aa05cc0330106073405c827f007e0a7c016830d08b2117435e890909010c36330885b061a0c8c0a1814b06590da642d8199031e0cb619b8008861b2b1414683a515510a7e01f851f113a198401686ff0fb6029c2c3887b09e205543b08c4504de109c25d8b8c807f004c28f889d0cc2104410d87db014e00fc4dc858710f6023427881550ec2311413784270d920ad40f184bf0ba909fe019851f0cc20474008802d040622dc11a845d014e10aa11ac2030a3e161c00e82a9028e25ac0c140b98cc202e42b28c450df2) (ReplayFast.packedGroup 6 0x11c645865d08b60a3c31f4047808201c4033803f0066011c041815900a22b142c58481037a2baa028c033007e0104028807100ce020c02387eb17aa302429182a3081a11641d182df06b20c841778427090601e2041c523010501e6520844f0f021dfc388873f00f2176c2f883130a1101e603c815d015a22a440f40ad8a2a07ea03cca970f620fa4454823911f1019e01984d100f2019c0568ac50b1e005c0f382b2815b116419d8cc70d920ad40f4854a80f304e403385710d7a0e640ce853f198e0ad2038c051008201c4071828f191501c60288041006600fc2068523008e3024038847b17aa020c05683a305be0cac03c800e815b2b145ee858a810713cc278814302960b7c0ad40798a4600cc08f82550032006c22c82df0b66083424484f102ca109c2a68483167207cc0c58a410c8e1dfc3a387e709a614e2038c139059d019e5fd8c6d056a1af424f883e80a30104019803f00a204d412e4051881a14bc129860f0cba1faa020c03300a20104645865d08b618fc31d884504d221ba020c051054600cc01f840d0a46011c6048c4900821fac308806701fe113c219877f0fd210543b782b5005607a4351862d04ee2bac0bb8007181e0c0c18e8141014e00741d182df0641019e151861100f22fec2a68787014e0c7413b8082808300cc0238c49181200fc2918051054601c43f580b917aa03fc2198415056a01ec0f48163015a2bac033804081ff113c3bf876f0fce2dc44b240b98066014415180470fd6312460480b917f615342b887870d7a029c2158483063a09dc14440b98066014403cc2b5093e119c03c408388a219aa03ccc6d0d7a1052038c40d001a095c66e82b5005601e2028c05100e200cc01f8083191501c60288071191501e6206852f001a047412b8ad5098200ea038c07100560144019803f081a197422d863f0c76069c4de8291108a11ec211820d07460d8c03c81f302ca001c18183210a16098a038c051006601c46454083881a197422d863f052621141d181ce80e32ce41af4051806600fc2068523008e020c080800f0dfe01440158ad5097a12d442d807080a304040418033008e00fc291805102ce02e4016849d138203fa028c033008e0142080c0830066011c01f85230202009c03d8163015a0104033831c82c7009c015817d0012058c09e8c0c82fb0b5421686bd066e120c6048be302ab1e0438881498fbe1e3c1d888f6820300fc0198083008e148c02880b9005a12744e0810102aa04f40ac814909ee26d416f8bf5003905564be8100829305640eb410182aa20ba05cc047093e02ac05c4051812e00b424e8050812f127c1e040838066011c01f85230106025c080802b029201c400280ad063a0bc413a82a100321af41a2807880e305dc0cc826f04ea01c405381d709e50526015819d164207bc0a488bd02ed05260a489a482ef28bc0aac2d5001105260388c0c8203148c023809702ce0402023c45b008d0406016849d138203fc028c33f00a211740bb86bc81ff04040a4815505aa0b7c27780ff0011055658d84f682932c6c2794101820213dc278815902a9040616a82df001201c427980ff97ea162a038c76100e2055205fc59701d5025e05582030829020e2918033081a003408e82570cba020c013803b0972270403e8be6810708240b4813d136a2ac40c4403f806600fc036407984d610ba032c7f302021eba01fc08300662274330803f174e03fc03c8065012e168c0f581f103ca2ecc1378277158a0a341d2845904fe120c05f850b029102fe5d386610436175c0e7854d07d602fc0c240978066020c330803f01fe019403c889d174e025c15181e303d205f4285828117aa061c1d285c3158a0e6463b8129039a2ecc3f287dd0fbe21fc3978891110607e46058643118907e65ba864a839b2ecc40287b502ba0be20c3c0830066227403c8065007e03fc330809703d2078c0be82810a162e9c5c6854d0ebe06140c384830fca1f743ef82cd13ca1e045ba8212830f07a40c38aeb063a32fc0e386bd098613242088c42830f2b1413482b106b210a20c2cc2d061905f64e185cf158a0e6457580170565025e5d3803301c609dc56283a5039a120c04b850b05d22ecc0a4c1490fca2dd43ee87df059a084c33a817d0f01052640287f9185a2a3a04bc03301c62b141d286610436025a071c27104de029c05682b9197d025e0158027174e00cc33085ad094a025c2ea85cd0906077c10080e30ebe09bc35e8277039e0fac0a480bf8fba1f7c05f88e105ad02fe3f28b75059a19d4532406580f203fc041803f00ca168c0c3406580f203fc0418033113a00fc5d3825b017e120c0fc82a303c607a40c280650a162dd43ef86110c961e04388835280cb096c019889d030a120c0098ba70cc217542e784b70966153437f806515d609dc1448b7511ca1e92144c6110c96234433541f9817e120c03c80ff0026020c019889d007e2e9c12d8661051212dc1d284ad096607e401586ff164201940028bca80cb251c04689b900ca033c18e4289817e120c03c80ff010600cc44e803f174e096c330828903f3142c174818516ea1f743ef821303f21e02174c19d01c61512144c5d50b9a077c07181f78ebe07da071c071139902fe03c80ff010600cc01f866101c6142c05f81e90512170c2a2818685132e341448262817f))) (q (ReplayFast.packedGroup 6 0x52c305898b07a504e60308005000600fc13d885b15ca30740e88a3880c3015c09c83d900c22c342c1856d051e08e402b804d0db205d42ff8b1c87b30a3c0fb8056847301845868057051e0ce444f858100ba08e44e9860b078f13bc1ec43398272015a106c3d107a60d8c412406180ae1974026828f0c6e09ec5568061131606e4116844f0c1213d409c4061841a048c0dc806101a207de2ff822e80c3018400e822f15560d8430484f080af0a3c31f81f700ae09ee230803e83ef0a3c31e863f06ca020400180b1132a007413d803d0f6502c600b80d11555015e147863d0c7e0d940408aad037a262c00e820d01a2048c555404d851e09543b3822d045e00fc02b804d03ee06e400e80b10c7a0d9431f429b8c361f82058c28f04aa08bc02b8767007e01340fb822d024606e40588027034620cc004801d0052196c19c8942816302c418e82b504e107de14781f68273196c32e8651051e1f8c3f2813904aa1d9c117803f0fbe010c3f084350bea121c1d9861b1426191c3c0870507da0f1a09cc13907fa1f820fbcb7915a104e6147865d0fc6196c3f4878f07f619442308b0d0a9a07dc12982390ae60d8c09c83d083ef0a3c32e87e30cb61fa43c783fb08c22c342a6865103ee122c256829b080e20cc05c44ad88c22c34328853500ba20cc0fd43fd8cba1f8c3c784870c360ff432d865114510ff63c0871106190fee3f28651007e1f7c3f084350bea0fec24383b307fa1f7425684a9071212bc38088910dd2249a257c3c5078e0b14021822f157a1824305832a895b0ecc21a87270e4a1c54448892687fb17d421a8a330e062452040c28f0c7a18fc446889f0b06031c630814302e9019e3ee878f0fbe0ff412987a50016091c0a487130e2e01bc33b869d0102010c256828f13a604a425787e900ce196c2bb863c895f1f7428e815d02e112b60a487170dae1e3c03782c686df22fc2ce836f0a0d12ae30f8a8c892f15b453442ff85fe0a42247c48f0207040c25542ff908e0bfa24ac96d0a0d12365508493144112061dc861b0926255a233c133126111762948120815b0574124820f00de02b448f8b0a88871034294844288b311ac1e94121881600344de825702f600a40138ad50b9614b4090818888a7034c23f445180ba157a227c361046631841e7847888931e04327410b95aa00a450084c30996033408542bf8562034c15f44478562034c27c82bf86c20afc4ad801c885318442cb86590a260fcc210848b0bce255a211c4e90aad108657388c4882f0d8423e441588062a4a1e1c7810da2286a1ddc88f0fd50ec63ef84350fc1019e32d874b051e18f44558c61018e019a1d6c92d0fc90e662458155115d0e562498a6e86f309cc13780f50d910dde151826f06e70a943e542439406317c121436d8762268a1b4c7eb087a1f7a1afc2a51405027604e8c3e86b70edc3e5435385e22c64138434f8ee61c743dc861113d2191c4f084390772107420d8095050e17c42f787df0fca29141a78277158a18c417188d8869f27a432582a304e10a1e30889650c5e0d1c05a8286866f014c0044333852a1e0439f83370c3a0cca19bc7d90e5a1f52199c2a50fca25643f4432d8c32186c40543238bee087a186c06f07ea2a720b2c40b02c90bfe31f857513110bee3ff8809086a204217cc7fb101e205c21a8804852318f431d829113110bb63b38ad705622dfa174c77900b618e434c82dd07b10b5e07d84a08573007444f899e8567001403e42a186f20e14265429b8692017400c84950d32182c11742818a4609fe2038b5e8127017412a840b139e024a135c26d09e200ac0f2826b0b9909b627889d50bae09ae18a88ec84d3196c2cc42638cba18f431d825d88de1a6211cc22f158e017446d41ab8f0e13e40a5814303562d8a11ac0cf113d06566718194841b318465f4121824205a2101c74109cd07e624686a883ef27fc3f241a78c7e069c31d41f38ffa14c43f840a181422f420f8c047069907a617d837283cf29e421541e388c215d4148864083bf13541dd41d794fa0b9c2a3835b03be17420e6c205028a06220d6c14109e5069e4cb8a948333125c31f40a9815209b20c3cc870fa506163c787b904960eda0bdc17b007505f620c82d882f7043406480cd07a505de5e88ae918f5059602783d482c70ac40e388c282b729f42a54139880e02e2080c2530ac103fe3c787dd012e1e9205cc7e901721f9a071c495072d03862308c9f0c7e125453a83d6817303843f140af86920072056c09705ee179c4c7409785ee0574126806f16222d6a041c7cf17c223dc3c6407998ca043203ac35d075901c64368ae480db0d841764067857209ca028c07504e9011e0cb856b0a890106330852b023900fe019806d006600fc20680410cc214a41d3860f00a2011c14d821b093a1e22028c071093e03bc2654047808e00cc01f840d008214a4330860f113a0e9c02881ad093a127c56a80670a5205ec01685d50bae07ac0fb40518a5219843d0849d093e114c2bd85870d7a029c1a580cb04e1011e019803f008214a433083a700a2011c0d6849f00e31b2411a82b4808f14a43d0849f008d0146019803f081a010429486610c1e22741d38097008e06b424e8ad500a2019e37f8089069611642108a8280a314a40bd802d0b461752023c0af0aca114a020c0330082) (q (ReplayFast.packedGroup 6 0x1b402688ab0cb600ec31f80cb12e22dec3a585670a9a015c5d98b2f00ca0f4c203840b01fd01965978bb306e6307c0d5803f06da1a4438c86850f021cf442b808506961a6c3ee806509be097c544406d809a159c32d803b0e96307c5bd8b2f00ae15fc31f897100da06ac5d9803f06da1a443c08373010604740424083809a159c32d803b0e96307c5bd8b2f00ae15fc31f897100da06ac5d9803f06da17b436582770fbe1ee41d7878e80db0f4c20383d70c0a102c0088ab9000e054a033cb810fae188c405403b809a22ac068857f1316212402b856711d20ac42be8a05007601b40588447045e01e40338007001e181417586b880db01342bf898b1092015c2b388e91156031c158854d010500ee026857f1316212402b856711d2281445580d1018e0ac42be865b00da00ec1d4806706da2ecc0d58bc71506307c5978373141a0212033c44700ce08ba01dc04d0afe262c424836d00ae159c4748a05176622ac06880c70562153432d839f0076020c0588447045e001c007860506060c9a041c36d140a06ac041827104e60a8c0c5832d176602143c0877f0d221d1c10787c515c214e2042ca051861020e5d981ab183e2cbc348878106e630c201dc1ab007626f460f8ba500f22cbc34886950f021a9c04182a5186e099203cc253045d01b61b688e9140a034406680c7056206a4471831506320014003860f016201b401d840f054e1ee2036cbb303560964046806900fa03e45418b2f06e6307c02a86950f021a9c327859b05e9013602b865b0c7618f4069804d0b320d8400e8845037607140e083730bae173c4ea859100da2a141e6846b079e281418f81690c1e1d6c2a482470632307c2d5864f0306009c3c08259021a1b4455a8069058d01b61b0806d007e0e9c23c404d8cb618ec31e80d303de006c43685c108de11cc1ae85cd03ca0c8c024830b04a6183c1f5804d00f2044401480850b561b9c118404d8092196c31d8465140e11bc50283730b22193c3c087110e0a094c024863b08e606ac232836d08de2814436863d01a610cc1f183e100d20bbc505804d008624343ef404d83ca08c4373813b02f216ac004808b00990c8e32d80d3061600ec14c41ef8cb618ec31e80d304ee015c00e8699108a07041b98b2f0bae173c2c881ef08d6116c1d381ab06da281c02a87810c9e078426787190e7a22043ee41e18926202202acb2f00a905a60f081690b56001c44b41ef8cb6173c2c88b2f06e6015c3ad81ef08f22814203860f07aa091c0218a070c9e1e0436287e506461ee20f7c65b150a00ca02bc5770a3e196c02b41e183de07842e7420784da081c279439182ba03aa0d5c1ab07590976346825d1521045608a85a6823b197408e42d985b20e420d5c1ab0b490e6624283f8835706ac65442b9800e1cea0d5c399052e09a40d585ad18ce1f8c15c87dc852f148c14b42b98bba1f7c1f6848b0bb2255c0d5429788ee0ae414b8446873309a402481ab0b5a1764633837307321f8a135c0fd094109a632e8263092e0a5c44f41ab8fd20eb465481ab0b49081e13581bf040d06ae2bb851f04d213c2040c0810ada1a34446859901a606aa24bc63d0c7e160c4c444778b06140a223c25517050f962b286ec872315b4446863b01a600740e2844712c10b662b9863b10da0d8424b42b98a460ae2157c4f109e61b9c3b08239863e0dfc2a240c5818a2bd207ac79d00de0fc411c40ef8ace27342b2853b0b46168401680ef01ea14f413982ae851b085c2538a0281df03bc07e859105622fdc2db827705b20a3415742d9982a2dcc15187e30fd6223c154416d87c20f9424288fa821f016406983d28183211432d84730e95023e205825500b6023a030c413001a14bc5f389b3000a043c014830305b1005600a8808807700fc23b8049086600ec3ef8a05096a1f8a01dc03f08ee018431c865b0ca210cc3ef803b140a05b203ac27304de03d415a403b84ae14bc006841300ea00a401582b500760304138407580ea2b520b6c7e30fd20fe43ee4061807e11dc0248433095e05b4295836d0fbe0e4440387c10bf2083c25989bd0fe207cc3ac870f102212ac030881287231f7c01f843308ee01242578391096b1ee441b878e87231f7c01f843308ee0124257816d06da14ac4de8a250fba1ee43f08af90bf2083c3ac870f09561f9403087e682db1f7c257803f08ee0124219816d137a28941b687b9137a1f742fc839112321f921c8c52500c2319c10785f9072105b63ef84af007e11dc024843306da12cc3c7816d0f7112ce3e08797122e213c47b44af807e2812256c463007d124620183fb07a6295419b444f93720d4a1fec19f04e50fee5b68b8887b313cc278814b11410e2e02e837188da0f4a0a7c1c7029d0ce602e83d6854f25e45038373041e28143f287df0e6a1f8c2678954851f121c24881d1071508e654f8889154107de5748c8e83bb11ac31f41d18c8e0774325417d87720a9a0bac291113e11c4149863e8167086c656805b159e2db2030c56d00af18ec27883610a4d015614e8690809b00a4059837080930ce409c8061000a000c02b865b0cba0134147804900aa003c0e8831d04e205d452e856d0bf617f415a84f1005205f447341d180ae0a3c030803d03ed05d6147827302ea005c00d81bd08f22c3202ac06100ae0a3c02a8933045e) (ReplayFast.packedGroup 6 0x4162a685650ada00cc6048b65018d02a6604893718121fac65b8b65035618b43b68597015103e63df83b70fa103d61f188f100de1e4205fc46d092102763c7824d0f49014e029856f023e00cc3c3856d0aca027405f87e1092630245b28155145103966048b6501ba031e2cb86490efe1dbc3f587e10c421f7a05fc05d08da100c1e38c54813b15bc029811f0ada2b1405f87eb006615946048b650ae21e1c2a6809d04e209bc0638825014614fc2288c55001206ac17c836d174a13bc31582c30ee61f8c177871102d90276029856f0ada2b1405f87eb0aca30240198b650f0e15341518bc701ea067429f82b501f20274004810518aa017407241058ada1fac019856518122d942a684ef09d60b0c180827f01c903d6151856f00a615b456287eb0aca30240198b650f0e153413980c708a2039205fc19f02862694607807480cf06ac5b2824718120dcc3f58067017e10f43f040bf862602fa033ca1315a5014e2b6803316ca1e1c2b2854d00a610cc15880d118c208bc277860518120dcc47987e90fd606ac2cb8ad280a700cc3c3856f0ada15942a68053158213bc19c8c65026a019a072c1ab17fa0be4469406796ca30241b987eb00ce120c50280e507121fa42cb83e70f061d542d785150f49039626485fd0989019e0d58ca305121e0413b8711088e0522029c1350ada00cc3c385650a9a091c12a8abd0c0a180c2ff8c0906e6014c1c580dd0fd6019c1c4810b0986133415c89f5020a128a06ec80301ea2032033c59707ce1e043bf87830da21dbc3aa8cdb0b5e188428a87aa80a715b42b28c0906e600cc5b2854d0fd61fa45fe87810efe1b443b787e3085214143ee827f19b500ce3c3806300a600cc256834900ba13bc1e986050461014e2b287e90f0e014c01f840b0125014e2b6856500c6306c0298bff0ae2153401f8ae901ca0fac0bb8a570906328c3c086d100ce03740b2c9e318dd019e03387cc81cb15c4574856d0aca018c60d8a6d01ca205c5e081910ff20aec56c862881cb15c40298ae914da15b42b280631836153406e87cd08521f4a06ec59714da20c43bf87830ede1d54528818712061eea05fc7cf10061b3430e8217017d018e2b886bd00c6000c248803e80c71e1c06e8063007e017420a40dd8ae215bc4128415007d018e2b886bd0f0e10ac241803f0b1210543c380c9008615c435e8ca500a615bc2b685650a9a018c53684030756133432887b917fe328c1b980830f020d6c3688c6e80a715c43c380a701ba00fc57480e50b121054248805314ea0ff2072c0e50f0e029c2b88ae9085e20b429f826b04e903963c380a70ae22f4401f40dd8f0e029c2b880e50a7e10c43c380a70ade2b1418e81d301ba00b2072c0e50df5037606e856f178e0b3a097c31d07fa31c2076c22107920adc09740df8926037c54f409380b2118c1e9408f80b609540098093011e05cc171876711aa08c2047c08f04aa102c4a080ed02ca01f20b7c20f099e0924288846681cf14440ae86af0d9e1cf43bf816f01ce0d9c1b781fc82eb102c03884610a6a016452f41038916195438088950e0a22444528727132626440e8810282e322e410e416995d20f441e98b9505ba209209dc1390a5600fc20186610c1e00fc12b82530275054e129840b00b62b5c128820b046104ee20a855708ae29845ca413980e2322a088ca7d12ea0dd4006838c80bf198c3074005800a10c461a805e815322441f34005800a00a4054407180e200fa086c5950fcd03fe0aa8a1481c3033c0e2822b053101c6038897701c21acc2fe8534814b029400440e180e203fc4bb407180e2038407fc5fd072d038623087e700e219743f1800b0fd2169c3c0873302721ee41628b95014e03843f285f70a9e258a070c2e3113e211432040cb8c321f9a038c27b007e038c31f840b108a01c407040bb8cba05d204fc7b9041e027a056c1ed02cd027e3d286730fcd025e3c787b9049e1e92045c7ad10262fcc40a4085813e09d2041c7350f71019e3c683ff0fa5015e17b874f11e100ee24987aa801702143f08083007614ac02b85290026002c0b9849300cd020e04587de8017196c005869300160124045803b0a5214ac02b87ff0fda1ea43c987cf099e085c04b400b811600ec294852b0a1602b405d80830fda1ea43c987bd15120c4c127800b041e26bc35640bb807614a405684cf165e14ac07f40ad807614a429580570f861ebc3f980ad0f31022e01d85290fba02143f0808b0176012404283bf03561f2c10b84cf140e124c1f78c208177015c3f2408b807614ac28580570c4a1f943d287b9059a0574124808b06be02ea060c5eb0bce0ee43f787ab012e1e52045c5f70da61d0433b86cf0e62133c3d2815d16b604cc124817106121c7a033c03b0a521f7402b87e50cb600ec29580850116020c03382f7099e2d6c3d2406780da1d043c187430d4e133c5978b6b0fc611ac57e80670d0a0dcc2fb8ae10c9d022e01d80850a5214ac285805706da022c44e80c10ffe1fb43d486ab02ba0bdc1018712818300ec29487dd00ae1f9432d808b0e9610cc01d8529113a2894042836d03562462045c085007614a402b865b0fbe1f741b687e5165e06ac1f784cf05ee1d6448e843315fa019a042c65b150a00fa041c65b018223ba036c3b90fc101961528854809b00a401385aa8077)))) (q (q (ReplayFast.packedGroup 6 0xac400382d505a602c40a78acb0465022e045812f04d2238a045c39d0746022c1408031007e056423f408b8b0a036436f83430ec502262068115010e03c4044808b00be322a045c0390b090226206860f0112130c2668b3b03310226206860f0436021c07882470562262422d846b08e2265424b81bd06da06ac5208377007601d401580270116128c04484ca80772ecc06587cb034e0a340ae803a81e3103430780870322070c26184cb08662cec1958329057a022c1bd83830216086c3f480f108d6149c47140f1981203c43f541c38322103430781c3001e2af404484cd010e120c0f6829108b611ac50381ab06da149c0f7ca13034d07b60438c0908661fa420687eb03da0df415080f18a861ee42f980f083db1fac604843309062f8c308877f0f721dbc2f98cbb0c5e03c413b86bf03a600b20e1c40d03310646206860f010e070c195800f157a02243f484cd086611bc2348357181206ac0c887eb003603c45648c8b029a27720e1c019081a183c1b08b970986073c04481999402022e2068ad4810f14a433083a70116021c00d83630615021e04580870332103429486610c1e0e9c0e1834b0986022408381091402110c01682bd0582161c17541c38116021c20685290cc2066410d83a7001600fc229847f002e042418584cb03de15940f681c3054216aa0f7c01706162d94175875f03de001c4fa802b13ae2f1c14f41ef890606ac1b684a3004e074c0e18591034d077600d83650615022e1ee8661074e1034294860f03321ae404484cb0702120c26680870356086c005803f13d62d941b684a3000e009c07e80f7145e070c2c885ab034e022c2b48a82834f0dcc02a8448810f066420685290cc2183c1d381a707aa021c35c41a78cc214a40cc840d0c1e0e9c16982dd034e110c0438089082a2e1c26581dd03db00ac01384a283bb070c15083430ed616ac2dd81b70a91069e20c802b0706070a0ccc3a70cc214a42068115801e042a045c3a70cc20b0414f85d68073022c1df8039007e1f82045c2810fbd00e61df81ab0fd21f9c3f58653087a25443b68891154d00d60b583bf035601c40658035100e0ecc04540358cae01c43f08487006a1c04448890e806b195c26c8a4101960ecc24384350c8e1dfc38a841d08360cbc1988657077e06ac08a898305a200d401c414588d619742a98199034d04be235865d0aa6077413183630d31040638088c91541035632e82fe816f02dc18e842b10b210ba05bc0ab10bd01e61fb8af880cb01e4032878080f300fc203807901c60124328829480f300fc3f5861103de07f43288c150802127406a4065807e1b4438880650aae1f8c24580b704061024574878f00de0fd44fc870d00f2094c2978145020208b43e581c1135a2d2a03cc7a5013a05741ef40658e221ccc01f82c500ca10cc1e7845708c21f8c3f58c150916184405b82e10fca322c2f781fd0efe1dbc317827700f208cc3d281290e3d02de01f87dd04561e3c082808e80cb1cfc38886d1007e2ebc3c7806500de120c245849909361f8c188812f0fba0bdc1fb80b7131e179c2f583bd10c609143228508825f29b4645866108010196388821d0e7e1b443c7806f04561f7416e840705a600741e98c33025e04fc3e581ed00ca2d2c1168ac1013a055c0e08025030108ae17b83f713f1087602e846307a610541f5840b080e1f8c3c7813182621f72097c21d158a08ac053812f04e108761b18355043a2b24617422b958a00743bc8b7d03261e3c3d2809d06ee01bc5e7421d85ba0b8c3ee820b91021f92101c3d707a2016c1f584070f1e2edc4fc41fd842627a432583db05460b3c19d856908be10bc0cd8c2483df28a45098c090c9e01241b941ed848e0954032878e83cb085c1c841d7887211020d4cc0917c61e043688cd90481067e13b827d04de1f2a040c08105b106764c7878e832332bc3e5418997662f4c3f984211021061e33084030c1d05e600c83a506c2073a0bbc0250aad05d627983d90296050c05f41718a2a21442f4892a82db10d41cc41178816024c12b807102ea11841cb8535062e20cc0708299004a07040ff8189001a29f2082c153007d03e6067883280af133c02b40f589160d3a063c5f302e10316020845c8147168c0eb4065842e019203ec49f16ad00260518008809f013c004403d807a0022017c02f0011000e001807c81530da43f0405f806615b42b2854d00be02a43f587e90356165c3f0836909262d1a054c5650ada302202fc0310a4a15c43c3856d0aca02a4205805904ae2e1c02f40a9806202a402980330ae21e1c2b685650a9a03d42368403017e0f4c1068043019e0ff40418b651812031407c83b9018d03d63f185650ada00cc02987e9006202a42a687eb0f721f743f085f305ee10e4242883c818f2a6451487810e2203d43c783f70fb90316411880f0ff21e7c1fb84808153149413f40318ada159401980310d6e1fa460487e10b2e1e943ee815d156e0bdc4a440318aca15b460480530066153414080a9058a1fa406287eb0f722d942cb87e103561f7c3d2836d06d2188428a82ab041e05741248b4716560c6c3b984d709aa045c38286d10cd20f2c0188b0a818b15942b682810fd230240198b650a9a031a054c5650fd215942b680530f0e153401982810152148c51784f70246041415180c506ed) (q (ReplayFast.packedGroup 6 0xaba02ac00700162d9433084cb098e0e942dc834301da047c5648c8303160f9459783730f962db45b987eb06da015462b86dc8123041c33084110122048c3074163820e1984208825504360244091c5bd01f6132a08fc123023e03b20adc7e50fd60c1c3ee415983a2264c247415581fa128a05ac6150caa10e44d8862f083610740da8347016a158a06cc03f0806197406c41538cc200fc22b841508060e9c1a580c9039d053e0528c40820326640398100825b1f2c41887810efe1b4400c8164825710145c3805907f5047e1ab8548821f324c41340f1814e02da05fc4f109e60b8c09e8147017e0072051c72f0eda137c316812904ee2f3204ec13d028e1242045c25700b61d9c56b815307aa043c20b403781e225da011c5870af63272010c16f0f49007e428815d0d8d006600f811f0032100c361876f0c2e09f42f98219180e1fa4528862f0aaa153421987e514aa008c010852509e6020c09e808a8047301c2f98219110e04a42798525195d007e08f801908061b0c13e85f30422198401187e50a3e183c1238887043e04a4021801e8047006408f86c30c2e09f42f98211099e1c6401187a504921df2011c40304320104041821f0772010c54987e0803f100c28f837110f500663f180230ede1954528854d0032147c00f812909e5007e3b785f30c2e09f432a862f0866047c361821112de088c021821907a6102c04140198fca1dbc32a85f304fa096c11287e10ede195452887750be6185c13e862f08661534011811f0d86084412d819b003e088c02183d707a6009420382e714fa028c4948019003604345b38a63070a2bdc0d0815a803f1dbc32a8a510be6185c13e862f086604ac29983510e46096c11286db042204b426d86870cde1aec350818d012a10ac24185f3054a0e3c1878037003d026e12583c313c1008e3b7809d029e1fa200fc023003e026a04ec76f0c4a306c528854d0be6185c13e862f023e096c3f187e90fca0eec4e3809d0fcd047e01f811e829f194c648411f8fc2047c3ef876f04fa20e4603827d0ede20e432883b3087a1f943b7827d0c2e17cc319854d0d86225428f84f109e60b1409483c512de0fac123860e823f185c2f98211099e0db438c40178036005c23f411b8a56054c00881cc822b309413940dd81ba036a086ca630942109a07fc3d307aa0afc17340f181e22ddc23a40f198fe18ea076c00700a503a6230864081c3335466b40bd838a033c00e409d81b602f404e866308c214d40708640817b17f404ec97701b61b9c0ca8c670f960cec3f5809d01ba1b843dc814b028602f206ec13d028e02f600e80a517a1027606d86e7067e259c55785a90a89025e3c0871100d72a640a4403b8012322a01ac1e1092603a44074009807600fc54c8009006a302403580fe801300c429184f309e2052c0a180bd05be007416a8bc7012e2b140048270812f01ac04e8035007e2d9460480970f9502f601f831f1871025e1b987a514260792035c0350a4600e401d8031007e13cc27882df05aa047c02986e7155e00ac18f403b806a00e42918031007e13cc278876105be0b5402940358a46037401f81151482032c01d80e309b20c140d5836d140a00d45d2809701e20ec440387ad0ffa1e5c3e08867156e123421d843f0f0201ac38286c50e2203b405e8214806b00fc01d852301ba0454182810d02361f7c3f484350f56202c01a87be8237046c3f4410d8076148c06e803f022a1fa4182810d02371f7c40987ad006a1f0208ac1ff0ada1d8427882390a910436209803f007628140718523035628543c087850e0a1c4439587df0217260c1f682c50952197c53740f1940a0db400780f1100e1ff43cb87c1156e213448b40f18c8e21345d281ab0c8e1e043c287110e5612a41f0838905de0c9416283c50fbd00ee291865d0075039607181da81bb148c02480dd02fe01c206ec0490a46039414b804904d2038c1b980dd140a055408640e583fe15b437384f1063e0b7c16a802b155e014a071cc150016319a058c15d049204cc0b78a428117013c1e940818cba1464040408984321b8466b40538a8a15241bf83428077021c206860f048e02241d1805301160a4413180d90a4e18ec31e87cb06e62624238846b0c3a00ec0dd81ab06da015442187810b222a64327408b810e022c058803e8117021c3f4808714261f843f5840d00a602241ce83a30c1e091c04587b904aa2af40718255010e30242498155156d038e0438c09081a0a041c58387003a124c55b83b900de1e040d487330e22177c10b83e90f960bbc19382c5063e31d43ba89630fc9022e043840d00a6183c123808b01630a04645408b8be608646048493156e1e04368873f191602a43d284f303ea05c43b0827706ed019e54c864680a7021c029840d0c1e086c123808b19161fa406c80b101aa032c0a281ab00cd0366071803e81631f2c30e803b152220cc1588109021e131c0d5836d090607ba01dc373148205140d5836d0075022e04387e9050200c40d5803f0196019e1b6809e80a7153404483a3081a183c04380530dfe046c6458281006200fc2c5806701ca06f40e4866680a70ac40078089073a103404386ff00a60c9c181808b085a00c424b83348117001c15880b1029e08cc565846b1915014e15883a301e2022c23d805315220bac0b180d881e3) (ReplayFast.packedGroup 6 0x1184645803f00422ba400d8005050211840ed87cb032e2dcc2198047010a16444588379083e09dc1e082a305521faa010c03f000a101c00e801b050200ac64580330f960dcc30e8bfd0f721dfc01087e4806700fc07880ee805700fc002840707a6006c140800b03b61f2c05188b101562d4c1a9401d88be229a00dc005003a00fc14080330196006c219877500b21dfc3b78bb10c55006e01f840702d2006c1e883d3172a0b4c359803d158a064c09f80cc803b00fc002828100660074294840702d201c40658051024203943e5802b00ba10cc04a83d080bb2dcc3ba805d0c5500ae294803f080e00ac1cf8bc702ce0a7c178807506420b4c6128193167a2fd203ac39f05fa0e0c61285d1038e2fd2028c071007e00141408b7300661dd4065840700a201763b6889100b331cc10940518c5618b42198277196e05441e9403380e21faa00ec03f000a0a0409c400580b200cc00e80050a9a15ec05c4005803a00cc0388059007e036c0948147029606e40e2805108660014278851f0c0229044328be917760f54137820f0be6010c15187e90bc611543608551044209243d8400580a2007402c80db028e004c0e28141037206fc0a5801b006601c401f84e905b60f341e7805d04e631043e580750eb617fc03b89ed000a01ea03bcb4902f501d60448be880bb00fc02c82db003a036c0a381410296309460b4051803a016406d8141037e052c0a3803300e200fc02e84e9172a0b6c01e8c2507a61f2c59785fd081609b4070401d806601c402c803f15d201d402880db00ba13a45ca82e305b6007441280a5014e0f4c09e87cb165e17f4205820701c1014602c803300ea00fc57480710a9a01445ca82e305b613bc106801d081602940538077012b25d408640778f960a945978095019600ac0d281270fd6020c0ab809915c203aa028c54d00b200cc03a803f15d201c41eb83d10086102c0f38a6112ce10bc416802d06b20d1407e800700a21f2c0c287ea80eb00fc574807500ee10bc5ca8359015d01de01f8ae9041a180430285b300ee0d241eb8489007a04344f8842680ef0b8c2778ac080eb00fc06d814300ba13a45ca82db014a0f6202ecaff09e100ce02c803f0066036c03a8ae9033628c4086833b003a01dc02e8143029e029416b8bd080ef00fc02c803300ea2ba4518810d0676066c06d80dd003a053460b834d014e09ac57a407580b200fc01980db029606e40a081c50a8a20ec0748591022a1f2c418877f0f961fac00c87b880b300fc08f8075016e16841808059003615ac1d48077021a31d42a48c830f961b9c09281bb036e028400981db02e608cc19e87651865028629585d70bfe060203bc059023e01d405b88b10b22043c2a080a1015609d413982a301fa09dc145842b16e610cc1548bc1103a1fe403b89211101028603a80b70a8229f41a0811f0b42016400d83a90ad6168c2c8810f007e1f2c418877f0ede02841e883d5086603fc5b98cbb0fd503fe01f8c33027e049c0b38253023502862fe86010c0a175c10281bf038208b40ed4059823e01d405b88b10b22043c01f8ae914c60cec53e8541020e0074050834900b22e8c24187cb025a27843dd81630f0102de03a811f007e028c05b8ae9020a0434213854303ee03fc4fa410580ea047c05b8b9f007e2ba405187cb054a043c52c8a7d020e23cc1a480590bfa18045b9839b0b9a120c2a687eb18ae0a2205bc56b0ec6151452c81b70ba617ec2e840a3807e07c40238771173e029c21780b7019e041a03ac7e3021e122c03a881d0ff230b44108bc307e6143c38387570476099a03ac48b1766032c08f810f007e1dd4051850b0d3605ac10987810efe1ccc388876f02b6048c082825716e6287c315866b0f9610cc226844b04ee1f941e882c5022213940868129036200ac33f8075024a060410281a3022604dc3388c2a82471f741f981310245058e39f8711045622043cc415b87d6102c09887910247143c3cc40a38eea122c5d980cb007e06242f7812304261e043bf889113ca1dbc05182c50c5619ac219827707ae0f442058cb702a3298405b4123891607ea08fcc8b021f00fc005807108c200dc2fe839714fa332c2178575041903c6149827b01e103be0f1801c810b15242a589cd01de0214458410787ae0f4c2038a7c81ff001c55c40dd81ba051c09e82d7084a007419b8c4080fb07141bc405380a6151407688b1021e06b403e4029805222c207dc51f0b0e0f62066c075181e09ba048c041010d015659783730f4a1f7428b82f7003d01363da804d0ff1005e330851f0dfe00a402a82a10946005a02ac4bf019a07743cd801c802f198428f86ff0052183c00582a1099600b42dc81eb09e213cc02a8017163e239a02ac7dd048e004c2c88b6d079e0714046837906ee01a459787cb00621ed4026cbc30a2e007a018c2470f720064367823e80531044009866100161644014804d020e058c04886030062132c26385b901da2d9402a83e509e21d8418f854881db115c01f40558016198426387e50fba132c2dc85bf074a164402a80ed02a22dcc34d82f711021d043c1806702b62db40cb81cb01fe010c07bc4cf0f721e94099888481db2cbc157869b16e61f843f287dd099e05f2018c4110026041c241849f01fa03ec07b8b65011a0d4c1b9864f0f021cfc3ee820b0062))) (q (q (ReplayFast.packedGroup 6 0x1f8400180110356001430d800705462a641b980130fd602a400787b90cfa1e3c0488a13191630240fa8b470a46002401c8277033e153400682570d7e0494104401386da06ac005865d0092035405d87e90f722ecc04f820f0e3226f4387806a800f186c001800500220db40d584930026002c32e800714261ee4327820f0f021dfc5a187110956133c0a487e70fca26f404040138926186c001800500220db40d587eb0152003c3dc820f0cfa1e3c04887e91426322c60481f5168e2d0c2918009050a0a0c2a6855b09ae135427884f30cfe199416a813d005d003e0018011001e322c09a803a801f10343308529010e094c30740078cba002c30d800500220db40d58269009209743e58a411766085c2498b428007001c3d287dd002200141b680030f1e145c015400780060014008816b000e0db40d5806b0fc21e3c3ee87df0fca1c3c389861b09260fc417b82cd099e143c02b8731112a1bd43ac844509ba138c0af82c9087e06cc09b400780060014008836d035604d403587e10f1e1f7c3dc870f092619f410784ab11ea10cc05487e704ee2972001c0110fbe1f7400180410fd2165c00880050a26001c54c80130fca133c547400787de0bdc02087e90b2e0014008836d094a001c0078625002a186c249888b0729003e5b28c09001e255a003c041000a149408e8c0901be1f82001c411002200140018255000e1984307851f0016001454c87dd0fbe02a43ac87e4800f1fa435b859706da1f843d287dd0fbe124c0ae82f707de1252001c011000a000c3f486b70f72001c107859700261e943ee82f70492007a009c3730fc21f743ef80bb07de302424040078fca133c2cb81ab041e1f843ee861b02f9000e002801106da06ac0058b6500061ee43f287a50fba083c01040038cc2004c20880110a3e183c123800310f221ec1f284f300320424005841100220014003808d01a2113c2e28bc702a9001e00382b3004e272407940038822198428f860f048e00443b0801700be15e400180bd137209cc00ccc2f00a9005e28f8661002213c400b81bf061605341d2800705c9000e3b084110cc2147c30782470016004c02f85870af604240a6808d00d2000c07987cb165e0dcc0188c2d0099005e330851f116e1d84208860f048e004427885cf05ca1644003814d00fa0152008c0050806006c330801d0502147c01280110082008c09584f109e606b416d81bf009e173c00b83d28023009400d801d0a3e061c12382810cc2002c201800500221bfc05f805f0b0e11b41e9809d019e032426685c50742171c24184a30306074c0ab87cb06e6090c44c86cf0daa006435387bf0f1601e43dd4025803a006c201838b01f5007600d801d00520092015c2f702ba01bc1fb824d131e1d4438b85e90dc500a62958253030d00963d287e50036021c330801d016600143ee84cf01820bdc5ad87430d4e067200ec01b0806007402080910fca1f743dc82f70f4a133c0b7827880430bdc2678ce6803b0a74041801d16da10cc00d800b16e600145b280210f721e3c24983b9041e2b7434882a306e61c7449a82f0803b006c005840307a6010c5b98025008202443f2869b003a1f72012c0050036002c5b2840307a6010c01083b916e629843dc87e501061e3c10784cf00de17b410786cb0dae087c11f8a1b04ee0a8c13887ca804300143f0401b8036322c00d840308b21974097846b0c7618fc07c81448037100c00d84590cba11ac24b82350c75006e140800516ca302400d8525017e017c5208a7300cd006e14086b7181200145b287e90b2e019c3c0873f19b22edc283400f892600d44064005807e0014328801b006e00840078c088043038c002401b800a006c07680e2803701c406580050ca200fc00d8c15181210542ab84030276010c35982c5172a021c0558a7d0d36109c241849d005a00845f58179104a063c1008025158a0ddc2a68c2f0c9e1e0439f89e5189617bc5ec4025804a183c11482270395008634d8b730fba1f9400ec2f701ed006e00280e300e2001401f84150aae100c2118b950042030c2c38c08800b00fc00280ed082a155c201801b172a1acc055801d0a9a08340e481c7037a09bc0148a55007a2e6c09340298aae0b1406c813b015a2fd46128c4f05a6120c34d821306d61f940148780803b00fc002855701da006c5ca82c50806105406c8177004204ec00e808714fa1a6c21387e50906084c1b587810eea00a62f789e48043030c52a83fb035a00f200ec01d0009006e00d8005001e007606c8c8a8037001400780ed194a00fc2ab841501b2018c21182e3017e036c0ba8761017a15142d486bf1991003e01f84030aae03b400780630846295417183e5017e05d43b08052801f00fc201800f008214ac0c3815304a60752007c03f0806155c0078093012200a453d400f807e155c0768ca50832100c007844303aa29f41c58a63116227da002c005003631cc032401b807e0014203801d00360a04010802b0016118429a80330f962cbc1b98c81022e18745fe833f010629843c0842b0da2120c250823f047a0ccc06b8160805700fc0028281191600fc002828100421ee41078b730a5e006c09087eb010618443f287e30f1e31cc267806f07ea026c0ef87cb01461644458874d01ae1e0436887110d2209040f48cb4804300fc00282810042) (ReplayFast.packedGroup 4 0x17cc1f9800d0e1e1c443b787290f0218bc0eb828e801b083c2f9843907e6002432a83b914ee0bcc54e81f9001a1dfc3c2876f0e561c8c0eb84370d49003603986550be6083c45781d1001a08dc34786c50d2e19b408c81d904420a14025400d8caa1ca40ac400b82020ee43db820f0be6077c00484d7099e0b44336899103a21a3a004c6550772224c38c8691055a1c3c393877f061a0562000c001042e1f2c02482608003001414d800b000a000c50280e314521e04388800d03560db4348800100d628140718a290f021c441b6801300d206ac34887850e561fa40048a250d5607cc0088435076a1eec26782d0802323c43f740098022002414e401387c61f8c1f687de8023095c030400180160124008800301c600141b987e906da281451487850e561e04388870509ae13542678001052e1f8c16587dc800306ac40882fb0ffe20240b683ed14960e4c4898073000100460028003140a038c04b8a28801b002c0028003140a038c514800d0fc61e0438880050fc212c418687dd0f1e101c174825505d9003600187e30022002c0028003140a038c51487810e221f843dc84b10bee0032008c00b001f00140018a0501c628a43c0806d0d221c443f184cf16d600363f282810fb9001e38e87730f02107420d89e1050d000e00887df000a)) (q (ReplayFast.packedGroup 3 0xc0008c15000a2d9450287e107760ee400681ab0fbe0fb4081800b008a1ee4003804304aa1c4411784b104ee1f740fa862f082614a43bb872b02150036002800107761f84004807f000630545b28a05077e102c00887b9041e17cc006800f0fba16b414080c50fca1e9409982490a2202c40b780e7035e031a008c00908160004001800515ae1de402d808b01a60f5404782dd08f9002600180010fd630540028b65140a1e3c3f080110fc610e400487b8802308640018001182a001403787e10fc60fd454e87110f0203d2004c5f3041e0ee450c806f07ea0c34004848d0e1e133c2cb876f0e2a02d2006c6550872) (ReplayFast.packedGroup 0 0x10fd6000c3f1800900fe))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h32 h60 h96 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u63 := (R (R (R Z4101 u32 32) u96 96) u127 127)
  have good : Claims4 f s1473396 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4118,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1193,Z2260,(R u124 (R u123 Z3086 123) 124)⟩,⟨Z551,Z1491,Z2381,Z3373⟩,⟨Z752,(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R u51 Z2615 51) u59 59),Z3707⟩,⟨Z999,(R u71 Z2002 71),Z2796,Z3883⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4160,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1293,Z2306,(R u57 Z3123 57)⟩,⟨Z610,(R Z1533 u96 96),(R (R Z2433 u107 107) u127 127),Z3446⟩,⟨(R u65 Z821 65),Z1846,Z2685,Z3749⟩,⟨(R Z1051 u69 69),Z2045,Z2835,Z4032⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R u27 Z1346 27) u59 59),Z2337,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z661 70),(R u65 Z1679 65),Z2481,Z3563⟩,⟨Z878,Z1895,Z2742,Z3789⟩,⟨(R u70 Z1097 70),Z2126,Z2896,Z4055⟩⟩,⟨⟨(R Z469 u66 66),Z1451,Z2361,(R u124 Z3307 124)⟩,⟨(R u7 Z700 7),Z1733,Z2564,Z3598⟩,⟨(R u51 (R u27 Z916 27) 51),(R u70 Z1949 70),Z2771,Z3840⟩,⟨(R u71 Z1142 71),(R (R u43 Z2191 43) u59 59),(R u57 Z2923 57),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4133,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1213 u72 72) u96 96),Z2264,(R u124 Z3096 124)⟩,⟨Z570,(R Z1505 u32 32),(R u43 Z2387 43),Z3380⟩,⟨Z778,Z1803,(R (R u51 Z2620 51) u59 59),Z3713⟩,⟨Z1003,Z2011,Z2802,Z4015⟩⟩,⟨⟨(R u71 Z312 71),Z1309,(R Z2324 u105 105),Z3178⟩,⟨Z619,(R u63 Z1550 63),Z2456,Z3488⟩,⟨Z845,Z1850,(R u124 Z2690 124),Z3760⟩,⟨Z1057,(R Z2059 u72 72),(R (R Z2857 u115 115) u127 127),Z4037⟩⟩,⟨⟨Z440,(R u27 Z1377 27),Z2342,(R u63 (R Z3233 u59 59) 63)⟩,⟨(R u70 Z670 70),Z1704,Z2485,Z3569⟩,⟨Z886,(R u6 Z1918 6),(R (R Z2751 u113 113) u125 125),Z3805⟩,⟨(R u70 Z1103 70),Z2141,Z2902,Z4061⟩⟩,⟨⟨Z474,Z1457,Z2366,Z3319⟩,⟨(R u7 Z706 7),(R Z1743 u66 66),Z2579,Z3620⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R u7 Z1967 7),Z2782,Z3866⟩,⟨(R u71 Z1150 71),(R (R u43 Z2196 43) u59 59),(R u57 Z2927 57),(R (R Z4098 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4140,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u57 Z1223 57),(R u124 Z2268 124),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z578,Z1516,(R u63 Z2392 63),Z3386⟩,⟨(R (R Z791 u72 72) u96 96),Z1825,(R u51 Z2651 51),Z3719⟩,⟨Z1034,Z2023,Z2806,Z4020⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1319 u89 89) u122 122),(R (R Z2328 u105 105) u125 125),Z3182⟩,⟨(R Z628 u69 69),(R (R (R Z1583 u91 91) u96 96) u127 127),Z2465,Z3510⟩,⟨Z858,Z1869,(R Z2696 u115 115),Z3776⟩,⟨(R u6 Z1074 6),(R u57 (R u43 Z2067 43) 57),Z2881,Z4043⟩⟩,⟨⟨Z453,Z1415,Z2348,Z3264⟩,⟨(R u70 Z677 70),(R Z1716 u2 2),(R u57 Z2493 57),Z3575⟩,⟨(R Z895 u66 66),(R u6 Z1925 6),Z2755,Z3827⟩,⟨(R u7 Z1118 7),(R (R Z2164 u105 105) u122 122),Z2908,Z4081⟩⟩,⟨⟨(R u43 Z487 43),(R (R Z1477 u89 89) u125 125),Z2371,Z3328⟩,⟨(R u71 Z721 71),(R u43 Z1748 43),(R (R Z2588 u113 113) u122 122),Z3653⟩,⟨Z975,(R u7 Z1977 7),Z2786,Z3875⟩,⟨(R u71 Z1156 71),(R u43 Z2227 43),(R u57 Z2952 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4148,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,Z2280,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z599,(R Z1528 u96 96),(R u63 (R u43 Z2399 43) 63),Z3417⟩,⟨(R u1 Z802 1),Z1838,Z2659,Z3733⟩,⟨Z1041,(R Z2034 u8 8),(R u63 Z2815 63),Z4025⟩⟩,⟨⟨Z391,(R u27 Z1336 27),Z2332,Z3200⟩,⟨(R u6 Z647 6),(R u1 Z1647 1),Z2471,Z3519⟩,⟨Z872,Z1884,Z2722,Z3783⟩,⟨(R u70 Z1089 70),(R u57 (R u43 Z2076 43) 57),Z2888,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z460,(R (R Z1422 u91 91) u96 96),Z2357,Z3278⟩,⟨(R u7 Z691 7),Z1725,Z2541,Z3589⟩,⟨(R u51 Z902 51),(R u70 Z1941 70),Z2766,Z3833⟩,⟨(R u7 Z1127 7),(R Z2169 u122 122),(R u57 Z2915 57),Z4086⟩⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z1486,Z2377,Z3337⟩,⟨(R u71 Z729 71),(R u51 (R u43 Z1760 43) 51),(R (R Z2592 u113 113) u122 122),Z3661⟩,⟨Z989,(R u71 Z1994 71),Z2791,Z3879⟩,⟨Z1176,Z2234,(R u57 Z2956 57),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,(R u124 Z2261 124),(R u124 (R u123 Z3087 123) 124)⟩,⟨Z561,Z1499,Z2382,Z3375⟩,⟨(R (R Z760 u8 8) u32 32),(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R u51 Z2616 51) u59 59),Z3708⟩,⟨Z1000,(R u71 Z2003 71),Z2797,Z3884⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4163,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1294,Z2311,(R u57 Z3124 57)⟩,⟨Z612,Z1534,(R (R Z2434 u107 107) u127 127),Z3469⟩,⟨(R u65 Z824 65),Z1847,(R u124 Z2687 124),Z3756⟩,⟨(R Z1053 u69 69),Z2048,Z2836,Z4034⟩⟩,⟨⟨Z421,(R (R u27 Z1347 27) u59 59),Z2339,(R u63 Z3219 63)⟩,⟨(R u70 Z664 70),(R (R Z1687 u105 105) u113 113),Z2482,Z3564⟩,⟨Z880,(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125),Z3791⟩,⟨(R u70 Z1099 70),Z2130,Z2897,Z4056⟩⟩,⟨⟨(R Z471 u66 66),Z1452,Z2362,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u7 Z701 7),Z1736,Z2565,Z3602⟩,⟨Z925,(R u70 Z1950 70),Z2776,Z3841⟩,⟨(R u71 Z1144 71),(R (R u43 Z2193 43) u59 59),(R u57 Z2924 57),(R (R Z4094 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4135,Z161,Z161⟩,(R (R Z1214 u72 72) u96 96),(R u124 Z2265 124),(R u124 Z3097 124)⟩,⟨Z574,Z1512,(R u63 (R u43 Z2388 43) 63),Z3382⟩,⟨(R (R Z786 u72 72) u96 96),Z1820,Z2647,Z3715⟩,⟨Z1004,Z2016,Z2803,Z4016⟩⟩,⟨⟨(R u71 Z313 71),Z1312,(R (R Z2325 u105 105) u125 125),Z3179⟩,⟨Z622,(R u63 (R u27 Z1552 27) 63),Z2458,Z3491⟩,⟨Z847,Z1851,(R u124 Z2691 124),Z3762⟩,⟨(R u6 Z1063 6),(R Z2060 u72 72),(R (R Z2858 u115 115) u127 127),Z4039⟩⟩,⟨⟨(R Z443 u2 2),(R u27 Z1378 27),Z2343,(R u63 (R Z3234 u59 59) 63)⟩,⟨(R u70 Z673 70),Z1705,Z2486,Z3570⟩,⟨Z889,(R u6 Z1920 6),(R (R Z2752 u113 113) u125 125),Z3817⟩,⟨Z1105,Z2142,Z2905,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u43 Z478 43),Z1462,Z2367,Z3320⟩,⟨(R u71 Z714 71),(R Z1744 u66 66),Z2580,Z3632⟩,⟨Z951,(R u7 Z1968 7),Z2783,Z3868⟩,⟨(R u71 Z1152 71),Z2223,(R u57 Z2928 57),(R (R Z4100 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4142,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1225 57),(R u124 Z2269 124),(R u57 Z3110 57)⟩,⟨Z579,Z1517,(R u63 (R u43 Z2394 43) 63),Z3390⟩,⟨Z792,Z1828,(R u51 Z2653 51),Z3721⟩,⟨Z1035,Z2025,(R u51 Z2807 51),Z4021⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1320 u89 89) u122 122),Z2329,Z3183⟩,⟨(R Z630 u69 69),(R (R Z1584 u96 96) u127 127),Z2466,Z3512⟩,⟨Z860,(R Z1874 u5 5),Z2700,Z3778⟩,⟨(R u6 Z1076 6),(R u57 Z2070 57),Z2884,Z4044⟩⟩,⟨⟨Z454,(R u124 Z1416 124),Z2351,(R u63 Z3266 63)⟩,⟨(R u70 Z679 70),Z1721,(R u57 (R u51 Z2499 51) 57),Z3577⟩,⟨(R Z896 u66 66),(R u70 Z1935 70),Z2758,Z3828⟩,⟨(R u7 Z1120 7),(R (R Z2166 u105 105) u122 122),Z2909,Z4082⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R (R Z1479 u89 89) u125 125),Z2372,Z3331⟩,⟨(R u71 Z723 71),(R u43 Z1751 43),(R (R Z2589 u113 113) u122 122),Z3654⟩,⟨Z976,(R u7 Z1978 7),Z2787,Z3876⟩,⟨Z1158,(R u43 Z2228 43),(R u57 Z2953 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4149,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1290,Z2297,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z602 u5 5),(R Z1529 u96 96),(R u63 (R u43 Z2401 43) 63),Z3437⟩,⟨(R u1 Z809 1),Z1839,Z2660,Z3735⟩,⟨Z1043,(R Z2035 u8 8),(R u63 (R u51 Z2817 51) 63),Z4027⟩⟩,⟨⟨(R u65 Z396 65),(R u27 Z1339 27),Z2334,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u6 Z650 6),(R u1 Z1656 1),Z2472,Z3524⟩,⟨Z873,Z1886,Z2729,Z3784⟩,⟨(R u70 Z1091 70),(R u57 (R u43 Z2078 43) 57),Z2889,Z4051⟩⟩,⟨⟨Z463,Z1428,Z2358,(R u124 Z3301 124)⟩,⟨(R u7 Z694 7),Z1727,Z2548,Z3591⟩,⟨(R u51 Z905 51),(R u70 Z1944 70),Z2767,Z3835⟩,⟨(R u7 Z1129 7),(R u43 Z2179 43),(R u57 Z2916 57),Z4088⟩⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1487,Z2378,Z3339⟩,⟨(R u71 Z730 71),(R u51 (R u43 Z1763 43) 51),(R u51 Z2600 51),Z3689⟩,⟨Z994,(R u71 Z1997 71),Z2792,Z3880⟩,⟨(R (R Z1184 u8 8) u32 32),Z2236,(R u124 (R u123 Z3083 123) 124),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,Z2262,(R u124 (R u123 Z3088 123) 124)⟩,⟨Z566,Z1500,(R u43 Z2383 43),Z3376⟩,⟨Z769,Z1799,(R (R u51 Z2618 51) u59 59),Z3710⟩,⟨Z1001,(R u71 Z2004 71),Z2800,Z3885⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1295,Z2317,Z3158⟩,⟨Z613,(R u63 (R u27 Z1547 27) 63),Z2435,Z3472⟩,⟨(R u65 Z830 65),Z1848,(R u124 Z2688 124),Z3758⟩,⟨(R Z1054 u69 69),Z2051,(R (R Z2853 u115 115) u127 127),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z431,(R (R u27 Z1348 27) u59 59),Z2340,(R u63 Z3231 63)⟩,⟨(R u70 Z667 70),Z1693,Z2483,Z3566⟩,⟨Z882,(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125),Z3792⟩,⟨(R u70 Z1100 70),Z2138,Z2899,Z4058⟩⟩,⟨⟨(R Z472 u66 66),Z1453,Z2363,Z3317⟩,⟨(R u7 Z703 7),(R Z1741 u66 66),Z2566,Z3603⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u70 Z1951 70),Z2780,Z3854⟩,⟨(R u71 Z1146 71),(R (R u43 Z2194 43) u59 59),(R u57 Z2925 57),(R (R Z4095 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4136,Z187,Z187⟩,(R (R Z1215 u72 72) u96 96),(R u124 Z2266 124),(R u124 Z3098 124)⟩,⟨Z575,Z1513,(R u43 Z2389 43),Z3384⟩,⟨(R (R Z789 u72 72) u96 96),Z1823,(R u51 Z2648 51),Z3716⟩,⟨(R Z1027 u5 5),Z2019,Z2804,Z4018⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1317 u89 89) u122 122),(R Z2326 u125 125),Z3180⟩,⟨Z625,(R u63 (R u27 Z1553 27) 63),Z2463,Z3508⟩,⟨Z854,Z1852,Z2692,Z3763⟩,⟨(R u6 Z1067 6),(R Z2061 u72 72),Z2859,Z4040⟩⟩,⟨⟨Z450,(R u27 Z1383 27),Z2345,(R u63 (R Z3236 u59 59) 63)⟩,⟨(R u70 Z674 70),Z1707,Z2487,Z3572⟩,⟨(R Z892 u66 66),(R u6 Z1921 6),Z2753,Z3823⟩,⟨Z1110,Z2154,Z2906,Z4078⟩⟩,⟨⟨(R u43 Z481 43),Z1468,Z2368,Z3321⟩,⟨(R u71 Z717 71),(R Z1745 u66 66),Z2583,Z3641⟩,⟨Z952,(R u7 Z1971 7),Z2784,Z3873⟩,⟨(R u71 Z1153 71),(R u43 Z2224 43),(R (R u57 Z2929 57) u59 59),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4143,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1226 57),(R Z2271 u107 107),(R u57 Z3111 57)⟩,⟨Z580,Z1525,(R u63 Z2396 63),Z3410⟩,⟨(R u1 Z795 1),Z1836,(R u51 Z2654 51),Z3722⟩,⟨Z1037,Z2028,(R u63 Z2808 63),Z4023⟩⟩,⟨⟨(R u1 Z379 1),(R Z1321 u122 122),Z2330,Z3184⟩,⟨(R u6 Z641 6),(R (R (R Z1585 u91 91) u96 96) u127 127),Z2469,Z3515⟩,⟨Z863,Z1879,Z2707,Z3780⟩,⟨(R u6 Z1077 6),(R u57 Z2072 57),Z2886,Z4046⟩⟩,⟨⟨Z457,(R u124 Z1417 124),Z2353,(R u63 Z3267 63)⟩,⟨Z682,Z1722,(R u57 (R u51 Z2502 51) 57),Z3578⟩,⟨(R Z897 u66 66),(R u70 Z1938 70),Z2764,Z3829⟩,⟨(R u7 Z1122 7),(R (R Z2167 u105 105) u122 122),Z2910,Z4083⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R (R Z1480 u89 89) u125 125),Z2374,Z3333⟩,⟨(R u71 Z726 71),(R u51 Z1752 51),(R Z2590 u113 113),Z3656⟩,⟨Z981,(R u71 Z1988 71),Z2788,Z3877⟩,⟨Z1163,(R u43 Z2230 43),(R u57 Z2954 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4151,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1291,Z2299,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z607,(R Z1530 u96 96),Z2410,Z3439⟩,⟨(R u1 Z811 1),Z1842,Z2666,Z3737⟩,⟨Z1045,Z2042,(R u63 (R u51 Z2823 51) 63),Z4028⟩⟩,⟨⟨(R u65 Z399 65),(R (R u27 Z1344 27) u59 59),Z2335,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u6 Z651 6),(R u65 Z1670 65),Z2475,Z3545⟩,⟨Z875,Z1889,Z2730,Z3786⟩,⟨(R u70 Z1093 70),(R u57 (R u43 Z2080 43) 57),Z2891,Z4052⟩⟩,⟨⟨Z466,Z1430,Z2359,(R u124 Z3302 124)⟩,⟨(R u7 Z695 7),Z1730,Z2562,Z3593⟩,⟨(R u51 (R u27 Z907 27) 51),(R u70 Z1946 70),Z2768,Z3837⟩,⟨(R u7 Z1130 7),(R u43 Z2183 43),(R u57 Z2917 57),(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1488,Z2379,Z3341⟩,⟨(R u71 Z732 71),Z1773,(R u51 Z2606 51),Z3690⟩,⟨Z996,(R u71 Z1999 71),Z2793,Z3881⟩,⟨(R (R Z1187 u8 8) u32 32),Z2238,(R u124 (R u123 Z3084 123) 124),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4132,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1210 u72 72) u96 96),(R u124 Z2263 124),(R u124 Z3095 124)⟩,⟨Z567,(R Z1502 u32 32),(R u63 Z2385 63),Z3378⟩,⟨Z772,Z1800,(R (R u51 Z2619 51) u59 59),Z3712⟩,⟨Z1002,Z2005,Z2801,Z3886⟩⟩,⟨⟨(R u71 Z311 71),Z1307,(R (R Z2323 u105 105) u125 125),Z3172⟩,⟨Z616,(R u63 Z1549 63),Z2437,Z3486⟩,⟨(R (R Z840 u89 89) u113 113),Z1849,Z2689,Z3759⟩,⟨(R Z1056 u69 69),Z2054,(R (R Z2854 u115 115) u127 127),Z4036⟩⟩,⟨⟨Z437,Z1375,Z2341,(R u63 (R Z3232 u59 59) 63)⟩,⟨(R u70 Z668 70),Z1701,Z2484,Z3568⟩,⟨Z884,(R u6 Z1915 6),(R Z2750 u125 125),Z3803⟩,⟨(R u70 Z1102 70),Z2140,Z2901,Z4059⟩⟩,⟨⟨(R Z473 u66 66),Z1456,Z2365,Z3318⟩,⟨(R u7 Z704 7),(R Z1742 u66 66),Z2567,Z3613⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1952,Z2781,Z3861⟩,⟨(R u71 Z1148 71),(R (R u43 Z2195 43) u59 59),(R u57 Z2926 57),(R (R Z4097 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4138,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 (R u27 Z1220 27) 57),Z2267,(R u124 (R Z3104 u122 122) 124)⟩,⟨Z577,Z1514,(R u63 Z2390 63),Z3385⟩,⟨(R (R Z790 u72 72) u96 96),Z1824,(R u51 Z2650 51),Z3718⟩,⟨Z1032,Z2022,Z2805,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z368,(R (R Z1318 u89 89) u122 122),(R (R Z2327 u105 105) u125 125),Z3181⟩,⟨(R Z627 u69 69),(R (R (R Z1582 u91 91) u96 96) u127 127),Z2464,Z3509⟩,⟨Z856,Z1860,(R u124 Z2693 124),Z3775⟩,⟨(R u6 Z1071 6),(R Z2063 u72 72),Z2880,Z4041⟩⟩,⟨⟨Z451,Z1389,Z2346,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u70 Z676 70),Z1710,(R u57 (R u51 Z2490 51) 57),Z3574⟩,⟨(R Z894 u66 66),(R u6 Z1923 6),Z2754,Z3826⟩,⟨(R u7 Z1116 7),Z2161,Z2907,Z4079⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R (R Z1476 u89 89) u125 125),Z2369,Z3327⟩,⟨(R u71 Z720 71),Z1746,Z2586,Z3652⟩,⟨Z973,(R u7 Z1976 7),Z2785,Z3874⟩,⟨(R u71 Z1155 71),(R u43 Z2225 43),(R u57 Z2951 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4145,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u27 Z1229 27) 57),Z2276,(R u57 Z3112 57)⟩,⟨Z590,Z1526,(R u63 Z2398 63),Z3415⟩,⟨(R u1 Z798 1),Z1837,(R u51 Z2657 51),Z3724⟩,⟨Z1039,(R Z2033 u8 8),(R u63 (R u51 Z2811 51) 63),Z4024⟩⟩,⟨⟨(R u1 Z386 1),(R u27 Z1328 27),Z2331,Z3198⟩,⟨(R u6 Z642 6),(R u1 Z1644 1),Z2470,Z3517⟩,⟨(R Z866 u2 2),Z1883,Z2721,Z3782⟩,⟨(R u70 Z1086 70),(R u57 Z2074 57),Z2887,Z4049⟩⟩,⟨⟨Z459,(R u124 Z1421 124),Z2356,(R u63 Z3272 63)⟩,⟨Z686,Z1724,(R u57 (R u51 Z2503 51) 57),Z3579⟩,⟨Z898,(R u70 Z1940 70),Z2765,Z3830⟩,⟨(R u7 Z1124 7),(R (R Z2168 u105 105) u122 122),Z2911,Z4085⟩⟩,⟨⟨Z501,Z1481,Z2376,Z3335⟩,⟨(R u71 Z727 71),(R u51 (R u43 Z1754 43) 51),(R (R Z2591 u113 113) u122 122),Z3658⟩,⟨Z987,(R u71 Z1993 71),Z2790,Z3878⟩,⟨Z1170,(R u43 Z2232 43),(R u57 Z2955 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4158,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1292,Z2304,(R u57 Z3122 57)⟩,⟨Z609,(R Z1531 u96 96),Z2412,Z3441⟩,⟨Z814,Z1843,(R u124 Z2684 124),Z3746⟩,⟨Z1048,Z2043,(R u63 (R u51 Z2824 51) 63),Z4030⟩⟩,⟨⟨(R u65 Z405 65),(R (R u27 Z1345 27) u59 59),Z2336,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u6 Z653 6),(R u65 Z1673 65),Z2476,Z3546⟩,⟨Z876,Z1892,Z2736,Z3787⟩,⟨(R u70 Z1095 70),Z2117,Z2895,Z4054⟩⟩,⟨⟨(R Z468 u66 66),Z1450,Z2360,Z3304⟩,⟨(R u7 Z697 7),Z1731,Z2563,Z3596⟩,⟨(R u51 (R u27 Z913 27) 51),(R u70 Z1947 70),Z2770,Z3839⟩,⟨(R u71 Z1139 71),(R u43 Z2185 43),(R u57 Z2918 57),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨Z527,Z1490,Z2380,Z3372⟩,⟨Z735,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u51 Z2610 51),Z3696⟩,⟨Z998,(R u71 Z2000 71),Z2794,Z3882⟩,⟨Z1190,Z2241,(R u124 (R u123 Z3085 123) 124),Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1473396 ok1473396)
