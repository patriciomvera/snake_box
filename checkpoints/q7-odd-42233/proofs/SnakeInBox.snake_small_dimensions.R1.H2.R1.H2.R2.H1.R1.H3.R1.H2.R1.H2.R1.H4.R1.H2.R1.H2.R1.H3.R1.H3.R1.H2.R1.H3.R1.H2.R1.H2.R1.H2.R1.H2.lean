import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2388758 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469639) (lf 155655) (lf 155655)) (lf 7315267629) (lf 51132995625029) (lf 132506789224625)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 12282282134) (lf 53332555767837) (lf 140754603065534)) (node (node (lf 1269787) (lf 139653681234026) (lf 1269787) (lf 1269787)) (lf 869299194305052832) (lf 9445746397716005191840) (lf 3244331)) (node (lf 6644129827) (lf 129207314800843) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 73733) (lf 11275477032) (lf 73733) (lf 73733)) (lf 3288719403) (lf 14497136790) (lf 2072805)) (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (lf 4228276267) (lf 139103322218709) (lf 1157564759124213952)) (node (lf 6241394717) (lf 55531042021443) (lf 15906709733) (lf 3342661)) (node (lf 125906229436579) (lf 15906513101) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 1122313) (lf 15302008932) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 14564270233) (lf 8523833451)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 139101174472877) (lf 15101321435) (lf 3211529)) (node (lf 1302559) (lf 8412670172896167501956) (lf 132506789388457) (lf 3277149)) (node (lf 12282290339) (lf 14966972615) (lf 16175194347) (lf 12885991488))) (node (node (node (lf 1417373) (lf 123155503644696) (lf 1417373) (lf 1417373)) (lf 450611) (lf 122060556427466) (lf 16980484317)) (node (node (lf 10671562903) (lf 125358956118106) (lf 10671562903) (lf 10671562903)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3227925)) (node (lf 8191210140627843104918) (lf 12101460473106039095304) (lf 129758144315562) (lf 3457387)) (node (lf 1044928033423917192) (lf 132506252353743) (lf 9372026984762365821102) (lf 17046683653)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 12544200349672429731860) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 532535) (lf 68725718556701) (lf 141304359002353)) (node (lf 6107127827) (lf 1153027620231053472) (lf 7181475939) (lf 3309873)) (node (lf 93469629776035) (lf 1679437) (lf 132507057873125) (lf 3219847))) (node (node (node (lf 1122437) (lf 12215001142) (lf 1122437) (lf 1122437)) (lf 7449468971) (lf 53332287332425) (lf 1876149)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 11585104751532353863706) (lf 8265136760400524181660) (lf 3195139)) (node (lf 85837127663781805736280084) (lf 55531042086981) (lf 15973810374) (lf 3490121)) (node (lf 6641602578041397330052) (lf 8707854109071898132676) (lf 9298240007368016167116) (lf 1187845))) (node (node (node (lf 6198790635083801870468) (lf 16107315312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751783081) (lf 123709622395033) (lf 1007723)) (node (node (lf 117108525670547) (lf 128656283091016) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 15101321423) (lf 3244301)) (node (lf 6375596059) (lf 13490512067) (lf 1925227) (lf 3408225)) (node (lf 10920688686960707141640) (lf 1712209) (lf 17114734831) (lf 14228168788))) (node (node (node (lf 253969) (lf 138548666662936) (lf 253969) (lf 253969)) (lf 33538661834773) (lf 122060489179290) (lf 2089087)) (node (node (lf 12282224791) (lf 139652607492186) (lf 12282224791) (lf 12282224791)) (lf 864796144030826654) (lf 12986944728738600517712) (lf 3244315)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 68727060930667) (lf 3375473)) (node (lf 7181033515) (lf 132506252353737) (lf 1657386792662171696) (lf 10200743943)))) (node (node (node (node (lf 1204359) (lf 16107233392) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 14832836821) (lf 974947)) (node (node (lf 663569) (lf 125356405981236) (lf 663569) (lf 663569)) (lf 532533) (lf 139103322218715) (lf 141304358904001)) (node (lf 120407060603027) (lf 5570601027) (lf 7181459491) (lf 3424567)) (node (lf 55528894308389) (lf 7315497029) (lf 139104127639781) (lf 3441021))) (node (node (node (lf 73735) (lf 13422960712) (lf 73735) (lf 73735)) (lf 12819243183) (lf 6510288969) (lf 974903)) (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 8389107765) (lf 1826911) (lf 3350935)) (node (lf 14832345243) (lf 125907571876035) (lf 15973531814) (lf 3375445)) (node (lf 10846892702916925472774) (lf 7449862223) (lf 9298240007367613317292) (lf 10201636888))) (node (node (node (lf 368657) (lf 17046839422) (lf 368657) (lf 368657)) (lf 132503030833321) (lf 51133398278171) (lf 1711436586065690716)) (node (node (lf 7822122132367603810436) (lf 119860995244116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8523341871) (lf 140202833862815) (lf 3162383)) (node (lf 12819112095) (lf 13893165251) (lf 109412288176133265261609034) (lf 3375461)) (node (lf 128104984289447) (lf 62128917192781) (lf 140203907735727) (lf 15301640197))) (node (node (node (lf 385055) (lf 105564391079976) (lf 385055) (lf 385055)) (lf 103915996881045) (lf 53332555816989) (lf 14093884496544902529086)) (node (node (lf 84122774184073) (lf 138553498501216) (lf 84122774184073) (lf 84122774184073)) (lf 4362592317) (lf 12986944727638820388896) (lf 3277089)) (node (lf 123708011454621) (lf 58829979639883) (lf 59930565189677) (lf 3482023)) (node (lf 129204361715875) (lf 8855446076609906933904) (lf 132507192107217) (lf 12080701492)))) (node (node (node (node (lf 1597587) (lf 17046757502) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 14564253847) (lf 1007699)) (node (node (lf 1712273) (lf 139650057355316) (lf 1712273) (lf 1712273)) (lf 532521) (lf 121510733455517) (lf 141304224555201)) (node (lf 1286173) (lf 111063963566275) (lf 1603340847750594628) (lf 3522875)) (node (lf 95119098552483) (lf 14832738507) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 1122439) (lf 14630920282) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 14564368585) (lf 8523849851)) (node (node (lf 46732801155093) (lf 128655746220096) (lf 46732801155093) (lf 46732801155093)) (lf 68723570810909) (lf 69825498701855) (lf 3514795)) (node (lf 12684861589) (lf 125908377247941) (lf 16175145161) (lf 3490133)) (node (lf 100617059377319) (lf 16040730831) (lf 69826572574767) (lf 12080685108))) (node (node (node (lf 1417361) (lf 105563317338136) (lf 1417361) (lf 1417361)) (lf 8855234388183685070992) (lf 104576584825608357357961242) (lf 17249050861)) (node (node (lf 87421443301523) (lf 131955623329876) (lf 87421443301523) (lf 87421443301523)) (lf 96114251527134608588390430) (lf 140202699612367) (lf 3293455)) (node (lf 14966579355) (lf 1646665) (lf 130307900137643) (lf 3506533)) (node (lf 128104447385737) (lf 114912858317001) (lf 140203773485263) (lf 16107044869))) (node (node (node (lf 1695889) (lf 123156577386536) (lf 1695889) (lf 1695889)) (lf 93696104730988573316399126) (lf 68725718605901) (lf 141304358887615)) (node (node (lf 972865490711134356) (lf 138553766936676) (lf 972865490711134356) (lf 972865490711134356)) (lf 141300197744801) (lf 123709890896033) (lf 3309863)) (node (lf 1335331) (lf 120410416455883) (lf 62129722662989) (lf 3252619)) (node (lf 3020251173) (lf 6107586627) (lf 141303419347177) (lf 12886007872))))) (node (node (node (node (node (lf 286727) (lf 14630838362) (lf 286727) (lf 286727)) (lf 4094009381) (lf 51132995624981) (lf 9445818464107210014928)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 68725987057741) (lf 140754602934462)) (node (node (lf 50029725442067) (lf 138554572243056) (lf 50029725442067) (lf 50029725442067)) (lf 1153027620231151792) (lf 9445746397716005126304) (lf 3309867)) (node (lf 11208532131) (lf 129207314768067) (lf 68726792429613) (lf 3473785))) (node (node (node (lf 172037) (lf 12080021521) (lf 172037) (lf 172037)) (lf 4228259887) (lf 122060287819926) (lf 2072789)) (node (node (lf 5570256915) (lf 123157516910646) (lf 5570256915) (lf 5570256915)) (lf 11585104751533025017898) (lf 123709890928797) (lf 1157563658807279808)) (node (lf 4093878293) (lf 46734412161093) (lf 1062977070777794724) (lf 3227975)) (node (lf 99517413531813) (lf 14832738501) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 15704342545) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 123709622493385) (lf 8523833435)) (node (node (lf 99516071190675) (lf 119860189937736) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472861) (lf 123710025195727) (lf 3227913)) (node (lf 4228128799) (lf 1630279) (lf 128108474212521) (lf 3277151)) (node (lf 12282355879) (lf 16040714439) (lf 140203907735787) (lf 13422362629))) (node (node (node (lf 1679517) (lf 125354526933016) (lf 1679517) (lf 1679517)) (lf 3691405347) (lf 999920078253801626) (lf 16980484285)) (node (node (lf 12282175639) (lf 128657491050586) (lf 12282175639) (lf 12282175639)) (lf 140200686117023) (lf 1843297) (lf 3277077)) (node (lf 1318945) (lf 12101460473106039078920) (lf 130857655943338) (lf 3342701)) (node (lf 1044931881915957384) (lf 123709085556937) (lf 1974385) (lf 17046741118)))) (node (node (node (node (lf 1204357) (lf 15704342535) (lf 1204357) (lf 1204357)) (lf 11611234469) (lf 12544182333624451366932) (lf 9445818464106941382832)) (node (node (lf 139273) (lf 116560312827956) (lf 139273) (lf 139273)) (lf 450601) (lf 105180088500219139439820828) (lf 141304359002337)) (node (lf 10404368998033204142098) (lf 1153027620096835744) (lf 6778806339) (lf 3391797)) (node (lf 1351717) (lf 5167996997) (lf 139104396091627) (lf 3375485))) (node (node (node (lf 1220741) (lf 12885426193) (lf 1220741) (lf 1220741)) (lf 7449600047) (lf 6510288981) (lf 1745077)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 1548349) (lf 9298167940976811278492) (lf 3219847)) (node (lf 10805813403) (lf 97926681079912863791333380) (lf 15973810342) (lf 3195211)) (node (lf 8412490009117514285188) (lf 1695823) (lf 9298240007368016167084) (lf 1089553))) (node (node (node (lf 7379382255801213173892) (lf 16912449553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849705) (lf 1008925627771322520) (lf 1007707)) (node (node (lf 99516339658901) (lf 131954818023496) (lf 99516339658901) (lf 99516339658901)) (lf 4362592311) (lf 17114603743) (lf 3260685)) (node (lf 6375858207) (lf 13893181639) (lf 61030211084363) (lf 3440993)) (node (lf 97318121824421) (lf 53331750412361) (lf 16175194319) (lf 14630469637))) (node (node (node (lf 385041) (lf 139648178307096) (lf 385041) (lf 385041)) (lf 3557072917) (lf 1810525) (lf 69827243532351)) (node (node (lf 6715326495144419672198) (lf 125359358771296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1144019871287591070) (lf 12986944728738600517664) (lf 3277083)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 62129722712141) (lf 3408241)) (node (lf 10994736874783114616866) (lf 8265082710607389065360) (lf 1657386792661942320) (lf 11274616839)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 14832803989) (lf 974931)) (node (node (lf 1187977) (lf 128654940913716) (lf 1187977) (lf 1187977)) (lf 3557105689) (lf 123709890977949) (lf 141304358772929)) (node (lf 120407194820755) (lf 6644342851) (lf 1876069) (lf 3359035)) (node (lf 55528894341157) (lf 7315628109) (lf 130307900350669) (lf 3473789))) (node (node (node (lf 188423) (lf 14227767313) (lf 188423) (lf 188423)) (lf 16040468655) (lf 6510288921) (lf 8523800631)) (node (node (lf 46731190509587) (lf 119859653066816) (lf 46731190509587) (lf 46731190509587)) (lf 8389107757) (lf 69825498701915) (lf 3416479)) (node (lf 10805813397) (lf 125907840311491) (lf 16175145189) (lf 3391829)) (node (lf 96218610196643) (lf 14027448523) (lf 1957999) (lf 11274616837))) (node (node (node (lf 630801) (lf 92369177608216) (lf 630801) (lf 630801)) (lf 132504104607917) (lf 52232909905995) (lf 1711436586065690684)) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8523341855) (lf 14967070927) (lf 3211535)) (node (lf 14966595743) (lf 13893165251) (lf 109412288176133265261609002) (lf 3391845)) (node (lf 128104447402121) (lf 62128917192777) (lf 17114718443) (lf 15301910628))) (node (node (node (lf 9961593105864873607174) (lf 109962437656616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148056213) (lf 51133398294605) (lf 14093884496544902398014)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 106115691421873) (lf 123710025212121) (lf 3195173)) (node (lf 123708011454617) (lf 12175256455500821782594) (lf 68726792478797) (lf 3359091)) (node (lf 95669055742114) (lf 6107603027) (lf 141303419363561) (lf 12214255623)))) (node (node (node (node (lf 1597603) (lf 10200743953) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 14966907031) (lf 811091)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 532505) (lf 139103053766861) (lf 141303419248833)) (node (lf 6241361947) (lf 1613893) (lf 1603340847750594596) (lf 3309887)) (node (lf 99517145063587) (lf 15906480331) (lf 139104396091621) (lf 3383707))) (node (node (node (lf 1237127) (lf 15033171985) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 14564368537) (lf 8389615723)) (node (node (lf 46732801187861) (lf 131954281152576) (lf 46732801187861) (lf 46732801187861)) (lf 106115557138605) (lf 69825364451407) (lf 3547567)) (node (lf 14832345237) (lf 7822338331541218279556) (lf 16175145129) (lf 3359067)) (node (lf 11745435815) (lf 13893198023) (lf 69826438324303) (lf 12214255621))) (node (node (node (lf 1679505) (lf 109961363914776) (lf 1679505) (lf 1679505)) (lf 8855301943827497320592) (lf 104576584825608357357895706) (lf 17249050845)) (node (node (lf 100615582834835) (lf 138552693194836) (lf 100615582834835) (lf 100615582834835)) (lf 106115691372719) (lf 140202699612319) (lf 3326223)) (node (lf 12819095703) (lf 48933703852101) (lf 130857723322570) (lf 3539301)) (node (lf 128104984289417) (lf 123709085573325) (lf 140203773485231) (lf 16107217008))) (node (node (node (lf 1302663) (lf 125355600674856) (lf 1302663) (lf 1302663)) (lf 105015642742935) (lf 68725718605853) (lf 141304358756543)) (node (node (lf 972861642219094152) (lf 139653278580836) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557105825) (lf 141302345441441) (lf 3522857)) (node (lf 2617548835) (lf 129207314784459) (lf 62129722662957) (lf 3375481)) (node (lf 4094009387) (lf 6107586579) (lf 132507057856721) (lf 13422362631))))) (node (node (node (node (node (lf 286739) (lf 15033171975) (lf 286739) (lf 286739)) (lf 7315234853) (lf 46734814781461) (lf 9445818464107210014896)) (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 104465886920854) (lf 68725987057693) (lf 1153061708313116862)) (node (node (lf 6107144219) (lf 139654083887216) (lf 6107144219) (lf 6107144219)) (lf 1153027620231151776) (lf 9445746397715736690848) (lf 3178801)) (node (lf 11476967587) (lf 981897982156300482) (lf 110016382146554406048989228) (lf 3506553))) (node (node (node (lf 303109) (lf 12080783412) (lf 303109) (lf 303109)) (lf 7449485359) (lf 14899789974) (lf 2072757)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11585104751533025017882) (lf 139103322218701) (lf 3162371)) (node (lf 6241361941) (lf 55530505183301) (lf 16040927431) (lf 3408201)) (node (lf 125905692598437) (lf 15906480325) (lf 139104127590605) (lf 1089543))) (node (node (node (lf 79790579942186610048679940) (lf 15704662122) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91880723694654925561987088) (lf 123709622493337) (lf 1040507)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 1135012671898615964) (lf 140202833862875) (lf 3178765)) (node (lf 6375612447) (lf 1468216364241534982) (lf 132506789159081) (lf 3318163)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 132507192090831) (lf 13422862408))) (node (node (node (lf 1679533) (lf 128653061865496) (lf 1679533) (lf 1679533)) (lf 417827) (lf 122060556427418) (lf 16980353213)) (node (node (lf 10671546515) (lf 131956025983066) (lf 10671546515) (lf 10671546515)) (lf 140200551833775) (lf 53332690051153) (lf 3227927)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 1941613) (lf 3285391)) (node (lf 1044931881915941000) (lf 132505178579145) (lf 62129856946257) (lf 1187847)))) (node (node (node (node (lf 1335429) (lf 15704580202) (lf 1335429) (lf 1335429)) (lf 12684992683) (lf 12544200348022960848916) (lf 9445818463007429755056)) (node (node (lf 270353) (lf 119858847760436) (lf 270353) (lf 270353)) (lf 450585) (lf 123709890978005) (lf 141304359002305)) (node (lf 87421711769747) (lf 1597507) (lf 6778806307) (lf 3424565)) (node (lf 55528088969251) (lf 6241787981) (lf 132507057873101) (lf 3391869))) (node (node (node (lf 1351813) (lf 12886089792) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 5973385289) (lf 138553767657652)) (node (node (lf 84672462880915) (lf 139650191573046) (lf 84672462880915) (lf 84672462880915)) (lf 4362575925) (lf 9298154428528259072156) (lf 3227907)) (node (lf 10537361557) (lf 112713432342723) (lf 15570878630) (lf 3211601)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 9298240007368015970476) (lf 1187973))) (node (node (node (lf 7379454313395251101828) (lf 16912621692) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 1794139) (lf 2072701)) (node (node (lf 117108525703317) (lf 138551887888456) (lf 117108525703317) (lf 117108525703317)) (lf 8523358271) (lf 15101321375) (lf 3293453)) (node (lf 10805829787) (lf 13893181639) (lf 59930565173323) (lf 3490145)) (node (lf 92919941079177) (lf 62128917192783) (lf 16175194287) (lf 14630821978))) (node (node (node (lf 647185) (lf 98967321215016) (lf 647185) (lf 647185)) (lf 33538661720085) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 1144019320927797406) (lf 12986944728738600452128) (lf 3490077)) (node (lf 106113677893785) (lf 8560262142083443753096) (lf 68726792478821) (lf 3441009)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 1657386792527724592) (lf 11275395112)))) (node (node (node (node (lf 1597575) (lf 16912539772) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 990910679573102740) (lf 974899)) (node (node (lf 1319057) (lf 131953475846196) (lf 1319057) (lf 1319057)) (lf 434217) (lf 121510733455565) (lf 141304224686305)) (node (lf 86871888846994) (lf 13624713411) (lf 59930162520133) (lf 3391803)) (node (lf 88253503491431971867082756) (lf 14027432139) (lf 130307900350637) (lf 3506557))) (node (node (node (lf 319495) (lf 14228267092) (lf 319495) (lf 319495)) (lf 11745452199) (lf 5973286937) (lf 974937)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 8389107741) (lf 53332690034719) (lf 3449251)) (node (lf 12684894365) (lf 117111747322053) (lf 15638241481) (lf 3424597)) (node (lf 100616656707747) (lf 14027448519) (lf 69826572574827) (lf 11275378728))) (node (node (node (lf 9887797121271134814212) (lf 98966247473176) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132504104607913) (lf 52232909905947) (lf 1711436586065559612)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 69823216672815) (lf 17114587355) (lf 3244303)) (node (lf 10671579287) (lf 1630403) (lf 131407546245323) (lf 3424613)) (node (lf 97318121808009) (lf 101553310987325458780586000) (lf 16040943823) (lf 15704342533))) (node (node (node (lf 1302673) (lf 116559507521576) (lf 1302673) (lf 1302673)) (lf 103366241058964) (lf 68725718605909) (lf 14093884494345342271550)) (node (node (lf 720660063086346376) (lf 128658162139236) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691421857) (lf 141302345490653) (lf 3227941)) (node (lf 7084274890716363292816) (lf 12175328513094859710530) (lf 68726792478765) (lf 3391859)) (node (lf 128654538801323) (lf 5704933443) (lf 141303419363537) (lf 12214919222)))) (node (node (node (node (lf 873787397950718084) (lf 10201735192) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486564) (lf 14899937478) (lf 811059)) (node (node (lf 1812111379) (lf 109963377180726) (lf 1812111379) (lf 1812111379)) (lf 335897) (lf 139103053766813) (lf 1157564759124345056)) (node (lf 2214830101) (lf 46734143692867) (lf 1603336999258325028) (lf 3350935)) (node (lf 125905424130211) (lf 14027432133) (lf 132507057823949) (lf 3408255))) (node (node (node (lf 1368199) (lf 15033573472) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 15101272265) (lf 8389615707)) (node (node (lf 83417800140907063963435012) (lf 138551351017536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115557138589) (lf 69825364451359) (lf 3383707)) (node (lf 14832607389) (lf 8412634141899923931268) (lf 15638012073) (lf 3391835)) (node (lf 12282306727) (lf 14966972619) (lf 69826438324271) (lf 12214902838))) (node (node (node (lf 1286277) (lf 116558433779736) (lf 1286277) (lf 1286277)) (lf 434227) (lf 104576584816600607743361050) (lf 17249050813)) (node (node (lf 10268893331) (lf 139652204838996) (lf 10268893331) (lf 10268893331)) (lf 106115691372703) (lf 17114587343) (lf 3490067)) (node (lf 14966579351) (lf 12101460473106039095364) (lf 130857723322538) (lf 3359083)) (node (lf 792726454291169416) (lf 123709085573321) (lf 17114718415) (lf 16912449541))) (node (node (node (lf 1433735) (lf 128654135607336) (lf 1433735) (lf 1433735)) (lf 12752183462) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 972865490711134344) (lf 131957099724906) (lf 972865490711134344) (lf 972865490711134344)) (lf 141300197728433) (lf 9445746397716005191888) (lf 3162411)) (node (lf 2885984291) (lf 120410416439491) (lf 68727060930637) (lf 3408249)) (node (lf 7315234859) (lf 12470404363979179180050) (lf 132507057856689) (lf 14227767303))))) (node (node (node (node (node (lf 548883) (lf 15033491552) (lf 548883) (lf 548883)) (lf 7315365933) (lf 12544200349672429731908) (lf 8892402629997261095088)) (node (node (lf 927837191354318982) (lf 105565196386356) (lf 927837191354318982) (lf 927837191354318982)) (lf 450613) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 6107160603) (lf 139654889193596) (lf 6107160603) (lf 6107160603)) (lf 9445602264933595480224) (lf 9445746396616225063072) (lf 3211569)) (node (lf 11476983971) (lf 1053955576194228418) (lf 110016824881924623630434348) (lf 3187075))) (node (node (node (lf 565253) (lf 12214255633) (lf 565253) (lf 565253)) (lf 4228243499) (lf 1777753) (lf 1876181)) (node (node (lf 10134659219) (lf 128655075131446) (lf 10134659219) (lf 10134659219)) (lf 11585104750432842235930) (lf 139103322218653) (lf 3187075)) (node (lf 6241624093) (lf 55531042054213) (lf 16040648871) (lf 3457353)) (node (lf 125906229469349) (lf 15906611405) (lf 139104127590573) (lf 1106053))) (node (node (node (lf 110512261243017) (lf 16107044881) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645356941328) (lf 119311307448473) (lf 8255266907)) (node (node (lf 99516339626131) (lf 125357748158536) (lf 99516339626131) (lf 99516339626131)) (lf 1135011022027194524) (lf 123710025195679) (lf 3195149)) (node (lf 4228112411) (lf 13490512067) (lf 1080992018976014504) (lf 3342687)) (node (lf 1384489) (lf 8781650092566125297862) (lf 132507192090799) (lf 14227767301))) (node (node (node (lf 918828892453732484) (lf 131951596797976) (lf 918828892453732484) (lf 918828892453732484)) (lf 1482805) (lf 120960977551514) (lf 1153060608667254972)) (node (node (lf 12282159251) (lf 138553095848026) (lf 12282159251) (lf 12282159251)) (lf 140200551833759) (lf 53332689952801) (lf 3162395)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 62129722712165) (lf 3342703)) (node (lf 1400875) (lf 132506252353741) (lf 1657386792662171728) (lf 1187975)))) (node (node (node (node (lf 1597573) (lf 16107044871) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 12544200349672429617172) (lf 1007735)) (node (node (lf 401425) (lf 123157382692916) (lf 401425) (lf 401425)) (lf 4362510377) (lf 123709890977997) (lf 141304358904033)) (node (lf 120407194837147) (lf 5033730115) (lf 7181459523) (lf 3359031)) (node (lf 55528357437477) (lf 7315529805) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 1613957) (lf 13422362641) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 5973385241) (lf 1040503)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 8389140541) (lf 9298167940976408625308) (lf 3293443)) (node (lf 12684861595) (lf 117111478853827) (lf 130857454583974) (lf 3227987)) (node (lf 1368103) (lf 7449747535) (lf 9298226494919463764140) (lf 10200743941))) (node (node (node (lf 237585) (lf 17046683665) (lf 237585) (lf 237585)) (lf 106114751766697) (lf 52233044189211) (lf 68726792364093)) (node (node (lf 117110136316053) (lf 139651399532616) (lf 117110136316053) (lf 117110136316053)) (lf 8523341879) (lf 140202833862863) (lf 3326221)) (node (lf 10805829783) (lf 1646791) (lf 59930565173291) (lf 3514795)) (node (lf 128104447402149) (lf 62127843418185) (lf 140203907735759) (lf 15033475168))) (node (node (node (lf 253959) (lf 100066832859176) (lf 253959) (lf 253959)) (lf 11363464594523139899412) (lf 68725987057755) (lf 14093884496544902529118)) (node (node (lf 88520954929301) (lf 131956428636256) (lf 88520954929301) (lf 88520954929301)) (lf 1581121) (lf 12986944728738332016672) (lf 3178785)) (node (lf 123705863938201) (lf 1663051) (lf 59930565189709) (lf 3457393)) (node (lf 129204227498147) (lf 8855446076609906966672) (lf 141303419363565) (lf 12080021511)))) (node (node (node (node (lf 1335443) (lf 17046683655) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 14967054535) (lf 1007715)) (node (node (lf 1450129) (lf 138550545711156) (lf 1450129) (lf 1450129)) (lf 434201) (lf 139103053766869) (lf 141304224686273)) (node (lf 119857371906203) (lf 13624729795) (lf 59930162520101) (lf 3440955)) (node (lf 88255274378863047984037892) (lf 13758980293) (lf 139104127639757) (lf 3539325))) (node (node (node (lf 581639) (lf 14630469649) (lf 581639) (lf 581639)) (lf 12819226795) (lf 15101272277) (lf 25233899608)) (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (lf 68723570810925) (lf 69825498701903) (lf 3482023)) (node (lf 14832378013) (lf 125907840344261) (lf 15638241449) (lf 3473749)) (node (lf 11342766243) (lf 14966989007) (lf 69826572574799) (lf 12080021509))) (node (node (node (lf 1286289) (lf 100065759117336) (lf 1286289) (lf 1286289)) (lf 7084346957107568115856) (lf 104576584825608357357961290) (lf 1711436585126035516)) (node (node (lf 10256632915856673923078) (lf 128657088397396) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 69823216672799) (lf 14967070879) (lf 3260687)) (node (lf 12819095707) (lf 1695943) (lf 131407546245291) (lf 3457381)) (node (lf 128104984289445) (lf 101553901350691461298487312) (lf 16040943791) (lf 15704563818))) (node (node (node (lf 1433745) (lf 119858042454056) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 51133398294557) (lf 141304358887647)) (node (node (lf 7969714099905612644488) (lf 131956697071716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 141300197744829) (lf 141302345474265) (lf 3309861)) (node (lf 8265006124671624773776) (lf 113813212455107) (lf 68727060930661) (lf 3424627)) (node (lf 1417261) (lf 5704933395) (lf 132507191877809) (lf 12885426183)))) (node (node (node (node (lf 1089541) (lf 11274616849) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 14899937430) (lf 13651140118577370775602)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 4228358187) (lf 123709890928845) (lf 1157564759124345024)) (node (lf 4093911069) (lf 55530236715075) (lf 1603340847750348836) (lf 3547567)) (node (lf 99517413499043) (lf 14832771277) (lf 132507057823917) (lf 3441023))) (node (node (node (lf 1630343) (lf 15301640209) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 15101272217) (lf 1024123)) (node (node (lf 83418980732527781374738436) (lf 139650862661696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139101174472885) (lf 12913153249393756454942) (lf 3178761)) (node (lf 8117414157133615939732) (lf 8412670172895966150788) (lf 132506789388489) (lf 3490139)) (node (lf 11745419427) (lf 16040714443) (lf 13503521126143666798638) (lf 12885426181))) (node (node (node (lf 1417349) (lf 119856968712216) (lf 1417349) (lf 1417349)) (lf 3557187619) (lf 122610379350219) (lf 141304224653533)) (node (node (lf 100615985504407) (lf 123159932829786) (lf 100615985504407) (lf 100615985504407)) (lf 140200686117047) (lf 17114587295) (lf 3178773)) (node (lf 14966841503) (lf 12101460469257547055112) (lf 1071986469458493610) (lf 3391851)) (node (lf 1044931881915957412) (lf 132505178595529) (lf 17114718383) (lf 16912523388))) (node (node (node (lf 1695879) (lf 131952670539816) (lf 1695879) (lf 1695879)) (lf 12752183446) (lf 68725987057749) (lf 140754603065566)) (node (node (lf 972865490711117960) (lf 138554169589866) (lf 972865490711117960) (lf 972865490711117960)) (lf 141300197728417) (lf 8302034753247350751392) (lf 3195179)) (node (lf 6644080675) (lf 129206509461699) (lf 68727060930605) (lf 3424633)) (node (lf 4094042157) (lf 1744981) (lf 141303419347121) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p2388758 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28d64288a2709e620f402d80570952117c25888350c5e10ac31b877b0d7a1e6451088450cc2156c2d98a338c8a19ba510c641144128be05c8625104926364c686368e231e0438846b98f461ae420344f389e628bc4128a2d140128c604a8093145528b604a8093052e28b2517c4f509e6289c5178829012e0254144893f105928be04a8093145220b414d8a2d903a28ae07180fc81a3015c3d680e301ce0342514c097012a24fa513c05b00ae12bc26084ac944b0254049829b01fa20724c6c98d0efd288e1938406944316d43374a1f8c2618da4e4c9c90a3527fe04b8093051a27fa50ec1c10a61286e0e0852c9433142428d49a3864e268a48cc9190ea9285e1e985e6942b025c04981bd03b9284e1928518942318ec2b68652941f0d5418c4a0d87ea0fdc387456f8a1215bc194851894171f943d48089016202dc3874a098a1227ae2b385188d531e2435446d38da601ca4f4c097012a0a4414389eb10591c4e4f48713105a1894148882493ef159c4f949398a7a20c248bc53d0a511c4e4f48623106a18844208625104a109c4228097012a245c15586650cba27dc18482c913fa21443178625104a097442286490c4221042848623106a1dec35e87130ee61e641528939020220e433984b108c9281e362805493ef27dc3408a0585be2806143882893ef025c04a89fd0efa1acc4fb82c9061127de12e86490a12025c04a87150eea0a94080830905be19f441484650c6224e441c4917908a27a421389f70c92189441289fd122e025c04a8a0106161a3434b88510b6a2122500c7990592025c04a893510a21a3418549f7812e025418049e9908a213431d89e9106a189c3158841104a15b44fb877d0d661e344f749f78c56209421389fc93d3211442689e9107a11fc50089f69237246c3bf4a018c52209431d842714021df4359878d14070ac432a4a018c5227f441249ff83c606f441449fd8c6e0a4414382950c5e20b4414882110a227ee16f89f9837a09f24fbc84d108a21042b6850913d220f423f863b0ca21e4435a875513e620c442080990126146418d834f08820d9c40e89f58a7a0a7441049f3864e14624f4c84d084e21144f4843d087e10dc418881d106a27c442085090ada0c9c28c87530d661df431b862f05362144349882c93e318a414b882493df0ac432949e993d210dc41a46a58d4e1a924f4c9e9013202542818845109a27bc23a84c1107127be21384cb098210f421f8851107220c440e862f07e6279c4f788410c5220924f4c84d00b6015c2358411106a12bc27b89e9087a20c24f5c9eb105127be31b80b90f0a1ae420449e9908a18ec4f489e71082109c31488250ca21e343c886b30d6a1df439a86370c26102405c89ed887e20724f5c2df061127a64228099012e15942b488490c1a21144f385331081279e31d85090ada0c9c4f2c51912361d524f1c6390caa1e2c35e8799124926761f3899c93c306f40f1473985861ce24efc5cd037e14aa4dbc357136d27761d38067094e16ba19dc3a3067512762348461084a02ac24e811493b7053c0ad83069257127449549d985c2174434249d785be1a0a4eac4490a09274e1a6852893a318bc31b49cf887610824e6c5390a55272e12a8302939324bc31b4985888226124e3c1b303c127161a58420938706d414049c18efa18da4dfc79f137b260431b47278ee21c9a4ddc4c913730d2c21149b78b9614a24dac53b0c0d26ce0e0828093630d0c29849af92b61df24d6c6511357255c3c543af875a0eba4bcc027004625e24d4c2cf0ce51b6e12a83008d6301cc35886da934f0ac415249a587a613ba4d1c3d306c51bee2ce80668d771aec37d49a1896e19d24cfc5a10c1926762ce860c930f16844c3499b85be09fa4ccc9190e69265e0de852a932b13744c9c5dd0cfd26461a78528931f08ec043498d8d6a1d2a1d7c3af0cdd1c2e3c7870a9317130420f49898f1e1d4a4c3c5a300cd26161a7842093070d3c21149818d6a1dfa373c7870dcd25fe33983b10ce125f612a830892f70abc32a45a78b4e019a4bcc47f081d25de1aa842492eb19544b9c77d12e31e3c3c6496f837a0a024a2c027004625124b6c4b10ce525ae259867292d319cc21b84b1083d259e16f828292cb10dc265841e92c7135c212496184aa0c2a4afc48d08c91ce616080668d731ae439c475788161d5c3b8873692bb1c944adc78f0e652566338877b12af1e6c3cc49558aee1f424a9c77f0f021db24a8c4d50849253e2378654929b1c9c3b8878292971af43894949869e250a394c6b90e51251e1a7852c8e471de4391494587e6102a4a1c43908412506349843d0996141249fc2bf061524f629c852e92770c9c28e49398c8e0fcc30f4931878624c22a9c5090ace154a49bc5c10ac524d63178670926714242b685508ebb1e6c3ae4931847e021a497c7530f1e1df248fc91f001124b605784088d6f1adc3ab492b8936019a494c44108411b4e36986c780aa1aae35586c68d4b1a94004470f8012015435287870d8916663cd870e8b2f16642cb8066924f0e0426c8460924b18cc167867092470d3c20e4921864e231248fc0730d521e24369491d8da601ca48dc65112331ad43c849178f361dea48ac0e30841244e0de852c92230a4444d490f9136243614c886e9217242444d8291110924261438289110d) (q (ReplayFast.packedGroup 6 0x23c1224195804a06520cbc025032d035e01980d6836300d40d84345806e0d12195c0270655011604883d48043008402243d781220f5a05ec0230179291631c8934926718ec49943f184162a1219dc099148900be017833a809b02641f84039807201321f5c09907d50fbe04c83ee87db02641f640d38056034a12cc09704b1095e04b825682eb02540ba404980720122025c039009524c601f893081d700ec07541c5807a071212dc09704b505de04a8176867f00bc19f433d805e0cf21a0c02f068106b601681ac835700b40d541a9805a06a249fc397127d2ac602380fc955f0e042304aad86ae14c2555c16d06152aa61e283b70c152a9e30283b90c192a1e1c085d50ab51dc61c08a868ec31dc43b04aa5808e03fa386c7810e191d7e3c7875e9547072c2954aa182560c1254fc3e70a052a762c6858f00cd1b4636880729537132c3414a99890a0ae432a42d785ae2a5e25c86728d9b01543a286cc952b186c28c4a93827613fa548c63b0ad2194a547c46f11a12a3630283a10c1529be53785e6951728844d58a3e951318e432946a98d520022543c46b08c11aae12280550d561c1a542c18503592a0e02380f48ed31da42f44a818c7a11bc3284a7f8ba61a1a53ec5b30d0d29ee258866e94f313543434a778556194a53ac5770ca529ce1a8841c86ff0dfc18c4a718d360fa43054a6f8ca629b64b8876a8df715942ae45ab8b3e1bea2d4c5a900ca16aa535c63b0aa529a613082cf0549299e166889a94cb0704142411f8f221d2c2428655023e13aa3ccc7991249298625284a700cd297e0af82ea94ab0b7406f827e94930abc45c4a4587420faa3bac7750c3d28c619388c292bb101c4ae835e931f00f44c74a2d88520fcc51146d18f0e1b4249fc315070d1e3631d856d0ca11dfe31c86508eab15dc19386510e6b266420346b38f021cd232fc7810ea90bc651688510c5e197c3598a4505e218da399c43912450bc65168851109a18e439988490132025c04a805700b611ac3be877f0f1e1e043c6879f0ca219542b282ab146212bc49f830b0c1220b42d982f112692916068811d084e107c071881d086610bc41e848d106928c63be878f0f1a280c3158824927f11ac3be878f0f1a1ccc424869b14c11ace3598829023a026404a805700b628e414684af103a10fc28246b390521ccc424805700b628e414484af0d3620b232fc7331092025c04a865f10520a24143882d104a1a5c49f465f8e66212408e865f083e196c04c80970cc21acc389465f8e66212432f8099012e196c33086090a4a183232fc0e301a2125c24887331092047420e844b0a72197c2e08712945b1ccc424811d148e28b43998849023a1a3c5224a2d8e6621242e4811d0e662124426883d00ae016c2578a2d0efa1e3c3c6846b0cfe1a445304a2d945a18c441485c90d0e0b7c5324a2d8c6e109c2198a39083e24e640e80e310511cce49c84110e65279e32086709273279c41489390c4a0a1c41249e781a224e4248883d106a1ccc213811d13ce11040718831084a0f4c1a186210c4a2104412832713fa25341ae49e79272196c52a8939906a1ccc213811d00ae016c235884d095e13dc21e843f1062207414b88250c5221042bb89e7108a12ac428862f0c72246a3f3c01906aa03ac21247338e66047420f80e3103a039c20e87ad0fce0d5400e8a2d053a2094410819b14291cce08e846b105218c420e834f10621ccc31b842d147220d2399c41d069e20c4414809501261df43c7873314720a341438835103a209421680ff0c5202bc4208327081d12ae2e9867e81a3047404c80950126015c02d8a49095612a425685050d3220b414d881d0512289407f80d1105112ae311884d023a0264524809500ae016c255850514be210423588390c7a299c42485770ca21e443c0877f012e024c2798a39105a20a43498a3110a22074317829d0c6e208421a893913c1299e34d8a6589e620b2531c1b70a5529864bd882c94bf188402b805b0c4e12b252eca39145a20a252dc77d0f1e1e344bd476f8ee21dba52cc3d306b9295e31b89af080d292602b805b149213dc21b843f095a2956514881c94a718844204a51859a19c2527c56714311b5636a80729237246c31b4a4d947e292e4b9863694530a6c14b882d14522092524c05700b610442544a478d1229162e4867e948716cc30449ff853a27fc4104a418d1a275a3a6c74f0e9928fe31d85690ca1195e4b98656947b18fc32a4a038c7e280a4bdc63f12f528ee42285c30c1126362d985650c111e662f387698f321e6c3b4411d931a20a408e8a39812a024c143828d104a207421d8a35819e03fa513c9ab0ca9263608e84110c5628b4412475389d61954362c9710e911ad6218898d0d4f0f4c21884e889e702540498289053620a440e80e3087603f222fc0e3139d0d9618d8364823b016c02b811d09961354254411d944e20d4258805b00ae13cc41e84a908be28d4424811d0b16026404b86a70d67170430446a78d4e162c2f9855a8d4f170432f411d90a218bc42288510c8211ac3f287a901121af433786730b6608ac2dd842b146e1df43bf86b30d6a1ccc3a9874b09d6050c03986d10d4e1b1432f85330a72210441885090ade0c9c49d89f3081e081408e80548cbf026404b860b0cbe181a35ec7990d7a1dec51bc42b0c6d) (ReplayFast.packedGroup 6 0xc455f87fa967314d44c84b37852e214a589c361105d1bbe0f3855c89d31af431f8b35113213a4447888d08de1bbc445886d16261e7c3ce898112e225ec4438637086610c4542885511122b2c56980e312860b6c16e8b2587822832589c88f111a12cc33982c90f9a2c4a58bc2b30ca607f415144e9966a1af431f88990dde222c4368b0f10da0a6444384e915092b3616d8a0c89d32b2c56982db05ba134c506438f8ce60b4416986550ca213a457b82b3071e1b4a3c0c0d5083d1bbe447886d150a0a64215829d159a26fc42a888f085611fc41187ef0f6e19c433985b3096212e4071841f084a110451b877d0f0a26244ad89710e9a195432882b3056a159437787810b7a16e4449889506ae14cc301855b15f70e541f54acd8856292c16882d3085611fc41187ef0f6e195432882b3056a2b543a5879f0ddd28364128011002a004c39747818b66208c3f787b711221e045068b1711291bbe57b86d1164a1bbc1c78acc941b2bec1938581031a28342034b35962a2b62596c62711b92c5658a86bd0c7e0a5443c8877166a0b24167886f052e2cb2547c47f151d2cd623784b3140626ac3394b338c4e23ea598c48b0d5e1d0258acb15052a21d44108ab3150a0a5c4298ad31596135c26982db002a0044597c0130e552cb65658852965724643294b258d8e2c9448e4b2984a618321e5c3cb09dd2c9e2588ad2964b12dc57b83af09062ae42774b238a9e07aa590c0e301f52c7e1b1882e963b0fdc05a8408962b1af414a887908fe280c56a879095ef12dc57b46bd8d7a226444b8b150c46222a58dc8930b6a225258ac88f162a2aca58cc32706bd2c5e5868888962b19144368b15146e1dec4ab8673160712c441287b9053a2a145818854962b0b241678b13910a2c465658b0f853a2152586c53913212c261a7842495db0d3c2984ae18a1a142c35446bd8d7a2b823a3c6b10e8e12fa35ec6bd15d92bfe1fa83f70d512b960c381f28d7b2b9457f86bc85270a4c4354aff8c8a2b6235ec6bd15b10b2e45f82cb11591af614a8a850c422bfc58486bd0ce52c2e0718984961321ec14b8853085612c40718425083e0d0c2208873064e18dc3be87831312256c393835d09ca101c207861b04d624ea57fc29715fe214a583cb01038210942698ae8960b0bd407a4b0395960b6c16e80e3084a0a04580c1c106ae2ba257fc2c915952bf6258892295f70c9c203861b12750c4e189871895f31b4448e8a0708fa0ca42074af7875e13a257ac3270a3d2bce47b85b511e92bc60c8851a95df07bc2ae4ae595ca2bb614a888095d7054c1834ae9802a004401e4ae786aa14c2572c623052a21d2571c5b314f52b8614a887895bf0d3c29c8add8b8214a256dc5b507a92b6614a888288fb120423e86c6880b186c202851c95af0fd41fb86a495ab260451b46ad81c603e21fdc3fb0d59161e2c380550ec52b4e21d8ad181c6107a567c50f07f21c62566c16509e12b2e071827e959323f41e988c8958f1e743374ac5876a0faa561c2d305a21b4a560c1090e1d2afe1e98360957b024404684ee907320e400a801100261c7255dc6450c9623a255cc1650d5e1bc255bc47d156b0ca4203491f8a16143448f4ab395660a64148886c956721c414a8886950b2a14145829511092a16436828710dd1fc632287f094cf137426f801493b30edc1e0836a87a30f441e686d2935326a4437829d10ad26a6146828b10a52066453856d1149205631b862f0c6222b2408c239047a0622406c1bf0a61201e54e855a900714e429447ff87820ef418c47f9807e00ec21047f5859a0b3c44d47f18ce61f3453347df8fbe1fb6480856d11f51f7e48088fb0faf142428c47a78f4e23f42b688f68f9b18cc4d445f38be617e42ad47ad8f5a10c421a88608f5b2314219885a8073024c01c47a78ad215dc47a479b91d611bc470478f81ce09fa3c4c2090ab91e1e38e846f0e7d1e0631f8a030ca215dc4484779807e00f429847778ab61dd42d841a9830a06a23bac55b041e158a0d4c20b035100763ed801c8ee71f243b947658f821d923a7c7bd0e9d1d163ef87448e7f1f3c39f473d8fc61cf239dc7d70e751cbe3dc872e8e571ed4395471d8f9a1c72043c7ad010d0fc601683f0807300a401c404980520122025c0290095008604580310041021e3d38086802b005404340138026021a008c011010d0076408801c8ee71ffc00e47658ff200723a7c7f500391d1640a801c8e7f201c00e473d9032007239dc80d00391cbe3f8801c8e571fb400e471d9006007203ec07d003901ee03d801c807f00fc00e403d807a007203fc07f003900ee01d801c80ab1c7402a40738e8a01ca004c74500111b2e3b286ca8d5f1d9435743fd8ef20ff2356c7790d591bd63bc86f48dcb1de437246e18ef21b82361c7790d851c7e3c4872a8dff1e2437f46f38f121bca37ec7870df9187e3c0861e8e331e3c3ba47158f1e1cf2376c78f0e291b3e3cd86ce8dbb1e6c39d46d98e3e1c62094c74f025102963a780a48daf1d3c39f461f8eee187a367c7730c3d0ff639783fc82531bb409440a58dba0292039c6d900e51b2e36b807280ab1b3c02a46c98d920152357c6cb00a9002635780088d5b1ab400447e7802a1f9a16bc63305ad249634889d8848f023c1234165811a059205fc023017d0f563228924848b))) (q (ReplayFast.packedGroup 6 0x7e00f8791130200b202ec00d0016003c39787e31669007e00f802d8e3a017c014802d00ba021c3da81bd03ba0784118853b04b61f4c31b408780ba1c74007800d00160a6431b87650c5e2f2a02ec71d001e003400589f904fe1cac14e8bd6803f017c02e802b005a007c3e082910f7218941628274803f007c3e787170f62021c006800b001e00b401582750e5e0a543da87e38e3a1f6e071896e8fa71c7431789fb0fc5021e38b87b10e3a003c006800b010e1cbc14a87b513f21c74014802d05e62c1413d81dc810f0aac007800d0016189404387448e2f00ac007800d001600b414b87b90c4a09d43a282ab010f11fc51e401f8ef6007c3ed871d005200b404387c105321ed429d8b7c810f1c7438b82db05ba021c2e58b9d0e3a0b6c16e8087005600b414a829d0f721ec4556827504f62c1238bc71d0052003c006800b13f21cac14e8b4d0f61007e00f87d30e3a00ac007800d001600b438b89f90e560a545ec47178bc61c5c4ab871d0056003c006800b005a0b2416f82db05ba1f8c043862f0c8a19c42d98aad04f606f43958295053a1ee43d88b0504e91c5e38e805f005200b43e082990f6a06f44fc871703b92f663dc862504ea1d14155857717a1007e38e800f001a002c314872f003e0a5c13f8bd781c61ec25d9c461078a156a0a2c143028a19ca5cdc4df01d21a1c3e2c5270849007e38e801f0c5e1f8c17282e7010e2ecc1ab84dd0f5714c43d2c27b0849007e007800d001618a4397801f17a51c5e118825a803f00b400f800f001a002c314872f0e3a00a416f8b7d166d007e164800f001a002c31087451736007431387c90c521cbc38e87ab0f4a007c5eb876505be1f8c59b87170a861f1431b4bd7801e0034005862905221cba5eac0e3087e262a5cdc00f001a002c314872f17362f4e14887c097370034005800f0c521cbc5cd82950e552f4631f8652979b1a445e64bcf82d613fa5cdc54117352f3616f868097970b7c3f147bd864e27cc30d840a8e3b1c743e082890f792f2623a863d0ca92f1e1f9847508112f1629d852a96872d0c0104bc38dea065a5e0c43f083d2efe08a8464977b16d44f34bbb8ce625fc3a34bb98b6a29aa5dbc1c50a612e5e2dd86d0972b0eec29846bd856e1af24e5c69713951c763de800f001a002c38e87450c4a2eea38ec71d0f7a0a343d8843f15a92dde243865095ab00ac0148b768e3b1ef4007800d00161f3c5dd871d0fc61914015802d0c561f2423f842b04ea1c7415586550f22260440a471d97722e545cb8bb9176e1ef4340869309aa1c72187c30f06e51c7631887cf0016003400787450e3a1e1c31e8ad5177600ac016827495ab002c006800f0e8a017c02e82ab058e1954315879115aa1f225cbcbb7172e2ee2582c02b00522c125cbc68d172d2ee65db87bd001a002c0078bb917770a1c3974bb9805600b4343867f05ee09d25dbc7bd17660b8c5db8b810c621f3c3dc82e3001e003400584df0d061a343488745003a18ac31487c90fa610ac23f86370aee1df44b88ba0976f0a1c3de44db89b611825dac43114992ece2ef85dd010d2ec61198258952f19141698a96934316dc4d04baf869e112a5d6c77b12ae0f525d5c68b0cfd2ea6220841e974f19143394ba5837609241204ba383720b6c1414b93852e2e4c3d84ba18c7e1942528c77b12ae191452847c5885a1f1228ac9710ca2256c38c8515080d2e7e0b98308973b1ed429d8b9b805200b412a81e49733142c28686a4972f1a045cac4df09ba0b840434b93805600a45904b9186520c843874b8f8d9e1e2a5c6c15705d128660c98a188b2b16542c980669717018c03085ae8e7f20f400980110e7d2e2615b85830ca52e1e286825f0e312e1626e8b838bba1a1a5c0c69315352dfe0aa80ea96fb06f40f04b7b8a86011c1b44b798026005401d4b7782e603fa5bac139058d2dce109813d058d2dc62e0852a96df189c45b4b6d8f22280a58fc09101162c7a5b5c3e70a0d2da61f9845896cf094c30447178562191412e877d0ef626044b8895714062c0c339848709121b1c32287170f3e0a94365897f029224725b2c17d03f207aa5b1cb0b16c105fe0bf819696c300e45a64b5f8aee179a356c1730d592d7623c847b15851e5e3c586dd08ad1b6636c879696b705cc2804b5987660fb25abc5010a0e0edc1f64a4f8322293a59bcab3052a13a45ab8039150a2d3459b4b57852a2a1414b8b0b10a52d5626684c915d12d4e3b785e6968302445a04743812a026417885028d97191416885a78b7219c22d2c5a50b4d047636580950132047428346cb812a026428244bf8d9624743a184bf07e61b1c1918b5188e6101a5a7c43f15a12d360b9843f14552d2e21e8922964b2c0c5888a07090615f43284b11890a0ad432a4b0385661af62bf865289d31af43268b35113221b427486a116062c4432286730f3e2604447886d146e2a1414e8b2511152c46167888505922c444364b498a7216cc4c84acd85ba2b325a3c315072e0cf2592c85515962b4c07182dd05b62c944e74b458d8a13b25a1c6c30d912c8e0c08b229683023c2f543d181220f4259fc7e915961fca59ecacb10b11bc6378846088e311c459e456b879e15ac2f34b3d820a1162021c04306bd1bc60ac846682cb059436586f09677070c298445b88b60dbc2ad4abf806e) (q (ReplayFast.packedGroup 6 0xbc43ed881c9403038c14049ff8efa25c451249f581a220f4328847f011124ee02d885100ee01d403c893a9273256c4c4893893db06d413e49e9802e034a4e6c05b10a201dc03a80790c4a24ee4f48a0c908b189414a8a0c9043016c4288577147621223f2c32708fe27923d4cae50ab90bc6178828d105105ee286817b0a350bc602d8851053a0a6c41089fb1059026628485671391024e2e489cc80b7024c40e807900ee01d402d82971419024e03c807700ea016c50680991402016c31780d10cd2144c04a809300b2015c07180f501a6005c27481ad1429026621d807900ee01d402d8a5d1419016e02d80898c5620d202dc62f01a220f421589bf01a2016c02b862507fe12bc426883d08fe10ac31c862f013220b404b8095011216cc33882c912750226068883d0c5e18e43f280890f5227443be878512e21d343bf878d16221594422838f05e2157249dc3010556292c32a4939952a101a418ca270ce113ce23f877e85e3034441e807700ea01e425884b3107213cc232409992720bc421389ff10620a6c40e80e3087620d404c82cd064e034441e862f13da1dec4ab877d12b626243f280890f5227d43de840f0816120430c861b0ce625fc49d84b9040a2be24fac095012602bc07a409993ea16cc17786690b72212404c853b146b0a6441043cb896e0f2a4ffc44117d5026604c871293eb18bc52889ed8c6e109c49c49c1830606aa412c57b140d1d0e0f281e3030606b2279c07500ae0d9403b805903e502660688099012e182c303858b0d410bc6144882881a30bc441a80d11062024c2798a39105a20a45a6881d13ea27fa068c0d105e220d404a809305360a4440e8825088a28d2068c2f1106a024c41680d1086a20745a68a391051047623d84790d8d034608e882d0d26214434d88490c5e27b4426863913a21dec4ab809501a202641788835086e13fc258866f0ce616e42db807500ee01e45f488390efa25c416989ed109a0474416869310a218e434d88490fca02243d486d116062d743d14365802e045208ec2f1106a10dc08e40d185e220d424680d085e30d943a18099012a01dc03a807907e60bc441c843f17cd0d963a1843f06ca2fb4428874313da213404a809300ee01d403c82f117d220e423a89c1081202bc07f49c18c5e256c4e0436597de20b44f6884d17da214431c87430132025403b807500f2109c31782f1085a13fc5f48831096220e423a83f306ca1cc435989570f2219bc5ef85b3167221021b2c099012a024c07f80fd015e106c1b2840c97ef122432a4bf5890e0c8c2034bf3812a024c02b80ff01fa029c0694bf188ea25ea5f7c743087e24e25f6c743087e026404a82f1099613fa571c36f0aca156a505c5b905aa291248dc577123527c64cc8bc68e87207421789f110820a6c416874310a218bc50589c08e871a4c3a14a0b92e2256c4c4829b105a10bc17889ed109a026404b80950c5e18e45ef8831141618dc2b285770ef621244ab869b0a062b8c3044bdf93da213431c82f1012a01dc03a8079087a2c145f48849107215dc5ef4be582fa0a9a505c32713e61ef432986510a3e142c28684870406282a512c63f055e194a4f8c9f110390ec61d683b10bcd27b64f68699105a1a2c04a8be50132289425884ff087e2fae14d881c94530e0c23049ed823a28a44f649138a6e244a5f4c099012a2f9e26084fe97cb12440684a2590a228944208699105a0a2414c82911052208441281a7142928be3bd8957174d28963178a25084e18dc3bd89570efa256c34c882d087e10f421b881d106220d419382cd0ce61864517840a944b1a6441689398512289414d893897c70c9c31b892f0a39287e3598981143e10225f0c56d0a35152e22b854b0cdd27962bb89e497bf11d43284bdd88fe28fa51dc099012e15942b68a3a8e87132c3a14bdb84aa18125ecc2c30b2d2f5e2b38550944718642168a2297a7088c2d347a38ca219542be82b5140d1b5e36b87a29797135c089846487f70e9c09e806687f30fe41fd4b9d8b9613241e34b938a762df60dd852a942716045094b798d1a26545a98b0709be2d56171868296a71a3459ac5df16430b843404b079052004c00880150e9d1ef621687bc960b0fa434d8506804f009c012851e96030154574c7630b092b562e989908017002c5aa4a9d80162de22d2c00b0b491656005859494c3002c58049dd80162ba24d7c00b160d01f6005807c900f002c403407b801601ea01dc00b007501fe005807e807b002c01e47f980161fe201fc00b007d16ae00585aa930f002c530492b80162a723f1c00b13b91f4e00589868e73002c39c47cf801624aa033c00b00cd165e00585968f930e9419e47c196a61e0a1cbc39707091de600587788f73082c0f9471d80161c723dac5b30a611ec62e985308e3b16cc3bc402b831e06343874029935e102a005c7b50f72002c213871d005600a431587c9085e1ec23dac00b084e2e4c38e47b196421ec2395c5d30d011c5e2f8850287af14ec4cb4043864e010a1d7c0e90509096e0b58308810f0b7c5c0405f8822119202ec31f0a161472016c3e10c05007e1d783d6801f132c34784aa801b27cc30b86528017003c006800b003e1dcc315872f17a6003c006800b003e1dcc315872f052a1ed43e982970f6200b438e89f905be0172016c44515a9) (ReplayFast.packedGroup 6 0x2e9a4e2c15708c91e663cc8a0d02be056c5844799847e08ec576419983322c5a094ca0d02521e620ccc19913ee215421389c5150a2d0c4448047069610745bfc53d13b12d0e2138431111e2cde2648acd86ae10724e2c19913ee21544e28889086210b4447888b09922b4a4e2c19913ee215421380e3138927de2138433086a223c44484c91431066656684270332057c3ccc15b083d06665068079140208dc11f85fd11322214542881d033107662a289f6833314ac29e8057112a19144848427111210c4216888f111605cc31386231122225c2bb853106aa2cdc3fc81890332076407e80ff08360334209806709fe0e541e483a10ab61e642da8892966f031406e80f8962f17f44e88898959b215414d828d110e2b344424a6b851a22123b8c69b17b517f63b884dd162e22142fe89088ee31dc453588870d1a0b8c1708b8f0cfd29ae5358b170512221258bc2e705ca2832535c7710c42224452388950c46222c04285dd0cfe29ac32c868b111e2dfc59b88930ab6157454383bb111a14a4298846d07e6061c52b8327111214f458b81c4966f188c4458621112228dc3be898905de2084444834d0a5214f45594b178ab60eec3d54771912e1dc444a8b3705ce0b7c1728a0d110e17745358b170efa25c4512897b0aee15a423588911126249c313888d08ea222a58bcb17110d2cde4428bd70f061c9c3be8971172619fc3b88895112e2cdc34982e305c2223c5068b7f106a20b4542828b051a21545a185290a6e107421d862c96870d0c1a6888907a6208c3db8bdf16860d825efc3cf17be0d74448832317c7189c4454bdf879e0c941ae4bd7972618c4484867f0d260b845bf8636972708fc48482e3171f17745064b6d82e614123b8c5c90cfe1a443b882e7166d1dc633f869116da1dc45064b7f911e109c2198431083e215420e888901c20d2c5064b6d85ca2cde48488848ee31dc4535c631110a0d5c3d547718cfe1a44443868f111e225c3b888910c4e222c215847f14b618da3b8c67f0d22221c347888f112e1dc444282af162e1df44b8897b142229ac4494b178c6e0a6c2138ad110a929ae235846f124e22323b8c0850cfe1a4413b82e88ccb2a043288771111918062a2860c8bfb0b8c1708a0c8bef094c18544f980ae13e42e685cb141a05ac2fe82530bee261c30045fd89f217342e585fd1419198e0af85028bfb015c0b5830b0612199439c815f153d17ee235849114d513e602b8b1709f2198c3e985fd02e20c2a27ccb1709f217ec3048667049a0bec300c1290a0517ee02b866116ce261a27cc0570bf60f9c30087390cce13e41854b1780ae2db43e981710cc2198c2b28529068618844488623111626dc5868355111210b41938b371126142428c87590e520d741e48503162e0c125b6c0570c0a180c12983e7130e1ce43334b3780ae162c2ad8603072a0e1439c84910ccd2c96072807a96471de449b4aff87662bea535c40707e6223231dc2cf04c209e22b7c0d900f5139e0ae815f04fd0f3620d827e86e706dc0f0422181ca044c0564129899a132450640b388fe1e343c9876114d624cc3c586dd0ede1e4432f87950ada142431d89e50ade146c2f385e9064205f40fc83cd04420f4448e871f15fe1aa41b98109016611c415a84e702512c5e0af852b0a522c561e08078962311844464b038aba224a57cc1bf03112b961308884959f0e641c34a99971e194254ac46908c204c408a4a8f80c212ba534c0ab0229296602b8683140a19fa214c3270852296252ec05700222a72529ca8f11a611d446f4a5194a211a42308131073e12ba528c3b3072a0fba525c0e1083d28ee0dc827c94730b9451ac5db0d0128661a5841c942b015c009801500221d1219fc36906d60e7419f4a0582b624c24fec04703c927de02381e293eb08f403b49ef81d2107a03bc05700ed277602b84df14ce004c0088b0713a700f401d8284939b18fc592499b838e266a4c7c669131d2136133884c937b15c450c499b8cd22cda015c0250055263e1338b3690a318fc58b484d8cd22c52424c42d17c505960468164908318bc337483d8a122f5a41ac63f162120b631f8b0288e3192c23846478c8e2b3a414c63f13dd208628489f6903b17345c947cd8c8a1f323dcc64514d11ea60fe8b228ef308d45724765830a1ee2389c0ab16fd0bc61b483b506d9034602b8013002200543b2409593a6022602b8011002a004c3bc407980ae263a03bc01313b901664c089d080af016402b884c80eb18fc54c405b8c5e12dc2db866e80af015c529405980ae2104068883d00ee01d403c8059106a11fc3148a0d16da034441e8057108210ac03c807700ea18a4506898113f9016602b86271081015e02d88511042015c178881d011220a404a86230cb22fcc38980e300ee016413f82810cf21ea204bc1850355025631280568113016c428882100ae1a34144882c80af01e403b80750112283441080d11092178c351805b10a2025c04a805900ae0b1c50283008113208406888490bc61a8c42685770112266c31b877d12e218fc4fa499b85e2207402d88510c6220a449dc0e313352126410805b10a221243488a149043016c4288097012a273442688211276022450a830b061218fc15582df0ca620a43c88631137928564168a1514690226068883d0856022250ac2891052)))) (q (q (ReplayFast.packedGroup 6 0x224c2da8895003e16cc31786390ce600241d5877d12e2262441187b70fde200c29488890a42224431683ff091500be44b81990efa25c42fe8899003e15943bf846b0c5e1dec4ab82c90c7219cc25880090cca223c0178aaf111900be44b81990efa25c42fe8899003e15943bf846b0c5e1dec4ab82c90c7219cc258800901061d044458627086e107c20e8a1906a20ed43e484fd09fe105417c80ef026605d200fc5fd113218bc0cc877b12ae0b2444b86390ce612c452285b300120eac3be897112b6208c3db87ef003e224c2ad83810776223425984bd111e1074213843d086e10fc444888b0c5a21541f987411792017c5e38513016e2fd4103891d00aa16e4574401f8bfa226431781990ef6255c16488970c7219cc2588a45001216d444a801f111a12cc44789b706ae107429984370c59007e2fe8899059206643bd8957112e29142da88950c5e18e433984b10b6600241d5877d12e2262441187b70fde007c448862d0f1a0ffc23584610776200c2458888803f17f444c82c903321dec4ab8897148a16d444a80090a6626da004c1990ef6255c2fe8899059204a42b2809b112e29142d98009141a12fc11b88950aba15a444940098bfa226400f862f03321dec4ab82c90136225c31c8673096622342588a450b66002431681290aca138c3cc815b02ae10942348465062e0e642578387005e04ec2ae82210e5e0614291853709d1026e02b81290aca1e644448009111610b40cc877b12ae1df44ad85fd113218bc164862111220c9c04d8a2314ae103c338867307e602bc2d984b1111a1394506815b02ae1794110842508d20e643e78317070e2bbc39744e5803e17f444c862f03321dec4ab82c90c4222443cc88890efa256c004888b0136288c33984b90ce216cc193842d14ae2624207840507ea0fdc3c2874d15ee04a42b288230f6e1fbc10f8237123a15743548893031a2084436881d1129026e31088910252159400f8009111606643bd89570bfa226431782c910461edc3f7846b08da22342f28a0d043e08fc11b809b0aba11f4449864113ce16ec33984b9123904a600f879911120024445842d03321dec4ab87830e4e1df44b889890bfa226431782c909e6225c3108891064e27cc49c861708d611b43388673111a16cc27285e50ae201e44d8401f801206643bd89570efa25c42fe88990592007c446850b0bf6225c3168a450efe16cc2358b1702ae283403c8237171e15740948b1a8bf7015c285801f111a223c004888b0f3222240cc877d1312188424888910bca2bd44f98a0d00f2062c284823f046e06244498b170aba158c2988597062e0444397450b803e2234447800911161e6444481990f061c9c3be89890aca142c3108491112217945068079047e08dc118855d1126208444a85310d2a0d0c30483c90ae117960af89c48a17159400f81990ef6255c2fe88990c5e0b2441187ef112e18e4522897f0ce616cc09488950ad216e4449855d046e28340a08746825317f444c862f03321dec4ab82c9112e18e433984b1148a16cc004862d003e22344478799097e056c0948424897f17f444c82c903321dec4ab8897148a16cc004862d00f20e36299852a825302040ab846908ca0c5c017848f0a660e1c29187650ab9007e447879911120024445842d03321dec4ab877d12e2256c2fe88990c5e0b2441187b70fde190c1f9897f0ce219cc25884bd097e2834094815b02a210fc21288550686007c1c688970c5a2f1c5e48bf500be144c05b8207123a01545a1438d885a1e0c393877d12b6188444883270ae217ec1e485e50a061a5444a401f8bfa226431781990ef6255c16486430ce612c425f8a0d02b610941a1888f025210fc42a84bd0ce225fc004888b07e61e64444842d0f061c9c3be897110461fbc285872d123a16e43a088970c422244193857114ae0e3400f474188ea1dfa2b8c42d064e0d72285c79911120024445842d03321df44b8895b131217f444c88230f6e1fbc02f88970c4222443de89f301622b8225fc5fd113218bc0cc877b12ae0b243218673097a19c42d9897f0012222c1f98799111210b43c187270efa25c44ad898910461edc3f7821f046e247436a86c30e46017c44b862111220c9c52b840b08ee12fc04d8af513e6063c2858ae1068a02c41afc02106bd026e2b285711605017e1f98475178e2f245fa877f040e048c36340098f3222240cc877b12ae1df44b889890bfa226431782c910461edc3f783ff0c4e188c44888970c7229144bf86730b6612c4245889300be283411b855d0ac615941cd86530efe1d044478009089a0e1418b8437083900262fe889903321dec4ab862f059218e44bf86730fde1edc411877d131225c4522848b112608dc2d9855d0ac61594329877f0e8211ac093821f09621bb44468465070604041598b3114260c9430e850b0a1a147c154818b03d62be4381872f013600223a0c127043e208c3db87ef0972120c48e82b30d8d017e2fe88990c5e06643bd89570592188c44b86390ce612c40ad81570e82223c259888d00be107a3a0c15b0bfa226431781990ef6255c1648623112e18e44b4448b8a1228442b6878d0b7a146c509812704061abc3638741123a12e425e848a971f14842954b17962e11925a1c7630b7216f42c24b1783321dec4ab85fd113218bc16489f78962) (q (ReplayFast.packedGroup 6 0x2bbe5778b1697af0d5401f4b9d81d22ba25cdc3af050a026c5748b9795ce00ea4e7c42f085a216a1d7c2e7075d0c360d0862f11320c344d9c291117d25a629b852c861b06843178899061a06f456c430d861a25a431789b3139e2e5c2b585cd0a612e5e4b485cb0a61273e29885cb0b9a004a4d9c0e905ba0a124b4c62f0342226439e89f915b11cf61ab8968861b26cc0d0862f11320c3439e8a1a92d30b7416d87cf01111cf6071873d139d0c36317890511ba26cc0d0862f11322e6c07180e910d610bc5cb8883037a27e407782db09ca233c4b4853706ae23ec1868530973718bc4b78883172f06843178295113126ce31781a11132039c4b78ad88e7b0d544d9873c8eaf038c3ab4a1b852e21aa3abcb0b169a25bc01c475189ca27e2186c3270c26038c0748b9310d6240405c8757104107a61188608834318bc186847110d607a40d0841b12de2e5a35bc1c304f90686317847117360c3423881a1037a18bc354cb9710d50686317847103d20684298815f078a08fc2b5c011002a1cf20d0c1e9038206844b789f9083615ac29841a1838207a435481a108360a020d0c1c1143614c41e2856b14ca057452e8b83102206842a346a9838207a41a7853104fa15ae1e2815f047e004a0f4c62f061a11c44358b9d03d20d5c5ec856a83d318bc238830d10d607a42b5c29b117d07a6238862f03d20c3414e886a83eb039c21241e988e218bc5ce82dd17ae24145ec82db05920c3444181bd12de039c07784e50a6214dc2d98b93077e24040f4807f03361aa40c4824f03e907a631788fb0ace233c177884f0fc2185430783190636189450489070ea21adc4c4875d12961e4c3b5855310a2194c2b585e903d20ad43554bd985ba01e416d8a5d05012f5e212827b170614c25cec62f08e22e6e186886b13f22e5e14e88829727175c2ea8a5c9707172c2e68a5c88e32e0c2384b8f8dea1b225c1c2e701d22e6c14247c589be03a43e24b698b921a443424b5d86aa0d5c008803e962f070400985dd155911c658b8b5d08e20a025aecb17050a2d740e184dd00ed2d7658b828503862e0c03b43c78386251c212437786ee0f1c1ce831896870aac13a4b1795d22c5c29883570836210452e4b2f8c1e294c32a4b1781ce09ec0e18b8512d12c4629581c301292c0e108825895f314f4297430d81c60c32577c2e504f92ba62ee85df14b924c61a984fa8e6f1a8c33f451d807203f227dc93108490c36140827f061a0b9c238c07905ca11c20bbc0fb01ea04ac0bb84fb0cfd11c64a384dd08490c365658a0101c6070c0de81c1061a00f40618b0b015a00e40ab80f512720bac0b68116861b18bc0de88830386038c40b884f0c261844307830d06aa273c5858421084a23744678427087e12c40af88f300f224e41e287ff11d214a418d846d080e1cc439b895b0dba1adc3a48b6908e21a9c08489050a6623ec1a0851d071200aa557c437114504a62638128953b092c3034a6d82e603e2534c22f04b1299e2de8b9694c3112450080e3159629544dd807888bb11d422e4a05857a0aec03349f78d162a6a4e2c9af10b20a2442b49af85360a3444d484185ca00ba25dc16905ce037c0b0411d8c5e192c3be877b12e2255c365811d135e16dc25d8840935f0b4c416864b16ba1b443d1411d8ef6255c365877d12e220b4325867312fe12f4368891d023a1e8a4c3c1f10025253e31f894e80af015c5ec43fb80ae0fea005c057001525a602b8a9c8b4b015c2d2459580ae16524a3c05714c124e602b89ae900f015c403401380ae004a008c0570021005602b80149263015c53345ab80ae16aa495c057130d247e02b892a8fc7015c3f147d380ae1f4a39cc0570e71012602b80488097015c02547cf80ae24c2033c05700cd165e02b85968f930d34297479980ae126424a80668e5f14245f04717842e06b2354c05703ba03bc02546958d1e2a6a33ac42d0c6d19962808505073e0fb2330c21b043209d22fec47f0f1917ee02b85970ab917be20e8425088203aa290c5ef0e2d142e02b8015165d139602b82810a5a281429544bf8ad228fc53685e689470efc24ec46912a21184245c131003d0ef605380ea847b08f40e243ab80ae127c251806686a30d44483863d11d10d4631c864311cd06662b0855b047207ca0c2c23703e504ce1dd8317070904a602b837b00ce124c087846481df14f44a3409b81ce0a1202fc19d102100be2ef8686803f05545344009859217f444c862f03321dec4ab8009003e0ef41df83bb084a107401788930702223432186730966223c21f88550a6209ec535402f8012007c1de83bb084a0efc0cc877b12ae17f444c862f0592279c2da85310a52225413d853b1509007e0048357005e223400f80090106134c24e402f805e00240cc877b12ae17f444c862f0592190c33886730b6612cc2ad888f112616d444a835707c22e72017c01f0c422244311888b00120eac0cc877b12ae1df44ad89890bfa226431782c910461edc3f785650cc200bc02f85b3013622343218673096212cc25e841d078e223c21e843f07c2222442a88950f7a27cc05885b9123d026e00f866103321dec4ab85fd113218bc16489f708c1017e0cc877b12ae17f444c862f059224d433a864309622c42017c3570011007e00483570bfa226416481990ef6255c44b8a45005e) (ReplayFast.packedGroup 6 0x22a40c6862f115a0394059889f0e6622743c9876f09f6063e4518aaf06ba25940c78a5910ae1a4c4d744fb861a0f4c1718a7d0bcd12fe0c6862f115a0394059889f160e0d5c20e843b10ae18ac14b888481cb137426f8b06816706340598357160e18bc45684bf05c6039225fc0b3069e227431a88a90c5e22b41d788ab01ca1a1c5c085b30ba6228c453847f07a612fa072c0e5061a228c5e089c4875f18bc1d788ac81cb06340598357160e18bc456815b01ca22ac1d7c9f716f20c3445140e5831a02cc1ab8b0701c2215c072835508321fe40aa834f113a10b431a88a90c5e22b430986110c1e19dc3aa88a5075e0a74204886f0e621acc0db875d0f221b1456043af90ae02e41d740b3883a18d4454862f115a13ec5bc88ab0c22183c30a88a50cf602cc212467b887e110445187e5113902ce31a88a90c5e22b427d8b791156185445284270c26183c3f988270f761c4c33b8755113a10f445189a90a7a2b5445385290b662ba40a080b28cef11ac23a84651141185631788ad09f6063421286770cf6185433e86a713511b162d985d3114e15a451f855108d611d41b7846311411a9e0db89688cfb063431788ad16f222ac33b867b05c618d445483ff0c22183c01d86790b66174c45385691702228c225847f066228fc18c879306de1d842a8467b81d62ba400b86798a5214c429b81c48cef18bc45680e115d214a429b8629150913ee20e830d11460dc621f89c486bb06843178631115a228c2658aaf08390c3631881a1061a22741b8853d13220684318830d113a0d3c0c6862f115a177458384df0c2a0dc407781b70e9e0d7427d461581ca10921b8c6310342243a186c1a10c620c34452867711350d7607089c4861b0684318889b0c6a22a4308860f05222214315889f0fca0b6631288aa83f3068c13a418f883a107c1ab80e114b9063631881a1031e0634455889b05221894442418d8c62068431788ad0bbe06340dd867d113a0c3445186351152063c56088a503f229e445086110c1e11bc4ee89e4831f18c40d08635115218bc45685df031a06ec56088a516f222ac2bb867d113a07e453c88a10d0e2e0425888a308de2a0436286a6831b18bc31881a1115a177c31a88a9061a228c33d889b16f222ac0c68577031e22920c6c1a10c6218bc45685df03f229e4450830d114619ec44d8b79115611bc31a88a9031a087c3f988270c26183c54087930f161e543b786dd0e9a0b6422b86a706ba0dbc44e88a7069e1ec411a856285b3052c1d882d886bb0684318862f115a177c0fc8a7911420c34451867b11362de4455846f031a087c3f988270c26183c22b845906e2051c16cc0730e360b62186c631034207e431788ad0bbe0d720c6c1f90c5e18c40d088ad0bbe19ec44d818d09961a4c342418d8c62068431788ad0cf6226c5bc88ab0bbe07e453c88a1114606340c7cb39113a0684318862f115a177c0fc8a79114211bc31a88a90c26183c34384b10d4e1d244b88715147e194422b8ae3114d063631881a10c5e22b45bc88ab0c6a22a44378611114a15dc54087910cbe146c186818f031a221433c81a10c6222943088635115218bc4568b79115615dc54087910cbe146c0c5878b1296183c23789e50fe6209c3dd861508560ca41908a1f015e09d41558105054919ee31881a11219196632c855c86bb132c34341f98c5e18c40d088ad05c2226c486823b0c5e18c40d088ad0bbe1cd40d086310c5e22b42ef8af10cf60b2411d82e1158222940fc88ab1756228c31a88a9046e0f4c2188b2f0df61d6439489b106b91bee31881a10c6a22a430886fa965f18c40d08b17864e2be6311889e93bb226c14889dd110907e631881a10c6a22a444d86150c22183c32682af0d4615dc51287910f16197c28c80ef1296227415181f905492b0629b852a83f318c40d08635115204043f988270f7618442bb8327064a0c7c512889f0f22197c28d81f902fa04144af88a0820b04145604af18c62068431788ad05c208dc11d85df0a5614c457888a3099619fa578c63103420d3c44e8343113618d4454861107a610c41488299110a21bc29b88a513ba0d7439289890df7282428c86fb114d277619386788e6b227433ec34f15f118d631881a10c5e22b431a889b0d22172433f8631034218bc45685c90c6a226c34884df09ba2c8458346798c56227a31ac62f0c62068445685c9053221bc29d852b034218c414c886f036e06ec29d8291110a0bbc4e286350cf2229431788ad0b92184c5868529113a2d745eb84df01c2030c523841f015a22ac157843b087e044c44f8a53165e0c9c39a46798c62068433bc291075f18a4442430d8c222bc20d0c3af061a0684318867909ba19f433d867713ba070c1428b9b0836203233ec67909ba137c33e89318d020b94044467d8cf213742ef867d13b919e6498867917d524c600b81f512620b941738b5c926307d43438527013519e633c8687173a29945eb84248cf30b941738679162e2d74044807f12622fb613d853097d7275c55946d9856220a436c82a497d3038c21f8423153619fc17387ce9433038c1414439887228621d7c3af06192bbe2678baa875f06f41d78aef037a0ebc5cd82e516ba14c41728b5d173a19f42124be784920772498c93100291f262ee87c897c306f40774bdf81be0a0a5e2c5c91789))) (q (q (ReplayFast.packedGroup 6 0x5de05481768f4718fc3d1473b81661cea574c63f15d113e631284f88fcf0d543f3456181661582014c0b30051272605989c89337099c4cd4a578166295a62ac4d9186d30e661c8a8492d7190c4b5445d8c7a117233ac0b30ce9127626a849c813302cc04c491b8166246a424c0b310912ed60598bb48d6b02cc35a4a4d816629325aac4d116a92fa61278c5496f309745bc4a29886e2f0208ac115145118d631f86348977134425d46ad887e1ab251bc4cb17d1251e0e189468e6f02cc51b4637816618da25fc2670e6d0e5e26584be861f0e2c1874315862a0e5a1fdc21b07f532362c48c18991702746004c898c1a2a9c1f54c83831609d25dfc7f90d0d1f960088015152a320c0318399177d1d563f2861b0ea9321e1d385b097f72fec47d4c8587660e541f64c7f864e233a0c1c1830079246619385fd12321f5a5cdcb9b18fe122e230848b08d1320e1df83868ff3020c3fc4c8185362152097c12f00cd2d563498b5498ff13dc4c544a38786128a5f9cb6d17e601f23bac3810ee918ce319868698fb22dc14488a498f705440ad80fc98f326fc32886550aee0abc45d4c77833609d263ac24f060131ce05484148db318fc36c4c318c7e30c261bc38118e630dc4934c73923e3062638c2af0c7e25c43768a25054615943774c578c92315a637c5d114b931b6164868498d7304c47f4c6985ca1a02633c72915d21854609856d144a22c42fe88b498cb05c42814c6393aa2f4211cc3830471318626a867e98bf037401d4c5d886610bc4694c5b911e10cc42a4be78892032c0b78aa4968702bc5a1492d925a09d20d9c1b317cd316634b8667061605b43e94aeb82be2baa62bc25d0d9d1cfe00a873e98ab068c0ee4c53812202342784bf59426186c5fa4c27989a309a628c2550d3628141814c4f890616043bf4c4d8b060acc5444c4b915e10b44584c4980fe0e1a623c69b12c131160108362985305cc185419f83de067a285c0110a15309e41a8ac297ef30a444d420b85722fda04bc20b012d053634d80e582e60392095c14d025605d23c6c75f12e21e34613893298870d1c01f49cf939e217421a88c098832f6413f4c3f85320a6c4294ac991fa23b456485e6987330e44d44c3d87aa22a261dc489090e281a06dc0db007530e60658274986f04c42344c3591120a1c44e4c3391160a1c44f4c31856209741514b0f852a2c3a617c79908c930b62e78608935b26b43384c2b868e0c62614cbd510b1309e235836f08c1309627e82ff09fd29f62478a7c984710fc26d4c19870217142ad4c1786fa0052547c065151d1fd660c842b182d1f9e20e843f0fcd0b2e3fa82ca984300e407a473b803a293439d49af807e26ba60fc3d311993076451847f113d304e60988ec98370a2c44f4c19918210c44694c17885a2312487c90f05120a2c43842398de22ecc11c80148ed328842da87689823304446c4c15916e15b445c4c1388fe235a608c90308fe23ba607c63f13aa1952141c07714ba0a0a606c5690bd1302e4c78894815702ac01d4c0982aa10925d9c381176526ce4d98898980f084c1634c058546300e0a3810a840317ac10085e698030a9c152822703d52ffe087806696f318fc5bc4bf3802204445f98066954304bc5504bfd971e06522b0c029024a295a053c0a7007508e62ad82390ac1215e143829710ad2fee1ea88a497f322a4143889497e7176c5f7c1ed0ab92fae089807a9783130420e4bab9052223a5cdc4c108c124fe1df893e970305ac5824b7985620a9a5b6c9870ab92cbe2308b2f08cd2b9612e8ae496d70b3c44f4b2f82b202a249cc1c312712c6e16788aa95e3229445388190fad0e8e21b898a867b2d1c19e83a308c12ba64df86550f1a292210ec23704620872571c8a5050e224256ac4d508392abe0ad8a5c822b00641c1811494fb124c0334a5991ba263c4454a1f940627de44a8a3f112526c604189b093d71a4c5b649dd82b6055c056807a93ab0ac41578886937f25ec45b41e9847e07a24d8c08505d90456234813102ae04524d7c03b0845269e452828d10c524264838899121220a24b4cb1b113124464838881112e02cc4cd490d816613a2484c9010ad22412156c25d055a0a923fcc08505d11d76456828711311d665ae8a5d08411cde48489108e6b1a5c30447318c8a1924480412d91f624045048904815302a409647298c7e192447f46d984ba1b6238dc8f911fe27ac48146fb8f4e194a362c0b311b628dc478467d919210b446b42c580c60194162419f833e087233dc7a711f223fc2b389028cef08fc11b855c8c771a6c304412d825a045231ac25d134d00a601486368c670b7c39b46158c2a2352318c6390c8223fa317c9bf0ce5185623f88ea8c27223c44b88951126222c444847f1769184623f88b48c1f019c1bd88068ad718cc31d44fb80c6019416344db8d362db20d3c1a704e912fe26684c9075f004c2b5435d8d362daa186c24903430b6c184418f84aa14ec0f140b3834218c4059418d83360dca072c3e913a902ce31a88a9075e22ac31788ad031a039425f818f061a0b8c53f88a70ad202cc44f8733113a1844307835d09f61a1c5408a3f0ed616cc450846b0ebe15441b784da831f063431788ad01ca02cc0c7889e875f12fc0c6862f115a0394059889f16f20ebc186815b12ca228a1aec4bf0c6a) (ReplayFast.packedGroup 6 0x148a18bc48b09aa0c5c017877517fe24dc05486a30f1a2da4059834f0c52184c56a88c50e520a1c45448c5850e229a394c72908fe0a1c5da889c8e530a1c455448b89aa0c5c017877517fe24dc05486a30f1a2da43948a790b6623141a7849d12c60dbc0aa846508d6122c49048c58cf6231448188ef11fa23dc48c88ca918b19ec31b877d0f0626244b8876f118a2b242f38bdd183d1e36054878d18652ffe0ad81570aa2254249bc4d5005e1dd453c8937173a1f144a88a6501362f5a49bc4d50d061a34312890a8eeb004465845f3870224dc3ba85f317e71de42954be582162f923d1c82d18761e8a5dbca7f0ba6336a5cac1870389273653f85d305ce0222284c0b30a12273256ac8a3050e223a39dc0150e752b3e08582a68f1b02a446d88d709aa00bc64882e30d0e1e3431488d48f1b16cc31b878d0ef92a562e486910cfd1a8e34386830b921a8a523c1bd1581273638c89218efa18da1c6c327005105de469892111d500be26a802f0bb605dc53c867f139a17e433b402f8152135401781770ba229e411d8cc7124a021418b838d0c6e1df44b88c670cb322ac14488bc82ef1354668802f89aa291c0bb85db005e19fc11b8658885322242148890862f02a421387f515aa107c1a3838682ef020404284d5015200bc2ef8b5305ca08ec18b8387159e254420f8343069e109c225862102ee1bce45d8289115105de37986370efa1e0c4c48727118a32b439b877d13122a543c1872702ee0a2444e417787a60d840208176952b22bc41088b68de722c4144889e832b1bcc0ca4317803214c418b8a948e77004400985e30e7504d61818309140a086c09a82c696b7335c3c84b478a12315a514c53d1991231646288d2939b02040428cb514fd1f260de87c88aa31544234493d8b9224f24afc04704951f965ff8c2e8f33215c5358854839b07340e2455187760c5c567448b8cf625c43af8651172902a624580a8893323fc28488f8892b224c44a8a91112d104653c867f05c61a8a1d1c6d113990cf660182a685d311145ad41a384a2068c0f242ad819e09d208acc07061102a60548995055a1a4462a868f09aa174c08a84990f32125448f83eb0aba0824303862b0a762aca08acc5514fe04542e9846108ca33541bd81570bf22fcc04442ad8c4e02a426a8a7f022a0cf466c848d0746257c21b815b18e502a631384d505d2172453c80a9010232dc29d8bb681530ba42e480a9092a318434882ad03eb13540428357177e07d460b42ad94f201e426a84110a6102a617486230e521724630869114f20b2426a846108ca2d1c0808157015210543158009084e18dc3be86ed0c6a0ab2174c551092e1ca4514867b05d213542ee846b0b66333c208c355070e104420f455185d2177c2ee85b314521354230846506de1f940aa841f084e188c2a842e994520ba460483570a51302626a8cb7196a29e2514c4d5074628a41ab8355070d0ba626a82e908d6125c33d8729181216cc2928ccf883a109c6694c09892e13546688a7918c21a8c171808906ae104420e42e98a8e13542308465168e333c17485dd0a4a30243f242e989aa119453c82e902ae0b7c0548089082a0d5c21d87130849336666c85d30cfe29fc3cc84970eea33443518cdb85c6022266cca7f0ba6249c2328ccf02ae022265bc083196d335e4c0863699ab1184655846502ae32d2669c6370efa1e0c4b8876f19a52ede041815705ce2b3c234801b062e2eda669c651120623c450b88cc99a3177c017867f05c21a8a5cac90311fe20f447c42e988ca1184343815705d206f45ca80888aa319ec39486370efa1e0c3af876f1592154428488f7118e285c4754ccf8bbe00bc33f82e10c461a8a3e0c87b051622922b3c5670f8218da156c2ad117933360b38300999706ec560448b89aa1cca1c3c48b070e2b3c031801e999306ec2974cb78d0e055c5678469062e14a25dfc5dd177d305e54a8c17196e3122663c2e50d0d33165a38562998715940f444d989b2264a5bec5d716f933062eb856293bf277c0094a278c72289c3374cbf87820f142944cad995a235a65ec233045e14aa657ccaf11b132ee46585b5119132e657988fa8a4f149c3034cb7877e0eec50e4cb593ea01e43e7852a8bc308fc2f04cb3807a00fc2964cad91da23f465688f4996300540098ca6852722641498882995f16d446b4cad885223224fac52d13ea14a2655c3bf077614a24d6c52b078614b2421c3b50a0920c631c867313562a223b4c639106115a62b48768901718e44d647d5817209ba369c7d51016210c3694ca98fa2202441f86d28b5b0e9c2d64ca7807e00ec212428385d60a0a125c24b0372078a652c56d1125328e0748a5c98d719545448c6b0ada1852650c24b03c5231647588ef118a20844764acf88d22b3c2324c9f914a229c2b388a89387038c4e14c9d874a0d0264dc0c301b202b264cc06300c216b264bc63f0c8a241a308c63f144a18443284c958d3609342c485c70c090cee305833b0c0926664cc8650946b0b8451a4c9393561f32648c011002a004c3b943ef87420fba0d2c24f034a27f2647c33700cd267e1f2899e890302ec2408408957b02ec20447a3905a1e8a27cc69909f125ae059896a88bb0fcc22e49958ba6318439589950cfe137c03c8531011208dc2b18677073604ca1c7cabd071d)) (q (ReplayFast.packedGroup 6 0x244c3e7815b05010ebe0708948845710c431b4089830a158a03bc66f045619ca01fc2e701a10076193885a802b15dc5404011802a09a41d78011002600fc044801d002e20e403b87b1063a297439d850b0f0d034613480d1075d142e23a89650ee5022613483af0b920222134c0150026004413482c9059e274c3a74269863a142c50a86370ef6255c31c82688a170c5c422850a8a9b0b244b640d1862e142c52e8015002601dc008829901a20a2c4b3874e862f005400980110a9a0c5c3a7454d872e0a240684283872e034414483970cd20054009801105061d3a1cbc397075e0c7431b877b12ae1614583854d07a907ae3dc81fb03d516161cb83af002a004c00889d305921914134454d8b66022222ecaf702ca13aa1cbca5d00ee259c583801710720e5c39f8013002a004401f87b108ba00742c287450c4a15322c2c31d08de1cea2a6c2871419117612a893d0d2214ec2e4833a872f02cc18e8015002600441cb89d10e3a1dec4ab877509621304337864310710e5e00a801300220e5c653439d87d215141b5439184aa1514538432b89621f3218ec42700261d62134c0b3002a004c00886730962329a06ec43d1305006e220804701c2037400d803e84bf237423f89068077038406e89df007508f620d815d13e905d620e8cbf13ea0574210413791a2237c47384d506a21d52091c23d0a59026e4c28b0d01c22e0a02fc91306aa06f429b89ad148e026c6598a6500be328a05ec4fd0a0a04dc0ba409f8cae1cda02ac837002e213a003c97112b618f41f98bc90ca2101c10381230722281c35780550dc61c843b1831d000e02f4134825f073a1c62003c007013e1454195431d92b60fcc20383910c7a1c54193831d0b0a097c05e809f013a1c642a6845c84bf256c2038391163a097c3524729915a005c450470f920e12cc47346a7983a22aa351c56515111a2e40c88aa8cf31fb4483465b91c2239c2b688e28cb32f1c2058633919a0c9c47c4613917a11d445845f5899613f22f7c6410c86238a293c5791049143e2168cd689ab294c47388f108da236a1f2cad1050209fc26684c900f10e765cc850f0b09097e5c3825f0b0a0d9e2888718866f32e45fd4217834a323a0d6c99712260b743e7418f86920cc41b34183808e154412a818f13fa01dc0b38183042e31d42208c7a8307011c06c8255031e27f40db833702ce27842a88067035a0e740c1834906620d9c1f281cd0616056c09c80f487cb17d433c439d8182135219bc06300ca0f940d683370b56149c1b340d98882036402380fb1562030c0b385ef0c260e742118347135d184e2f780d9137117be0238b7f01b22ac40b3804701f6030c1ce8c4301b210821cec19b0366004a1b4c16d15490cfe5f480668037006c0cd8629138e004c1a5833e81b31104023853d0aa2036452e834d06d60ee44c840d98a7a011c0c6844101b2056c0b3807b154a0d24065836b06d20e742efca0518ea019a2a8c1bb0492078a27bc34d07b20d9a26cc085010209240f18079060107e650281f900cd135606c81671505131604f81230e1d12be4e486170ca1128e06e8b96893b107c0708774877b20a444240598f3e109c02c40a999ae1e7a017c8dd18fe23ea00bc017098a00bc05484aa870f163c3c4860482ab085410d8306815300bc0548381002e13145cd40a9802e00bc262815501510c5e52e8077050106060858c0082ab29fc17289cc8153005c34786930de600bc00b86930152131453f82c90ba62d2c0aa81811136227c44e86750efa25c46388a2515ca15dc0fac6291149060600b869302aa131453f80a916960b242e98289105622c43df88af04c219d43be89710dda1e8c41686fd030215942bb855d116e079c61886290011060631f80a91162005c2628a7f05921524631865108d611940808b8d0552087c0f58b650302212431488b682ab005c34586930cb100be00b84c5005e0554251867e82ab00bc0fa8017098a2a6c5ff8774822715cc2ba86c8805f07d418b80170d261314017877517fe0554089898b12a210fc5eb8a6513890de6438829d10b10dc62be8b7683eb005c26281f50bbe19fa18bc017098a11942a884f7083907d600b84c51082005c3498081010a005c26287e7070e0dc44c541cd82ce0c220d5c5d118d1005e26a81cd062e128c53c80170c660b7c61b802f81060d5c0fa83790939005e26a84af002e0734251802f0cf218a43538a84802f13540e684a30cfe2efc34883170152005c1c08927151e321c2ad4017839a1354251867f177e1a44257849d06fa0de420e842712a229e417b80a9062e020c26c84410bde1c4c1de801708ca11ac547861304ea245c0d546138c6e1df44b88857143e225a2f2c8db11b2246c46a44d9883a2544054844b01ba14c46248529036e151a257c357039910462998528862f07345c283570bba25445f684d5039a13643468bbe8443317442e842b10c107360e684d5005e1dd418b80a914fe174c0ad815102ae10445868951083e11a4232844b06f612bc09d822117ae30840db8bc4891703845d4431789aa00bc0e6877514fe265432d85e4839b1354017877517fe24dc53c86a3039a2e743e28966839b1354054802f0eea2ffc49b86a316d2294453c848b062e12744b1841d127e03840aa83870896119400d8535151e16b42968367039a) (ReplayFast.packedGroup 6 0x6600c80d2922f217442f8bc910d1244e43b847510e911ce30988b288470d2c2208422817310bc05c802886470fcc239832314ad0e6e3498a39073523f60b88b56914b22cc1f988b090730c2c41c83048c23289430888b0835b097c479405f835a017a04acb7d012921c63c889810e6d1e3e3c789ed00f504a653e81288223044403d40138026261c660485b82e6112427f409581a2175404a4845887a26ea420c95b0efa1cda117c22f057609f44fc8a68845f09f4181822f0735100630d86190ca2100428c483984622c0a1f2c0e307c905761aa815c904b02cc605427b8e7a0b74296815704f60f1a15ec2bd06012046595851e8e630d5429445f38be6005c39847979126190444c45db810605ac26686648bb317642ed80d08ea306dc07746d7894a1ce2330c87707e621d2324cb6b11b902b6056807a8bef1a040af867e8be7192432588e28bc30f140ae455982e61a6c18545579402038c52a89388aab0e9c10c891f0b5616ba28ec2df0a3a0c645b4451d899624920d5c1ab0735128e12682e10611045608a886d052e214c5598a85016624ec274441990fa15b443d411590da0a5c5598a85016604543498418822b214c0b9886d016604542518309060a02cc25182131762137c340888289bf02cc4c744a385be10664c78882822b214c0b984df022a0bce251892a822b214c0b981a1083203441f084df08d621b40598881022a0c1416482df11061914501878b12ae19cc2588c22822b220442981730342106406883e109be11ac05982ab07f6045416482df05e6220c31d84e78b661da208ac13d10a605cc08a441990a6137c0b982dd08320c145b9830889bf05cc0d084e709be034416e80df060a0c24109851d089200e45ba80f48a3b05cc582851c89bf05cc26f44e782e6068420c80d109bf0f84267c43f0a0d128e16085f6883305cc16e874f094a0f9c2738502834309340d0439b93ae2d541cd441785be29045aa8681099e08cc068401d803a2172091c1230a510e8e34c86668737133c068437f8dae115a1a8c4b31441031e063807a8633133c18c4259860a0c2c1188258863313440684241837a14ec3a8420f8b8a171c068412982521bc20f8c7970ca1076e2ea8aac83af057c06841d58106021417541d389be0342064c0c900f5074625c83a2839f27c43a041cb8d3631920dfc0d1037e261c2eb8240834f13345e74189837e2044295418586aa05d620e84c902bb108411e841c826f219c21788d881d708844e78137084e108420e815d0992132c0ba80d101d6055c59d85390bae178435b4175939e05d429e8427026e108407389a882eb109c09b817482af32fc4fa4137869e273a079cc3d120902261cd81330be501fe3288906804f009c3e8403d8c4a069c2ca80d90c5601fc05780c3007a055c03d81b70336062410785590aae07c42958c87165e0d5c4c380f3084e105c21f8bb709aa0d442f2808907e623844728137118503ce0708167083e03f40af81db01e5055e1aa803c8113055c31b80290efa256c5e38184807b01fc061862b01b218940d38595193a02242ea8531036e0dfc01e40898c4a02242948531037607440e9882501a231ec0b382e3061610fc34e4185946223820abc8db0c6600a2044c07f0c56036431281a70b2a32742aa8557018609cc18c807b036e062203fc27500fe059c04481cf0baa175c068408980fe059c0b98625034e07e41cd866106ae31dc06881850bae09240dd83030d3a005c08b8bd7094602b203fc625034e07e41cd82750b2a198431580d9193a01fc0eb81cb03aa14b407a841901fd01fe63b830100fe055c0c285d50111073e29481cf0a6106160c28cc101a1055e0ab8c9a80ff31dc03f41a780c6018415e80cb034e16c2079c30101e60772412c1bb03a23334068480380ce12a41278c288fdb05444d88cb48fcf21ac14688ac8f9f22a414688668f9310945d7841e8cc71a640b5866306091ec647088e3013223923c6c53b04aa077a03fc78d00f501f65ec89f880f701ec03f807d01a11e365eb83188be7155429445638b82158c47985f30aca162c483863f0f1a1df44b888290ca22264315825e8f1b23cc11587b08eeb0e542ad45f38b8214ec2f986030ac6156c5868afe8be714ec2e085f30b1615745b8877500ca1de23bac53b0be6162c2e0855d0ab62dc465587750ac6019c1288607161a2bea3bac0610ef117ce48385630d421dd42c4858f0aca14ec12a858d11e6170440e8b710a5206dc56f88cf04561df44b88a8111d217cc47988fb119e08ac3be8971150223a44ad80d117ae135c5e587e508d6237451186508eeb14ec12a858d0ac617043038529076a2c341f5458d8b8201942c68607072a1dd22b1c78d0ac51ec658688ce8f1b1a6c3c647758eea157a3c6c7630f0d1e262c683e70c05158e3b1856304aa1e1e4568289117d158e29d85c10c0a2a3430583e1103a03443c4858f0b82158c3c38adc8f1314ec2e086050b1e2fca3c3c12902651dd63bc8b708ee705cc2248ab08ec706f429d8b708eb317342e580d08eab002c212474f8d321ce41824745869a200a39fc30506122a84603473b8d262cd2390ca2901a1152e3bd89570efa1c542a5471d8d1e132c342439d8892011c1ce465787e62a6200dc34700350b9e17282e70f9203422c2c15f0915142e523805f037a))))) (q (q (q (ReplayFast.packedGroup 6 0x25c415888290aee23bc4a788e4895b2e6438c4313971215fc47b4283840a2e3c0bf406180e2042a00fc01f052220aa00fc053009e01ac036805100d212b4654897104ba18fc1898833105215dc42382b10caa11ac0bb8565052a207c37686b3107611bc41b80551766007c141820f0cee15740f38235054609f41678826803f0ac4378837b01021e343f2846500c2040400f87b90716209a359c69b0b82145a2e3cb55041e28d41b345a38aee183a28bc53b17b512b6189862710650c4e4b88a0308ea0a5c40d883708fe20ec1438bd5104d05fe28b817e86230c44189445f849a1a6c0b9855906120fec0f441ad80ca01842564153915a0a2c441407f8b8e241448385a30aee054c3be897108be06b431f807e88bf18ac22f466f8c7e246a22fc5c70b46054c3be8907120a15dc4b8897482a723cc31b822b0e6e109c21988cf11ba21ac31588990eba0a5456980e308be220c1a5804714562e8c0a945a38cde23ec3148899052e21ac22085350b4519be47d866f0c4e06b2337c8f3119e08ac3be897111f6241c31489848c1f18dc4a985ec8b8f171c307866f120e22fc4ff86368cdf23cc21588dd0c5626ca307c5c7120e2414479857711f6183c2158b2c8c1f241c45f860f035a296c31b460f920e15dc59945c78c4a26ca132c50d04ca1b3a206c877133622321c5cba304fe1e345ec8963084907b62e3855d03da183a1bac5770efe1e2c4ab87910d6619bc33980770b6e051c48e871f081a0e2c1908374881b2794206809d15c1262e4d58740930f238c23a88d680f72c9403d4985940622624bac82911310b9e17389f892db22cc23788bc8faf0c9c3eb483d8c8216d441e43cd88be2b4c1e08bd90799259e222865b81c6196c5698ba3099203424afcc0b1209254616f817304272e7c182821314d209f249fc0bf000a322a49ec53d132d24de4ba8636926312c453f400b9386002a421c47b0d911e9e2658665883a210c33246c5847e2aba345c577144917de57785f712610c762ee80d081f721b433480b3150a2acc2748b63161d001e23a800680370d1c1a58047084e006c07d80fd018605a40cd89c70639196e26689ee8c03031407d45838882011c4af8a2b02ce2b444ec80d082a7054c06841d389ba074a2c0c69b04aa0fa4300441987560ba21d7c3e10ffd0d9e18c867e82ef193449b868b02ee0a2460a41778b020d9c20c8177086610ac218893d12ce0ebc36241778c9a1e9c0bb85c90cf216cc49b868b175a18da1b3c64d0f4e160449f89370d16159434d816b06ce095430683e7050e0c2c502895082ef24fc32687a70aca05dc20c869b0cb51346268858282ef24fc3d385650c9a05dc33c86910cb72f6c01441778c9a05dc32d84e30b02020c49f864d126e1a2c3d3856500520a3412a893d0c0e060c57f83eb073e1bc20bbc96d0b02020c49f864d126e1a2c3d3817700520a3449e818304561b120bbc4b308de18e4059877b0f0a26044ab874d023e2bdc0bb496d8f4e10c458686c48b0324fc1b387a70eb214a41ab8573903a03420bbc57305ae05da2b9c5810ae623d24b1c3c10776118249fc7a70a760d9a297ca1d0e62034c2974937926e1e9c32683d7005105de03b8176926f19343d3875901d225bc014452f8a5e070c3aa47ff8d2230b23c6c4d709a603421b3c64d005100b634d8759005a0d9a2c1c2e316d10d9e3ac8011049a1812131c26306cd15b60cd878c8a97108420e80e102ad00ee1aa8357007510664c388ea82ef05dc47a85830da505de2ba856d195100a649f854b08320a2c3458acb0cf624fc2a5841905161a2c4b1896d14aa1d642b282c905be2f6433c8029126e00e4362862b12ce10b42ab8b4d0c6e196c529877b07e6295c4ab896b02ed00a62a5893f12da1064145868b12c618ac4b382f917b2295450080e30aae1cf40e0865b07e610844c283c7084e00e407a80af018600a418d87fe930f15b4476498388922c124b6c54b08320a544a8496791ae15b446a46c5919215b4463454b9102152c14a88968a9722042a5828b0d15152e4b1893f0cf6152c348869b0cf223c456582c90c561b143bd895712d6155c473454b927e258c2a5870f97b22b2a2a5c54b0cf624fc2b2870f08460f1449b470f81c624fa2a5c93f12c600e446680b311fe2b2c5a6873d0aae0b7c478845f0cb6135438786790456236c1f9854a92c7258c44082991179258e20c8963053222da4b1c4190ada0a6445c493f927e24f414e841892a33294448493f91020a74434493d90ca15b443149398d362814182830302e2094c033468586321a12497c4c9125d24de29c83df0c0524be21b8acc89cb139413e47e38a7609545ed86070d362bfa2f0c1730d3625f22d1c991069e17844914175869e05d21cbc34f178108961e98a170bda0ec411286d0801728045a781b900150e4616f8302860f09541f48545072218342c5859b0b461f4c3f181cb02e20f145758307047e0e5a493c22b125e1f5a3dac0af0159106e258841b0f6a19ba0a2c4b9028a13aa02fc53700bd001e4ad8007178d24960b5850282eb10f40ba407b80f602b248cc8f107a6240a1c7c639071d152e320854a8c6318c463544c58046131204fc47f013d0c8e2168322821b10c44d240e78ba6156a03dc10d00f5034e073807a8183030403d40c5818a01ea061c0c300f5) (q (ReplayFast.packedGroup 6 0xac432a846b02ee08e4059884d0a760954030818b03be06d4069838a81430414055864d052a1a6c133885701420452082c295052e14ec429402d80c225c441482050c7e0ac432a8393004a007c0168842815702ac0308025027a007c4b8863f056202cc41486550726081409482970fd2217c082847b16021b240c8802c825315942998a8702ed02ae1f080830d3601840c589710c7e0ac441486550aca11ac553860304a617141e283bf078605dc0e581290a46019c199817f08c60d94055842482ff25c4158864d052e245a094c3e10d3604a4553852304a60ce41d581cb00cd04a62cf85ab0756072a092c0f501f2112401c40bf82e602742ac40a184aa2f6418485c702d61604134804b049502761f08aa70c162aa41fd852080c31c2c12e82b104de008c09e801f0dda25c431f88290caa0e4c09280610a26028405f86af16021bac37180b3052e1c642a782a3054e051c04e81e7021502fe385825d056225c431f86550dda20a442880bf0faa11fc1ff82c90aea07dc030817f00221934133829505220a1c08a854103fa082c435886110ca245c42c8c8d192a04a4134420b87fe0b24326820b0bc22fdc239420b88fe1d8c47641fd84ce0a5408a8287044d02fe385825d056209bc31f86ed12e220a40fe82a7013a21440a382c900c21954092817f0c9a099c14a8291052e045405f86df0dce042c226820a844f228c44d85e110ad082e313885d1162178426a40a18e160974158826f12e218fc32a81251052007c37684030142082c0fe8851054e051c228810b0dd21b84113420b8142100c092839300461abc371822680c31c2c12e82b104de25c431f8655024a008c0598061080602841058227852e02fa105c9710c7e0ac432a88290726004400f86ed04ba1b7c37186e70d5e2e240fe885111f60a9c16984510215018614b825d12e220a40bb85490e160ac4137817f04ce018414a8ae30ec604520f3cbc9017d01864b8863f0562195409288290726008c00f86ed04ba2e245c386af0d9a1bac3718703127e300423a806082ff1c2c12e82b104de008c09e801f0dda25c431f80b3101e20a432a8297072604940bf817711ee0c4c2a486af0d9a281c3718703127e100c05a84ac82ff04f4158870b052e219c14388a9052222ec12e826f12e218fc3268655015e189c3568c10827b007c376870b12e218fc158825d1052195454886bd0726079c1ff820b08f605fc13780230d5e1b343718703027905fe059820b0dda25c41588011152218fc35e865510520e4c00f847b004a1b34381822708a21bdc0f3857704ba1c640bf899b1665082e14a83af12e220a42bb863f0562195405986bd15221bb41fc41e783ce25c400888290aee18fc35e82b11522195437680b3075e082c46e899b07f30fe408d8b79044e05f45e1870087f300944b888290aee18fc158865507261af4548801f0dda097435786cd05061bac37b87030e32065c11380a307f1082e1d7802512e220a42bb863f056219541c986bd1522007c376825d04161e8c36686e70dfa1bdc1138295032e00141fcc17d180901864b8863f04160ac432a88290dda097420180b50e32042c0a38060875f02cc4b8863f0562004432685e30caa11ac41483930aca1af4548801f0dda1c2c12e826704de0a5414b8023024a045435786cd0dd61b8c381893f080602d438c806105920ebc48488e90eba08e43c743af85a20b4c3d48ace80c330c431a80610f51079e4b8863f0562004432a882907261af4548801f0dda1c2c12e8bc908f623743e387fd0d5e1b3436480b30dc61c0c4cd802d04de04f614b893e805b25c431f82b10caa11ec4148393003e1bb412e83f9027900464b88017005a00440f3425b96ca30c2113c63f056209741528b79044e2d920f3c63f05621954414864d052222ec239857716dd04f6141871882271a4c2e983668023191c3498113063212ac158863f12e200b400880170279044e158863f12e200b40088017022604f637d86550c4e261a089c2e10c8e1a4c39540118c8e1a4c0168971056219341338a91052a0a1c14b887f1152219c16f8173173e1cfc182830d049e12ec163831900221a1409e83b90a05041600f89710c7e0ac4414865508f60414089402d8c8e25c4414856503ce00b42a481770d1e099c14a811504aa15041d786050ba20044171825a820b0e4c00f86ed0c7e0ac412e810507f21c62288c4a30631079e14885f512e218fc158865510520e4c2b286470d1e005c00f86ed04ba1efc3fb88b301661c642e48105117215740f3851118da0a8a288c25d0c7e1bb4323868f12e220a42fa80b30b921c6418c86cf0d01041631f85110aea0412367c565059230c433b854f117117d64b8863f0562195423586470d1e005c376864d04ba0a4423988b308a20a94265843712ca0b242fa85010e3a0f840a78c6e8b8f0c0c27d813486cf0d9c340402d8c8e171c14a887d0a76134401645c78c8e1a3c2e3436785c20d9a359c5c30ab9191e359801712e218fc158864d0caa1354313879a820b1bb4323854f02090fe622883f902fa2de2359c01712e218fc158864d0d661b3c46f86550dde1a44148896c8ddf005c359851312e220a40bb85c30aca1bb434082c90dde30c2082c105054d1b3e00b86b30a2625c41588829129e05dc2e18291116a2f3414388a28d67) (ReplayFast.packedGroup 6 0x6dc38b406d8aee23aa035c487156901a624f835c80ab1a4c3d3405384aa0762028c581060e013e2d08738805b038c565894315a60f045ec4001800220ac14488270536206c03787db103d00060008847009e212c02880bf00590146045883b00de207c213843302fa10c440d8823105e0a1c02388271456038c568891502ce2e8c1e080d0809f0004423808b107601bc40f804f10460a5c143881b104e02fc2138431085620bc41980e31386245402383470c01013e0008847011620ec0be8197028d00b6413828702510006045883b011e208c14b881b050e209c000884b009e02840468091005a13ba027c06d00d601a4029804f012201442588b271066038c5688621084a11046548343105e15c44a6822a8003023c4118287104e0a5c40d808b10760154427863900022c9c419847f056201c2000c08b1076023c411829710360a1c4138055109e02840468091000213ba050c06f103e10c40508545105d00060008748814301bc40f84310b0620ba038c08d012219543ca874d09e213b421584b100e10156037881f04aa023404886690d22275c1c8805509620aac237863d168a1952047c08b107605fc08d408b816601bc40f80a10116209c143828d0512208c40d882b02e6023c12a869b0bc2156416482ab140a0afc1f3884b0146213c06785030962057c4188cc305d9033e23583a714861da2051c3e70d36128c171831901a2140c1d387fe811f211c036806b00d2014c02780510c4a212c31481971951022e050808f0122028c40d82970536208c415808b019e211c2f58cd70ed9033e04580b300de207c34d81ab0c4a213c42580cf0c6e042e31c869b04aa1df43bd897112ae19c4164897d12720c0c0b582ab041e2a240bb85411339033e34d806f103e06ac4278625109618e412a808b016618dc3be877b12e2255c33882c912720c0c1f382ab0d461822045c0cf011502fe31b87830ede1c9c5a0808b8b6601bc40f808b012206f42988997068614f458940a380de002c40f40a180de207c050882b05360a2440d800b104d0286213806f103e02844178435085a206c419865b104e0a1c3158822814301bc40f80a1104e0a1c146882301b2206a050c06f103e028440d80471699028614b842f017e208a038cad3106501be038811b00a2014c034806b00da013c0508ca90146062c08586d3011e022c397875b0d760724145829d035e01ba051c07100a2014c034806b00da013c3148ca902161894425817702ea02bc05186d30c6e1df44c4895b12e218ac4198bc70bfa1ef441b883b002220ba0bac0a300a201b4029806b009e01a408586d30c4a09d44258629055632a409ec63712e62842051c28b05320a74413882b103605f441d86ad02fa20ec0518a61105d028e21684350145046e312884a8217046c4258071021606043158833027a10b40ba882e827b0144029806900d601b402780710c5232a408d884b021604f40e381810116024431b87830e4e065c42385c116e22b7434d878906860e1c502806706c227040b88c39105e1d145ec8304832f023c04885a2830320ec0bfc17d0c6e1e14315874d106611fc629417d885602fa0a3c629107d04f614c882a82531894411410b8216046e312807082170144029806900d601b402780a11952023c048884b052a208c315810b0a72211c2bb860f01d62c2c145882682170a54411862b10660144029806900d601b402780a1195220bc2168327163e033e39387830c6d02fe3158832815703a45c940a39066033c40d40a18c5201c614a882280df206c500882680c32f4c122402d99ae1d2a00fc24f00cd004621e8396800700440168ad9002200b41338003014226ca001c071038e004401680b300c2009400f86ed12e218fc158825d11e6253c4148655040a0e4c35782830dd61c640378003000a05f419e40a1802204f4016890504aa099c34d82970eba21ac2f08bd90a7602fa038c011027a00b448286ed12e218fc158825d04ce195441a811b11e60a9414b89b305921784435402d805a00041338ab2805b25c431f82b100021954376825d038e00b408d82a5052e12fc14882c9167900b60598971000220a431f82b10caa0e4c0308205004a007c376825d0d5e0a0c375871900de0b4c16687f7005a000c0028be480df25c431f82b10caa01843768c310c6a05f422880028003028417786ed12e218fc158825d0caa02ac000848502360a941648acb03f900064b888290c7e0ac432a839300c208140598025003e1bb412e86af0d921b3437586f50e0604a442681c705061c64000802d000600140be82a3054e0b4c085400380c225c441482050c7e0ac432a8393003e009436687030d921bd435786eb0dda09740cb8a111802028c0858071028e096a000c63f000201bc0018805032e253c5088180825301840128971105218fc15886550726081400f86af0dd6281c05580b301421bb412e826709c61a6c0b9829505061c6408a897d059230c431a817d01461144598810b00de2b5a055c13d0166266c407802d11ca0044133895f12e218fc158865508d602845fc80e30715028609e80a1052e219a050c97105620284059884d038e02ac082894f100a00b2082c29710bd02ae05089710c7e0ac432a80ab0252189c082412988fe0a5c4304105852e2172055c85712e2028441485650c7e))) (q (ReplayFast.packedGroup 6 0x954614433d860217fc182416982d2037c07e433b81a20f842648c228033006462f4339856a07d219ac8db11e21354516432f846a2e52178c4790235022e12a853b011614a20e6c2e30399078e066836883730d341ef836a82ff011c0bf80d10372078c118827c8423037c558417f808e05fc03382f1065e08440da80db0c0108460f0821103c505fe19a83d906d900ae459817311ce21dc46883390efa26244ad817f0022230c01c8327085a2fd421f80ff015e103c20584890c360fd41fb802b109105fe4598b6102fe22ca19cc8d10c6e10b414588c314c22282199c8e711a2237c26a842b0cdd0c4e2db81d8860f0084172c6c303950b5616a85a681ef05a42b780f685b31ce41d1423d961a1ccc4a485390b9608f2166c15f16290afe26e8438807f0b9401f42bb918a224a153cc5f083d0a960f7806680ef1d2c03b40318392046a000c0011571001e0188001000d0a0e0188001177508960188001044909a6000852683a300c400081d084bb00c400084c484b700c40008b9084b300045fe424b80021aaa122c0010b0d08e60008031184d089e00080310e8d0876018800114cd04760008031023900ae01880010055082e000847c83fb00c457041f5800200c45614165806205920f8c03107a107b6018838e83cf00c435241d98062000448e41cb8062000436a41c9800200c436841ad8062000435840738062000403941ab80021b220cbc0010d8d046e0008a0681f305dc32840958a7a0252079c77f01e615dc5fd40e582ce038407c40978186317c07c4077806201dc08f845c80231104008828b01ca036408d862b035a06ac45081970efa0724312828b1146005c4568971113e22ac27985650c5220640e58273012e03e42ae80e1041d072e60c8c3903da2c1c26b848a8393228c00b88ad0c56227c21588a90c4a22ac3538639123607d20d5c01105160394451862b113e10ac0e488a90c6e1df44b881ab05b1072631585e3000200c4008828b113e0394451842b0f7603b405981970efa001c16c41ad80220a2c16c816300220a2c07288a30c56227c2158c1d032e1e143a68afd09d506ae00a81f4832f004414580e511461cdc44f411b8c56004414582bf115618fc07282ab1146227c35388710ca903965a580110516039434d88a90c4a22ac0be88ad0f7602cc258862b113e130445081f5000200c423a83f30c7215dc0f886510f16255c36e8a2106ea1162072c011051611240b9862b01ca046c45440e58022178c07284b1051605f445684490c4a22ac0b980d90166065c1558a0505760f8c283846b074e0e6451385b30b6a229c2af877915d9065e0c0883904b20c1410e815f160e0edc26181ad0a0d0396224817301b2141407283e307ba28140c0883904b20c1410e858501a105f6224862502e6036400b8693032e132c4f5850107c62814315817c832f1a4c0b9851101c90606185821504b105fe22481730237046c582417d835a0962008c0d90c5621d40088427085621e41cb80d9002218ac43a842b10f22d2c06c88770022109c437862b10ea10ac43c817302fe06044418625110212c40be80b301b218ac008842710ea10ac43c8625110205cc0bf8b0510fe060444188770cc2244c25884cd099203440cb8301048608cc11681ab0ad221f20d5c63d10de06ac2b28c930e8106ae2af836f06fe1f320cbc63d059208fc11b86730f3a25c438a8a3f0ca2115c43e856506de157a0c0c693099614020bfc011084e03643158875085621e43128173023605fc441801712821a4c0d683e3140a09620bfc0d910de18ac43a8011084e10ac43c8625023605cc491888110ea12c426084f510ee06b412c817d8556324c5e4411b87d2136c22f809189921334068401181b200443128880802318a4315892101b221ec07689710122005c44186390022246c328887f15be05da008c0ed10f6024443a847f002221e2048c001006221d43d980b310ee244c31e891b000d00ce0b98982806300c431580330fde0a5414387eb17c21fca01acaeb0a0900ce01880350066203c14a87eb050e09043f940338ff6046c3f780910066201208dc62b006100ce14a87eb006210dc01987f7050e0a5c3f9865b0fd1023e115803780061df2019c18100660a643f540358c561fba019c96f01c60a6c3f44031806205f440440318ffa00dc3f4842f02361fac0478817006a00cc31b87830ef61c9c2cc80310ff62f840bf417d806e1fa414b86290fdd00de01b817c83030a243f940378ffa1e0c393811b0fd61dec09487fb006220242cc850b030100c62168031006e2c620c0c033011e205c01a817f8ad61fca0bec7fd02fa19d43fd417d823604a43f5417594aa1d64588411b811e205c145829d05321fcc3f487f701c6155c3878a0115962004042835703820b243aa8b0b100a1fd4054896a811f046c3f5808f05161fca047c11b011e1faa0a3c34f167214d42ee852d0f8a27d2047c08f05320b7c3fb411b82361fbc14b87e90fb60a1c3f9411b82362f843f98129051a1fa2094c53d069e11042a5411b8ffa04a400b880107e600c401b87fb085a046c4ae4129802e200423a86251025046e1938629101102fe349851d12a10286340867f0cee074a048c359086208ac4a68abe811f0a741458b3e811b18fc32588e681170cec1da860a80e30bf4037c1e303ca) (q (ReplayFast.packedGroup 6 0x28600785c30b12156c1b781db02aa028434481d10352082411b86870962189c0468017001a13543fa86370efa25c438a845707e622944bd88da8413170c2c481db0ab6005c0e9876504120c5429985228413170c34385890ab605541dd87f901c610920e8c1550c5207420d4c53f002e05542208209072a0ecc099831516f6148c31481a884131104303822d0412095c023836b06da0d2c18a41db8b121aca046c1db0119081606080ac835b06b43b341db802e325a05bc42f080e102405b825a83a30744640888683a30a4414b88588217088c0854191896e07420bfc0170019023e259808f158d02e61e283b909fd027e1d383990abd023e4b88a80809f186430b8481156e27cc19388491446081405c81910416091436083d3188900fe565803f01c61374211400d801a027c446402d86960342006c04f055a05fc111809f001a02cc01688e50d2e023c27084e904aa14ec554408f82fe027c446815f011d00b60bf822311d2027c059840d02fe088c474809f111a076c01688e302e209da016c09f111a02cc510879f050e260401688a084472d4c0e9421183e2000427741db896205fe04f888d050e0a5414b88a110ee217c0de80e314321cf4212410b8d1a2d4c0854171837a076c03e41558d222a540e985d11641042e34182e313260342016c00d11be08ac39b829711862344016885e820b25ec31584d4801b00340bf40bd87d210f405e404f852222ca006c04f001a08fc08286990559023e1438295052e228443b808f10bd0416082800d009e02441198308820b027c082888c801b042c156809f111a0034082c1730209003634c800d013e22341438295052e228443b885f061a084416c850307b60c5c5ec808e801b027c446800d11ce1a640aa8295052e21dc42f817304220ba428088d1089219d446141558aca0034473826d11ca013c2d9809f111a0bbc059877d0f061dec0aa89890ede255c0b885970b4a238c2f788e1149e28845de89bd0bd20ec40a5822306ca01820aac565001a239c34c826d11ca013c2d987830ef61dbc4ab81550a060f242f341558d3209b447280b3094e24ac2cb815511c60b245de423f847e057c1e280d084db013c04f888d0eb20a1c14a8297114221dc42f82dd0bc1016634d8a9f05b1013e02785f3001a239c34c826d013e22341438295052e228443b885f0bee05cc10888e9061a0162027c00d11ce1a64027809f111a02cc1b388e9081a007c03180650bf61de413e827686330e843ba426d84da0ab600688e684db027c446826d04ef0a1c450426d84da09dc42f401f8d321ce43a7830302e2007a13bc09f052e2232136c699009e027c44680b302e62e7c3a7841707b623a44c7824901a2023e0de8bde809f027c446808f050e0a5414b88e7114221dc42f869905be0b6c5ec817311d22aec02788e5042201641e483b707b6140439c82d9084e0c2c2b282430c1d084634c84a1094e24ac25282c1100501660b985030a0e016418c404f8d3209541f0863b009e0d1a085c8e901471a4c39d8b55063a0d9a04fc00d0c4a239a015c4b1078d0036047838f013e023c01588a105120a3414588b310be21dc13b8173001a23942f08255188e28141f380a30215003601588a1051a217c04782891166004446186750efa262410888e1064e15dc006851e8057027c047833304da00ac47082ad053a017c43b42ad8666027c42f82ad00162d82156c09f14c20cca136c42d085e230c156885e80570ccc326808d013e023c015829d04da23941a6851d021723a443b8255013e1a6c04780b30c6e042c29d860a821716cc085426d90ee144c13380b30f96178c2bb891b0c6e121c244877d0ef626244b8882d080209944fc825905ba1ec457a8095118500ae199864d011a0ffc04f808f10be0e2c31b877d131225c401588e50aee194c1368af514c2230a015c2ef00550e2e42f800b013d0cce04f817f91660a6c1c5885e813f0844470808f0c56234432684d511be10ac31b877d1312256c1c8817f064e230c04f817706662b7c47243918556078a108c629011d078e215847f16b628f204fc42b0c6e1df44b8895b1312027c25784010556062c496417f880e103c0578c830809023e4468291052a0a1c14b887710be0e441d188a111662234047853d088e078c0bf81670421023e46f808f11850e8e1c8829710be0a1c450829510ee0a444b388b2863302cc258831911d219cc1cbc2c913f10e4614b885f050e228414a8877052222cc46880e31746000c3be839101222d3a1c8c73711bd06c612a855882f705ec0d842ad94c20042136c18b055609b415688d0871f18ac468438b85320a2443b800b114109de216842f1186004442f426d831615dc31b877d04da09dc450426d87fe18dc3be895b0aee26244b88401001a230c155818b04ea02bc2048a5308920f92006c577131225c44ad818b001a1ef415580af04da09d4446427784ee25c44ad8989050e0a34144888d10be22cc00888c3001a2d0c3de4373818203d20cec19d0a6e0dca0a2c5c10c0d01de4c0814500ed0e1e23786b486eb1a241ba437f80061c921bcc0af082907b631c874b0f221e7c08f81ec86eb162c2e180a086d330fc1bc433f87c20f9c34d8c51140a25840a8817100f20cfa1b2c0730e1105163c2874d0ef6255c0a2434d87ce0f845ec8938868f) (ReplayFast.packedGroup 6 0x14041ed80d10c4612c41248c33069610b4164824680ab242c02082cd0bc61e640b982ab186a2b8c455806f0f221e4c32f89810ede18dc21380550eba01c415d8af10b6a0d6c5af40718bc60b344858c35055601bc3c889810c6e109c3cc81730cea227c02a875d125e1e2c4ab808d150a01c404e84fb07d902764978173016630940d3850701220bf417b81bb0bae06fc573841b018a29b2038ca8512160fec1d5824f041a01c427a841d0a4a1572038c2cd12161e640b980550eba02cc332854d0695017632586450e5101065718799150a242c02e807102e6059c0b682ff05ea0bec45180410eb2145c54687d3026901c602e8ae3150a242c03888a3013a01044be82c9150a242c12a88a305560b3461a80b304561df43bd897112ae02d464487390aca023432988aa816b2a1448582550b1a2a3415d85b30b92279c3ae4041859a30d4218804105562fe411583d30efa1e0c4b8872700de2c5c1b1409d859a30d4155822b0efa25c404e8bf90cba01ba04ec90b110a021634b8081800622aa038cae3150a242c03882490376077c0c583f10e2e02041ba834b013a2fe2040c081010a32d204ec90b150a0924040808505560b3461a869905ee02344558ba5037e15dc2d982bb102229bc1ad813c80e30aac1668c3515c61e6448580710d321a6c04688ab17f215dc3298791130218dc33a84270133227c048892f093901c602e8041059a30d457188850f322a14485838b06ea095404e82c901a213440af875d00e2026428182e907920f9c6198739064e22ac1bf836281330aac059846b04460fec45584e70c0901c6213842d070a0394209889e80df023453a88aa80bb0aac5718a8512161544038806f0486095412782fb17f20e0c1618ae503e605e40db81e103160fc404c88a30dae0e141668c35110a1eec31b877d13121c2c311805d04de30cc05d80b515ea079c134409997f20b3461a843104560f4c04c8783071e0aea0f9c90b15c60aac5fc838305860b3461a81f30716228c218822b07a6183c3c18c9f071f1dbc2f585b30bf50e2e1668799012210fc3324385884e02442804383859a30d404688ab0aee194c3c8879313021dbc31b822b0bda109c45183c90122141200cc9e900310e061f9842b08da210420442cd820e1e620a6c6991256141a029c799150a242c1ba814d073a0b34029429584ce0a5408a4347811a25c41a38651112d0a1635b83808387109414281c301210e06651827e86fb109c52589ce824728141f38c228203040418e40e9824627d40748c4086e705b41b941ed896607b21bdc36f0641081e4fc896f0a7606f40ea80e90d8a277c57380d2828f0b9c12d80d0823f1a5c28b4015802a04ca035c46d03510056051888f028e0054115888900d6316c083c129150901ae31b801582aa028c4478895002a2244035842b17c501ae44a810b112e028c447877d12e205fc540857d011a01ac32a82070f0a1d340a382ef0f6e041c25a811f10aa0dec0008a8509e20f4c094888886f7042c44b877d12e2028c41a888e823f051c53541078f0a1d340bf80a3112a042c035888f112e1df44b88a810afa023432a82070aca27dc38a8981028e221417787b7023e13ac083828d0001041e0bf8141020e176422d41478146051c0aa889486eb1e642f08a8486cf05cc21f8054869b2a1434982e104920d2a0a3c2df111e051c448801506ce18da00ac17f0efa042c4b88015112d051e1a6814711110d9e5658c5a869b223c16f85e302fe08ac3be810b12e2225c0358387126227da1a5cb9f0f310d1e14b800310d10a460e084e4848f02cc317423b940208ec565416f82de0a4427f406180c2091a19cc3f30cb10cd604685e4866711342544331889a0e1208bc44d022d0036233800c86431184006431d88ca003218bcbeb00190446088800c862b0df4006410f821e0032186c49700190bce24d800c85cf135c00642e3898e003216dc4c300190ab6260800c8523124c006428f8922003213bc48f001909b6246800c84bb0e04006425b89a6003212cc3830019095e1bd800c819f0e7c06742458c9a18c211ccc4f047108fe24c871a811f18f40474235889a0cd2119c2b3067105d629c8174845b018c47e41a9885a06a2111c69905e5085e2a18216830714f40c14025804a0962105c0b30fe1082616d8a3a837314e40dc42058a7a0b9a028c69900a1078e2e58744834b150c0d2418f8a6a063a0edc46d1459074e3e9855483a3003c2b141c586622dea0c3c75907ad04ce559890b02660a4414b87db10b104ce443829b10aa2acc3ed890a820b11a400640e78fea18da050cc5f1251024e62f820481130b6c13f406b912e11bc447401784562272007c08901ce170c2ae8017001e1de411a818700ca04cc56e853b038a074c3d28686801f0dd4007806b0142024c5e282ef002e00340e881db0efa25c408289d5129e21e414a888e820b005c08241db8c6e2acc31587f483a3005c00688f111f22334440822b0efa256c19a828f0c56225a044c0170b1e26542fc808916462dc2064c0c9018e18b2035c37500d506a61938a5680d70554050808d0166003c00b88b5116e22f44b681a903a21df43bd88a51162256c132842b14ae078c204806b0a2a0c84159825c83a3003c00b88b512da22f40d4877d12e218ac60741a9801e22d41158adf115d)))) (q (q (ReplayFast.packedGroup 6 0x14dc02384490aa206741f780d1031e15bc1b940e581ca10fc44740a7806e0a1c44b8a85002a0234485879902da2fe43db8899014e30d41f6810b01ca10b433a82c9111e091c258811d02dd029e0238aa51562067405383490389042e01b8287112e2a1400a808d12161e640b68bf9113230d41f680e50cea223c3be89710ca61d04155816f06020b8c12480d08207242c542803701321e641438015021625a43cb88990b36225c31385ab02da04640c1859d057616f42dd828d05de0484068814102ca002461a8c33085a2a1401b8287121609543cc830106ea0aac447847f020612c43a94121950a042c2d98cca8217042c3138c32821700dc14387b7150a005444c8799013215940e3890b05de0ffc09085890b2a16445fc811902da023444b80b9186a150c0854121824200dc1438015059e2262090ca85006e0a1c00a8797057622643cc80b3121604845fc8bbd0f3e05864c081438cea04be0948c3482171104023810b021a03fc068801902721362090c015113202cc2b282550b36225c522880b0f3a11fc4b8888f0ca60aac2ac410d81c2042e2208ab08207059c66680e1043604bc0b040d787420fb204cc03701320a1c00a40b5849e086c6144099813202d42b2803712161e641438bf901ae05b41668c3501ca16444b480ba81cb0f4c21884e3011a225c34e822b0c1e1df4121897114ee0c2a06bc09917f200dc1438799016a1594542890b0b2a25a429b80bb186a011c0d2821709ee019a05dc22b12a6285a05ac037050e223c497890b150a00dc143888f0c42225c3cc81730eba159461980b50576165405d8c350cea1df44b8877f0e8211ac03a40c584ba0c8205dc0470a860f742248aa513b22a4a05cc6750efa1e0c3bd89710ede255c3298371017617a205acc33006e0a1c4858a85111e188444b879902e61d7404c8bf90f6e02cc0e382ef0a9216d464c80b50172019c2d6838907b6216c27f8c35084e19d4526877d0f061dec24489710ede255c5488c0d0177282c0ff824a81731d742da86410f3202cc542890b034a093c10d8c35060219d41648958816b12c416d8475151502961618aaa81332a142a089b6810309742ad40418a6e10fc3988ac1036e0a9a01bc0410c4200da03ac25d00df0b6c1904037859a30d402080370cea189c44f405589fe0fb41d980b90abd00de45580371109013e21f818480830b3461a88850f322a144858ae3008201545fc80810eba013c0b9807505920c141808699049201bc213842d013101be45589d10efa25c4158806e80eb1e64485804f02e601545fc80810eba010454280750d3230a4121824f049224ac1c286670aca183c1e486630a06034425882db0c86091a03ac05517f202043ae8ae3110a02cc455857700ea0ac4418407580aa2fe457188ab0aee01d43ce8971077901d602a8bf915c622ac2bb888500ea052436c407580aa2fe4040875d0166023433885b912fe22141668c3515c6013c4558577014a138c3dd8a85038e242c17781c900ea1dac4b8806f0ca20a0c15c82f0814b07dc5c482b703261e44408865f0e1a260418d83270a3618dc44f861d084e0eac1bc826e80eb02cc33885b912fe072c37281c90e0a07642bb829700c217b41e781970572194c3c887950cbe260431b828301ae0d6c28c88110c3618740fe826b02060292027c05517f202043ae8041059a30d45718885052e02cc3dd8a85038e242c451822b0efa1e0c3bd89710ede255c04e804f011a22ac3398577189e2e2403a84b9044a046a04ec2c90139013e32682cd186a01545fc8885114608ac3bd89570f061c9c3be895b13120f4c21880810eba2b8c14b80b30f762a140e38bbd134202d425c862318660c9c02783630ce200842dc82e4816b02cc517822a813b08ac3c2874d0ef6255c3c1876f07a610c405982ef013a1ad408681630242050c18082430c1e17ac2bd85790b72084204ec4b9096e19ac33685eb04022f4c1b2806081030b3461a8ae302fe0204455809d114608ac3be895b03b62be204ec0a3121502060bf805517f2010457182cd186a1e64442890b0c9a020445181730d260d34614824305620e0a040c63d086211bc48d405580820b3461a8ae30f322214542890b04aa1564451843100aa22b40078691039a0aec555830305c203442e7808111560ac409e408182fe156462c87d30c461cd41cf833280ab0b3461a87990082242c54282550ab2228c442822b0efa015462c8080810b1dec4ab84b308de01da02ec2570641015657182cd186a1e64020890b150a09542ac88a304561e143a6877b12ae1df44b8895b086211ac02a816302ce13ac27884b3079201744e5808d11561dfc07c8565041e26d202ec90b0f3205b42358a8504aa0b3461a82c905f201743e9830d0e6a30cc2d98a2312690176059808d115619c44c6877e80ab0b3461a87990082242c54282550ab2228c115877d110a02141854041950a010402a853b1151016634d873905861f4c36b83e7136207a40eb805880ab0aac1668c3515c6221414b80b3150a071c4858055114610c411583d30efa1e0c3bd89710e4e255c0378ae500ba042c3ae805b152e1b2c0e481cb0d7e1c8c010836306c20c441a240718166016c54b86cb02c901562f1890b00aa1ce416086d701461d7402e890b0d321e640b982cd186a2a1421f814d0bb6) (q (ReplayFast.packedGroup 6 0x156400f853b006e0a1c00a88990042023412384b1087602ea012c799006e0a1c012888f088a242c0b98019150a0aac497810300b100965428799004a1e7c4c0822b025d00965fc8019006e0a1c0108897056a0acc5428015113202343db879901da071c48582ef14160b5c08387cd00e207c461a84b1032210ec20e843112e20d0c03040218c462a143cc8129006e0a1c4858a850f32001400c82ab004a223c619805317f2005444c80310ef6255c3c1872707aa16cc32280210131014e5428037050e242c00c82ab00a500c63118037050e242c5428799000a00641558025111e1cdc61940258d3230a4333824f12550066031803115c600645428037050e005444c8799038e242c0948c35004a015c5fc402580622b8c01b828700c6223c542890b0f3200140128129186a10c42d9811f0fc6225c09e855b0575018e5428037050e00544858005004a16cc0318771003225a43cc8445125e2df402c4063950a14ec0188ae3004a006401b82870f6e2a1400a88990166071c4858bf90b7216dc29e8c3500ae138c311808d112e15dc32987910f16255c4a58ae5059e1ee43e6814903b20a0c084845503fa187a02cc0910939015e177888f0c461edc04688970aee029a018c6270031009602c8a85006e0a1c3cc8637004a223c218812e804b00dc1438015113200643118897004a11ac4f14025803200dc14380151132188c44b8799121605cc0128bf90c6e109c04680b30c4e2b8c2bb865314de1e2c1e4895714f613fa012c037050e18dc485801f00120dd200fc037050e1e644478431013630d200cca85006e0a1c0028799121630cc0188897003e19d461a87370c6e223c21381730ee62a9400c813b00c60b6200fc037050e00c444b802517f230cc54287990f061c9c02b801f111e01642d98129013314a41a186210851016601b82870ef6255c00a83d51131007e3bd8957006e0a1c00a889907aa242c01b82870062225c34c879902e6009454280150b6625a400f84a50632133a02bc77b12ae00dc1438031112e2a1400a8899004a30cc3cc890b00ae00844478173087e0f542d98969003e019418c814c804300dc5fc8a85050e005444c80b30ef6255c16a87830e4e1e6407681c70856016c16b81cb0d86008454285370a7a2b8c4d18c3480af00dc14380150c8a2262018cc3300ae11d42358799121600dc1438031111e05cc542864d004a01643be8971092a10fc156812909fe0c8412b8b5880b31e6454281431865015e3cc8037050e2a1400a88990c7230cc32a81610f2100c601b8287002a226431c8c33085600c2012cc33150a00dc1438799121609540128559111e10ac029808d0062225a029c009139500966198037050e005444c890b004a223c2158053112e1ce416786450c6e091c3be84b109661bb417981010f71014e6198037050e0094447842b002a226431c803188fe24da012cc33006e0a1c3db8015113202cc3cc890b00a60dd40b98c3505920164216808d112e2d6c3298655072612245728637048e1df43bd86ed12ae1ee41518851148a25fc0a48229006100163cc8037150a242c2b2809900ae095404e80a5186a0a1c00a8899112e001444783750d36156405a82ab02262a24619850f0f2100165428037050e005444c890b0f32015c05288970f6e02645718255013a30d4059808d0aca03b40e382ef086208ac3be8085131225c43bf8653189e13cc24282ab02320c7c090891f05761cbc1018025035600141fe8262824305b4004833c8233146428f850d04060092089c3fb02e61a6c22280690832141c03385af02be17c4066811305da105411b8cc4821712c405dc54b0076107a052c2550fa61a5c052409d808e15143a1821903c9018639287490f3a0d841e582d7060d015e0838037050e005444c864512162a140e38037050e1edc04c80ed002a2264571810b111e2fe461a80610aca02ec4b48057013a08ac3bd89570f061c9c3b7843107a602cc16b8673044a188c35f8c3300420c9c1b1410b80c22a1448581730d3202d421f810a803f002400f410b92561a640a6822d0742019a030cc35006e0a1c3db8a85002a226404c8bf915c615940e3890b05de023444b80a7111e01840858427088a246c61984890171042e5fc8037050e005444c806107aa00dc143890b05de2a140e3856501322b8c00a88990f6e30d40468897014e223c3cf879d0f4226044b8876f0cea179c61983c9021501864858037050e0bbc54281c70aca02645718bf9002a22643db8c35011a225c053888f02e616a42d98061102a19d42138c33125e035c085878b12ae04641368c87093e02d427a841d06aa0cc43bb4119802a226419584fe821724bc0b98015113215943bf865308d60aac0d380d102070924004830080c32fe45428037050e005444c85b9112e02343db809901662b8c2b281c712160bbc3be87830ef626244b8876f12ae1dfc329812700c217b42b28a85006e0a1c00a889917f2023444b80990efa25c43bf890b05de071c57187b7014e03961e4846b0ef6255c447817311321f3425880e509fd01860ff824b00c2284c19287070a1a065428f40a787a602ec218822b0c1e16e448d877d090a120c4b8824b03fe194a04cc627150a00dc1438015020616245fc859112161e642ca816d0b2602642b28c33014e042c0728c348217) (ReplayFast.packedGroup 6 0x540028051022a2c3c002801500a21a6c0218173014a0684019844500c200e407f8169019a1d64068806707c2094c5b3850707f6156200ac00504820a5400a80050482243206dc2b508f628f205ec3e9017a07740a88694818311bc469404380a21a6c0b981a101820b7406f8043060a04941298139025d0306299875901a214ac20883e103820d4c30180db0b56030409241df931628ca0eec4cd087a14120ddc1bb1941076e25e8ba680a7247c3f1402d805a0b52020c02d0081004e009802d00a50216016808483b3004c1a340c98026032203bc02d00ed075e009823481f300b407c41cd805a099203fc01300fd00a600980288397004c48c41c58026184a0e1c0130c6506fe009825e836b004c35341ad802619e209ac013026906ae0098334834f00b463c41a5802630420cec013047d0666009867a832b004c58d4193805a1bea0c8c0130589063e009891080b700b402d418b80262e2a0c3c02d12fd061601689348307004c3ee417980261a7a0b7c01311fd05ae009869c82cb004c3504163802622aa0b0c0131179055e0098896829b004c434414b8026236a0a4c0131205051600988f08287004c483413d80262332097c013058d04b601682a8822f004c2d74107802616c2024c01311f100d600988808067110c29c83e9006601241d5821b042a182c3ac816b006900c62b2803102ed012634d853900660fa459483aa806714e42218033170201243ac81b914e20934068408b8b921a4404541018166040431b401f8b8214ec00f4101800e1df2053c2ad083d0296009862c811b0ab45a540518d3609540218186805b0234009c0b30026014401680a7052a13e2028c62500a1026611080110fe90146009805109d200b6312802c80a30554053404382d60b74184402d8c46010c009853b014e095434b802d02520d3c4cf873900a21d643058a2907be0342028c9db15d61f22016c0130a76029c12a802c8087004c05382550a760144016c0050fb6012c4f0401381321894310802d1132010c4798905014e23ec00280a50c46237439b877d131204bc480812d149e00bc0098882814b00b450d8898812b025429e834f05ce055a050cbd9050900b63108625005a209405287db0c4a00b44338297112900b631280a08027038c0808013174600b2080c4411229028605080a5008602cc08b40a18142218c14b88908143010c311812f0286088431b877b12ae1df44ad8989016617cc02d86cb152e07640e4871f020204f414b87af10ca028408341018166224c08081068287218414b888e827b217414b888a826f0a7c5de412f814a010c05980a702e213a204ac751161202543898b2504b20412093c259141d02d646c842d1195010e05280a70d32188c05a804302e62d340718039108a2f6410940438086188c07540b5808602d45f08b4f139d02d60538209012102ae46c8137085a04a446540438c42010c05381270c4a02943ab81710525010e09380a70c4a02cc0218891014a05c44c74043824e029c3128623016602943ab8171016a151c13d812f0c6e1e0c39380ab0686263c42a886d00862222055c52f0156070a097c0a702e218940598a58824f049c052862511322b6414b87db10d5049e0938625112223dc47a80a5016618dc3bd8957177a0b244fc84de824f0294311814309c6189409386370ef6255c3be875f016604bc1f9828f055a04f45a7805980b2224a097c6370ef6255c3be875f014e05144498149025e23220a4c893071a016405786ac828b02cc2da8641177a154c1508508824f18dc3bd89570efa1d7c05988d7195e049c2b3883d177a28841d6845302960b441134143814a189444a8297052a1f6c433414191ae19245de413d944220f4258837a825f2f8426f41278ef6235c5a3888a8133189404c410d824e0a240864127913e10ac451412187e625ac23686b8823f088458587f4822f1f6c2744113853221d2086c8b1085622d2083c75f13122824187883c82070a6c433410191260d4444740a1820202844de811a82030fcc23b8abc81cb12c420e40dd938a04a448740bb855a107205ac0b50176175c04840bb816a02ac06e40b5869e2cec05a40b984ae0ea205ac0911695029e3128132814b189400240a187e60ca45a8409d835a16fa04dc89d1152229c410889e813311c4002406f862a01ba040c19b036a27b414081dd02b608c41754071822e02b2034c645048d005e14480171145018e45a822b115d01860b9844500d1016614b886480af0d3c21e85cd0a720fa43988a29101a0dac050804880a711d44cc8338808311d432b403784b2156a018cadd0b1a2b140a2401382ce0432006c00904ae0664006832102b2004a00fcb7d0a5606dc00f4021887e016200fc43f0122013c15340198b720c4a004c5d5010100160028bf9003e30cc00c8037050e008444b82b505662a1400a8899011a1edc3cc81c712160bbc004848708fe193c0948c350cea02e43c185b90ede092c07285ec80132a143cc812f000a2fe400f8c33006e0a1c0108897150a005444c82cf011a1edc3cc8675085a091c3be877b123612c44b8895715c6291450585b3032201044474005921600dc3cc8287150a00641558255000a14ec018857300123332018c5cb0c0e00961da8528803f00dc143801511320b3c012801905561e644858a8504aa))) (q (q (ReplayFast.packedGroup 6 0x1e1c16581650006037448789c500b6043431480250b6600d2012c0030a761cc453180c3004a06445468aa304e9009629d80250c16180c1288075022d009601283ea80770a3444e403581520612009c003005602cc00989a902a6004401c8031006a1a6c0b9843f019d00d60018629000600ac00981a3006226a4008803901da054c17785e30166016c04c86370efa1dec03b805f12b625c44ab84b1097212dc00a816d033e15242e080c5020a027412c8257043e03440b380e101ea032c139891f01921572018c0350516058a009c0030a7602dc12a803b00261a6c02b804b067e06ec0f2860b0c1a02442e087590316074c4924013805600ec04180b7011e095429d8053009600c40dd805b0896057c4db80d100260574592401388961eb43e48421028e0d545ae801302b21ed2029c003005600ec3f3823d0132000c0af8adf069e020c05b89a7011e095429d805301aa078c038815b164a053c39882bd0db603bc2d985df055606bc196824518561e443c9836f0e221d84499856b114d014e02987c88107058c146814c80a712c456f834f0a7602cc0bb805300e20b9c5a481de80e31d64390405395be05dc04185cb07be096c3988607039e062c05780708077000c05b802b01b2048c02d8099007623cc0e888fb035a2404467802f124d00ee29d803b00a5022608a80488077038401d87590a51014e00180d901da023c05b81c7011205140b18195029604f40e1822b024201a43c1877b00a612c425c872712ae05bc21283d5043a0d0c35f835e811f000c0db856c8113000c05b825501b214ec01880890ae602cc05683550e6210942d984b105ce023c0ef88d2815b000c06180ad062e010e5ad8042811314ec4db402b8056081c1b48079959608ec0ea8a5f01c625dc03c402b811200aa060c2ab17a1022600180a10b960d5c2648a1d021e03040698377127100ae2f1805b0482047c01581430fc2220c35488dd053a038c08080888057090401581b90482016c177802b01d6063c074844b0c6e017c0ba82c90e7a03940344175850a09f413f81990382034a015c1751596295450080e302f20b240158068837300d414e814c80372714487801b00a3312c14480508037000c1ce85450035018e0b0828902c5005e4c0801700c506d6431829b116d06c60b082990069069606b892081fb21ec14e8862819f03f4070833b049a0c2c18482ab140a0b24067835c82bf227c146885c8247000c21f81730bc206c4091815f05da28141f3845f06b9048e00181230361017e0598981010a017c14e87b2834721e414588a2833f2fec0cf81848343228c1468860820b04140d0832080ef1dec4ab80770f9a06d2062c25b04ba041406281a18262201a0cfc4b70471066612d8a72831f21e414e8860813f027c02e416d82ee20d407c8bd1037e11fc609848305662a5c3e3816c82f31eb41e687f480f701ec0b885468103000c0de896f0fb62b9c025808101a505b608d81f5043a279a044c089028e043a07dc0fb174104fe1b389ce82571df44ad8169128a063a045c0a3011504460e3803707aa29141cb809a806f00140bb8af3195e32ec5fa8036821f0a0413f842505ba251a04dc09b066d035e0bb898912e22f4452482af115e22dc3eb88b0818f00bc3ef40c18e7a1eaa05cc68b11a902964aa802680f70a4413d827f050a034c2ea873080eb000c48f85c10a7620744db8a630e620344063807a80c30294080405588ea0302026c46b02fe05e402d8061055a01d418e80d700a90026004846b02fe05e40268c7d00b60664156831d0642321402ac50309fa10fc095404d93f225bc33b8ca2806f0c9c08c4021801201341568021087e05cc18e805d0bae00dc02a404d800605fc0b5804d017228140338aab02da032c124813f021e0342033c003140a019c0fc824f033e030a01bc0370222019c5f781ef062e0342088c037021e2db4088407980062b2c50081c100f2030c4ee40c98006281413a80c301960a92029c5c10a7620745318add0e62051c5ae8b25062e02b408280c900a50256094809480c301840ccc6110aee069209bc0f9032618540d28c13026e2ee20c7c981016601fc02f811d11dd063600480a082fb000c585801082d31f1c46e811d11b1055e4b8817701f62ba2023c00307d21124314804703460db41d2811681ef000c1f485390892011c1ce818d03720d240ab80c301ed055e3ac8a9d01a1015e5a58057012105465128a81116903a629c8291069e2f84074413990c213cc42e40e9936e03a205ac0b5025d040e08188ba826705f4001400189e212d4000412f8fb2040446c4125834e11bc47788b50d1623aa036c06d11dd04560eb813c817b132c34780bc81f728940e240df82e610fc07e40cd91461eec02f40b78c52000a058c489056a28f2052c42f01660fcc23a8bc7039a02c405b40618c2a26fa02fc46f03d9016e3158002800b099c001c133000a028c001405985a6076a002c00500b20a5407d889880b3000c02f80a5125e0282028c89d085a227a001c0050006055c02882970299014623880030fb6063a021ca81174211d44694003800a11c4001401592f21f1a001c0b309d2005403f80b3000a1f6c5f081710a161eb402c81990c6e1df43bd898912e2000c0ec8957004e064c5d588950906016c1198bbc806716cc0c240158266) (ReplayFast.packedGroup 6 0x2602d8005001e000400381b102fe055c3be80e70002001c002803f121d001e0768001000a05fc00380630252002c3798c7d0aee016c00480fb18961e441448981113e19d444e400b800e00040948063000a003c0bb800b00b6006c006400b8002018c002817f02a2005c3c840078016001a004c0010c6e1df44b8800502fe04bc0d380090389003600081a480132fc405c4007800200140bf8b0b0482016c073877d12b625c409280888003000c3148003000a002400089a905be06e4003800d0d260e6c28e822f00520c0c15580250c5604fa006c0070012000407e81b9000a05fc0c787ad08de0554337801c800f001400480011352021c004800101fa00144d481b902fe063c2378155003a19bc11082bf01410006001862900120014000893b00610006004800502fe016c00080bf0266003400a8475085a0044003866f0f8100460aa80048003000c02d80ed00120bbc002817f003200440d1800d00021fd41c085e30046040200cc93b0009002605b80050146006400489a7000a05fc041805b02be11d4110866f0f9e003c0bb8042803302dc001801901b2016c002817f003e01240a5813d06ce0fcc0358144803f000c06c801901da016c177800501460006002817f0fea015407380b5008606ac337877d0f0a15f42bf806d0fa2231c4b8874d07a60e1c05880008033000c06c808b000900264fd8005800a00241b48079121d004e08988b08013001400489c513f225bc0ea86c50102001400489c513f225bc0ea86c512790026001862900b600143ed81290012014440a4009800a1f6c03180130de604a463e857700b61df44b880d7034e03ec0268008800b02dc002401590e60a2c44e400d983621d2003c8a9051621fa002c05b000a004c003800d0d5206e44d480fd01d618dc3be89710032005200ec867053a21fa00cc0130c6e1df44b8895b0ef605a43a08c4d128a15dc030401581421324046854700f6043c14880f901a611ac037400d8006004c002800d0022151c01c800702e610fc02780df01fe025c0708b370006034465a8cbd031209c4180400d8eae001e009800500b602cc03f8007037226a40c782210c6e1df43bd812b12e21d7c4ab8137031a159409c84f3053a21d2003c00301da016c009816b00fe001417780b302fa151c3fa80e70efa1dec4ad89710ebe255c0038031034600d409b8077002a12c40cf85b30a560cbc04f855d140a041c10a81810fda04d2003c01300b605f4073877b12ae00142a3807f15960b240c285b30e7a14a2002c2ef002602cc0e3800d09c6007c02d80070fce020c0af87cf01d602dc4d38637000a15dc337877d0f061dec1ac80250912121c4c4876f12ae0acc01386cb0496065c2f4860f0e5a16dc0224005800a1f3c0af8083134e18dc2bb866f0efa0094244848713120464193803b0039001e001801301b2007c02d800d016e02cc00381830286058c0ca80490296070c0a4813d04c210b433a80690efa1dec4c486ed12ae0674016818700420fcc02c8323035215840e4844f023604b40fd87b8800f000c3148003000a036402d81c70026001c47d88dd119e00bc4828577085a19d4012866f0efa0ad424389890231001e001801301b2016c00f800d038e02cc00c86370efa1dec4c4895b12e2255c00380a5023a00840a0809b032602c401b83d4800f000c02d80d90026006431b877d131225c43bd895712b603b400680b30fb2236400380b1004204440c940198006004c06c800d087e016c0e382ef015600643cf879d0f42197c4b8876f00560ab405d80a700420df41aa83570326034462f82ab033606cc0788c76805700ac3a0842d0aee231a015c005105a029446088d50aee1dfc5e882b508f204641ad85e70bda16e41254021855a008200cc00300b6004c055801f01b202cc00c81410cfa10b456d889c8033000c059801300b602ac00f86cb01b200342a4802b085a1f0c463889d0aee098416783d50f9a12c4010805900821d0400c850d03fa1e2c37f8109129607ac096402b801a10fc059801300b602ac00f86cb038e1f1c324889f11aa2e9c0c2818704c215dc258802100b2006403986f900561e4432f871102f61e0413c402b989a1dfc06d8479032d008600180d9004209dc02e401f8026142c015803d01d62f8431b877d1312007c0a581c300f6067200fc02b007a03ac5f086370ef6255c3be898913f20b244b7850b02e2007c01980c6807b1d5c006402b80fa24bc00640258c6e25cc5e8400d800618a40128013005600343d680830342269c02d815f08fe19bc3e74035930202cc042828d0199003600180130056009403f81c7016603b402d809901ce1e0c3bd872712ae00340a28195029604f40e1814903962a5c0c386cb060e0d8a006c003002600ac02d80e70ef6255c3be875f12e2009404c807f016604ac09b8021001a1594060803c801b095c032877b12ae1df44b8800d0ab611ac2d980f28043000c5028341007a049c0108067027604c463b80928057000c012801300fe02cc008808300b6026431b812b0efa1dec04a89710ebe255c09b4025802601fc4fc896f05922f843ed87ad0c6e1dec4ab81850b66007e39e8bec8027004c0158787004a000c48789c5006a14ec031843f003e016c31480d70f3a042c1054035800614ec5f380f7123e011a012c02b0026)) (q (ReplayFast.packedGroup 2 0x3ac0054007800600040b0829b02990016002800f0002000c02d8009000e0032005c001000a05fc5ad80fa8013088405e89ce800f000c0008005138a08141b44003800618a4000800502fe001c48781b10012016c0098475034e1e444c086370cea00fc625829910e500260008007121e0014004868f146d) (ReplayFast.packedGroup 0 0x2000c1b489c50a16001c0008003036a001402d81030aee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388758 : (runProg 6 (evenMask 217) (s2388758,get4 s2388758 0) p2388758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h52 h60 h64 h107 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2388758 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u6 Z1073 6),Z2122,Z2904⟩,⟨⟨(R u71 Z311 71),Z4046,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2342,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z580,Z4161,Z580,Z580⟩,(R Z1634 u92 92),Z2484,Z3521⟩,⟨(R u1 Z811 1),Z1892,Z2770,Z3861⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3982,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1113 7),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z377 1),Z4068,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u29 Z1439 29),Z2367,(R Z3313 u124 124)⟩,⟨(R u6 Z648 6),Z1701,(R u122 Z2578 122),Z3641⟩,⟨Z880,(R u70 Z1947 70),Z2793,Z3884⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,Z1158,(R u107 Z2258 107),(R u57 Z3116 57)⟩,⟨⟨Z448,Z4102,Z448,Z448⟩,Z1522,(R u107 Z2409 107),Z3352⟩,⟨Z686,Z1745,Z2686,Z3746⟩,⟨(R u115 Z939 115),(R u71 Z2002 71),(R u115 Z2833 115),Z3914⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4024,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u29 Z1229 29) 57),(R (R Z2323 u105 105) u125 125),(R u122 Z3201 122)⟩,⟨⟨(R u107 Z507 107),Z4133,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1569,Z2432,Z3415⟩,⟨Z735,(R Z1824 u52 52),(R (R Z2751 u113 113) u125 125),Z3806⟩,⟨(R Z1001 u92 92),Z2045,Z2856,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3965,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1086 70),(R Z2140 u58 58),Z2909⟩,⟨⟨Z315,Z4051,Z315,Z315⟩,(R u60 (R u28 Z1382 28) 60),Z2348,Z3292⟩,⟨(R u29 Z599 29),(R Z1638 u92 92),(R u57 Z2493 57),Z3550⟩,⟨(R (R Z840 u89 89) u113 113),Z1905,Z2780,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3986,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1126 7),Z2234,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u65 Z399 65),Z4073,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u29 Z1454 29),Z2377,Z3319⟩,⟨Z656,Z1710,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3658⟩,⟨Z892,Z1952,Z2800,Z3900⟩⟩,⟨⟨⟨Z188,Z4008,Z188,Z188⟩,Z1194,Z2267,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z454,Z4108,Z454,Z454⟩,Z1534,(R u107 Z2413 107),Z3375⟩,⟨(R u7 Z701 7),(R u115 Z1775 115),Z2700,Z3759⟩,⟨(R Z974 u52 52),Z2011,(R u115 Z2837 115),Z3918⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4030,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1275,(R (R Z2328 u105 105) u125 125),Z3211⟩,⟨⟨(R u107 Z519 107),Z4139,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1581 u93 93),(R Z2456 u64 64),Z3445⟩,⟨Z772,Z1849,Z2755,Z3826⟩,⟨(R u29 Z1019 29),Z2054,(R (R Z2881 u52 52) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1095 70),(R u122 Z2155 122),(R u57 Z2920 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4056,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u60 (R u28 Z1388 28) 60),Z2358,Z3299⟩,⟨Z613,(R u1 Z1649 1),(R u57 Z2506 57),Z3575⟩,⟨Z860,(R u6 Z1924 6),Z2784,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),(R u60 Z2240 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z425,Z4091,Z425,Z425⟩,(R u29 Z1488 29),Z2382,Z3328⟩,⟨(R u70 Z668 70),Z1722,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3707⟩,⟨(R Z921 u51 51),(R u7 Z1978 7),Z2805,Z3904⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4014,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1202,Z2283,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,(R u29 Z1549 29),Z2418,Z3382⟩,⟨(R u71 Z720 71),(R u107 Z1783 107),Z2721,Z3775⟩,⟨Z984,Z2025,Z2841,Z3925⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4035,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1312,Z2333,(R Z3233 u64 64)⟩,⟨⟨Z555,Z4145,Z555,Z555⟩,(R u28 Z1588 28),(R Z2461 u64 64),Z3472⟩,⟨Z781,Z1866,Z2760,Z3830⟩,⟨Z1043,Z2062,Z2888,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3978,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R u107 Z2205 107),(R u57 Z2924 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4062,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u60 (R u28 Z1393 28) 60),Z2362,Z3306⟩,⟨Z633,(R (R Z1687 u105 105) u113 113),(R (R Z2562 u52 52) u58 58),Z3596⟩,⟨Z872,(R u70 Z1940 70),Z2788,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),(R u107 Z2251 107),(R u57 Z3106 57)⟩,⟨⟨Z437,Z4097,Z437,Z437⟩,Z1500,Z2392,Z3337⟩,⟨(R u70 Z676 70),Z1736,(R u115 Z2679 115),Z3713⟩,⟨Z929,(R u71 Z1994 71),Z2815,Z3908⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4019,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1212,Z2299,(R u122 Z3195 122)⟩,⟨⟨Z501,Z4119,Z501,Z501⟩,Z1559,Z2422,Z3388⟩,⟨(R u71 Z727 71),Z1799,Z2736,Z3782⟩,⟨Z993,Z2038,Z2846,Z3931⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4040,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1348,Z2337,Z3246⟩,⟨⟨(R Z576 u92 92),Z4151,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1623,Z2476,Z3505⟩,⟨Z792,Z1880,Z2765,Z3854⟩,⟨(R u6 Z1063 6),(R u57 Z2081 57),Z2896,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3962,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1074 6),Z2124,Z2906⟩,⟨⟨(R u71 Z312 71),Z4047,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1373 u92 92) u123 123),Z2343,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z587,Z4163,Z587,Z587⟩,(R Z1635 u92 92),Z2485,Z3524⟩,⟨(R u65 Z821 65),Z1895,Z2771,Z3862⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3983,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1118 7),(R (R u107 Z2221 107) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u1 Z386 1),Z4069,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u29 Z1450 29),Z2368,(R Z3316 u124 124)⟩,⟨(R u6 Z650 6),Z1704,(R Z2590 u113 113),Z3645⟩,⟨Z882,(R u70 Z1949 70),Z2794,Z3885⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,Z1163,Z2260,(R u57 Z3117 57)⟩,⟨⟨Z450,Z4104,Z450,Z450⟩,Z1523,Z2410,Z3353⟩,⟨(R u7 Z694 7),Z1746,Z2689,Z3754⟩,⟨(R u115 Z942 115),(R u71 Z2003 71),Z2834,Z3915⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4025,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1231 57),(R Z2324 u105 105),(R u122 Z3202 122)⟩,⟨⟨(R u107 Z510 107),Z4135,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1570,Z2435,Z3417⟩,⟨Z739,(R Z1825 u52 52),(R (R Z2752 u113 113) u125 125),Z3817⟩,⟨(R Z1002 u92 92),Z2048,Z2859,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1089 70),(R Z2141 u58 58),Z2910⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u60 (R u28 Z1384 28) 60),Z2351,Z3293⟩,⟨(R Z602 u5 5),(R Z1639 u92 92),(R u57 Z2496 57),Z3564⟩,⟨Z845,(R u6 Z1912 6),Z2781,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3989,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1130 7),(R u60 Z2235 60),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u65 Z405 65),Z4075,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1481,Z2379,Z3320⟩,⟨(R u70 Z661 70),Z1716,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3663⟩,⟨Z894,Z1958,Z2801,Z3901⟩⟩,⟨⟨⟨Z189,Z4011,Z189,Z189⟩,Z1196,(R Z2275 u124 124),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,(R u29 Z1535 29),(R u107 Z2414 107),Z3376⟩,⟨(R u7 Z706 7),(R u107 Z1777 107),Z2703,Z3760⟩,⟨Z978,Z2016,(R u115 Z2838 115),Z3921⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4031,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u28 Z1283 28),Z2329,Z3227⟩,⟨⟨Z521,Z4140,Z521,Z521⟩,(R Z1584 u93 93),(R Z2458 u64 64),Z3446⟩,⟨Z775,Z1850,Z2756,Z3827⟩,⟨(R Z1027 u5 5),Z2059,(R (R Z2884 u52 52) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1097 70),(R u122 Z2162 122),(R u57 Z2921 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4058,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1389 28),Z2359,Z3300⟩,⟨Z619,(R u1 Z1650 1),Z2541,Z3589⟩,⟨Z863,(R u6 Z1925 6),Z2785,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),(R u60 Z2242 60),(R u57 Z3012 57)⟩,⟨⟨Z428,Z4093,Z428,Z428⟩,(R u29 Z1490 29),Z2385,Z3331⟩,⟨(R u70 Z670 70),Z1725,(R u115 Z2674 115),Z3708⟩,⟨Z925,(R u71 Z1988 71),Z2806,Z3905⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4015,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1204,Z2287,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,(R u29 Z1550 29),(R u107 Z2419 107),Z3384⟩,⟨(R u71 Z721 71),(R u115 Z1784 115),Z2722,Z3776⟩,⟨Z987,Z2028,(R u115 Z2843 115),Z3926⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4036,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u122 Z1315 122),Z2334,(R Z3234 u64 64)⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,Z1615,Z2462,Z3489⟩,⟨Z784,(R Z1874 u5 5),Z2761,Z3833⟩,⟨(R (R Z1051 u69 69) u93 93),(R u57 Z2070 57),Z2890,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3979,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R u107 Z2214 107),(R u57 Z2926 57)⟩,⟨⟨Z368,Z4064,Z368,Z368⟩,(R u60 (R u28 Z1394 28) 60),Z2363,Z3310⟩,⟨(R u6 Z642 6),Z1693,(R (R Z2563 u52 52) u58 58),Z3611⟩,⟨Z873,(R u70 Z1941 70),Z2790,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),(R u107 Z2253 107),(R u57 Z3110 57)⟩,⟨⟨Z440,Z4098,Z440,Z440⟩,Z1518,Z2396,Z3339⟩,⟨(R u70 Z677 70),Z1741,(R u115 Z2680 115),Z3733⟩,⟨(R u115 Z931 115),(R u71 Z1997 71),Z2820,Z3909⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4020,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1213,Z2300,(R u122 Z3196 122)⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,Z1565,Z2424,Z3390⟩,⟨(R u71 Z729 71),Z1810,(R (R Z2747 u113 113) u125 125),Z3783⟩,⟨Z996,Z2039,Z2847,Z3932⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4041,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1365,Z2339,Z3247⟩,⟨⟨(R Z577 u92 92),Z4152,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1627,Z2480,Z3515⟩,⟨(R u1 Z795 1),Z1886,Z2766,Z3858⟩,⟨(R u6 Z1065 6),(R u57 Z2083 57),Z2897,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3963,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),Z2126,Z2907⟩,⟨⟨(R u71 Z313 71),Z4048,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1374 u89 89) u123 123),Z2345,(R Z3262 u123 123)⟩,⟨⟨(R u29 Z590 29),Z4164,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1636 u92 92),Z2486,Z3545⟩,⟨(R u65 Z824 65),(R Z1900 u69 69),Z2776,Z3863⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3984,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z391,Z4070,Z391,Z391⟩,(R u29 Z1451 29),Z2369,Z3317⟩,⟨(R u6 Z651 6),Z1705,(R u115 Z2626 115),Z3653⟩,⟨Z884,(R u70 Z1950 70),Z2796,Z3897⟩⟩,⟨⟨⟨Z162,Z4006,Z162,Z162⟩,Z1184,Z2262,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z451,Z4105,Z451,Z451⟩,(R Z1531 u93 93),Z2411,Z3372⟩,⟨(R u7 Z695 7),(R (R Z1772 u43 43) u51 51),Z2692,Z3756⟩,⟨Z945,(R u71 Z2004 71),Z2835,Z3916⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4027,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u29 Z1234 29) 57),(R (R Z2325 u105 105) u125 125),(R u122 Z3203 122)⟩,⟨⟨(R u107 Z513 107),Z4136,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1578,Z2437,Z3425⟩,⟨Z760,Z1847,Z2753,Z3823⟩,⟨(R Z1003 u92 92),Z2049,Z2862,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1091 70),(R Z2142 u58 58),Z2911⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4054,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u60 (R u28 Z1385 28) 60),Z2356,Z3294⟩,⟨Z607,Z1640,(R u57 Z2497 57),Z3566⟩,⟨Z849,(R u6 Z1920 6),Z2782,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3990,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1139 71),(R u60 Z2237 60),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4076,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u29 Z1482 29),Z2380,Z3321⟩,⟨(R u70 Z664 70),Z1720,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3690⟩,⟨Z896,(R u7 Z1967 7),Z2803,Z3902⟩⟩,⟨⟨⟨Z190,Z4012,Z190,Z190⟩,Z1198,Z2276,Z3158⟩,⟨⟨Z460,Z4111,Z460,Z460⟩,(R u29 Z1538 29),(R u107 Z2415 107),Z3378⟩,⟨(R u71 Z714 71),(R u115 Z1778 115),Z2706,Z3762⟩,⟨Z980,Z2019,(R u115 Z2839 115),Z3922⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4032,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1286,Z2330,Z3231⟩,⟨⟨Z527,Z4142,Z527,Z527⟩,(R Z1586 u93 93),(R Z2459 u64 64),Z3456⟩,⟨Z777,Z1851,Z2758,Z3828⟩,⟨Z1034,Z2060,(R (R Z2885 u52 52) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R Z2165 u105 105),(R u57 Z2922 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4059,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u60 (R u28 Z1390 28) 60),Z2360,Z3304⟩,⟨(R (R Z627 u69 69) u93 93),(R u65 Z1673 65),Z2547,Z3591⟩,⟨Z866,(R u70 Z1935 70),Z2786,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u60 Z2243 60),(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z431,Z4094,Z431,Z431⟩,(R u29 Z1491 29),Z2386,Z3333⟩,⟨(R u70 Z673 70),Z1730,(R u115 Z2676 115),Z3710⟩,⟨Z926,(R u71 Z1991 71),Z2808,Z3906⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4016,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1207,Z2289,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,Z1552,(R u107 Z2420 107),Z3385⟩,⟨(R u71 Z723 71),(R u115 (R u107 Z1786 107) 115),Z2729,Z3778⟩,⟨Z989,Z2033,(R u115 Z2844 115),Z3929⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4037,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1316 u89 89) u92 92),Z2335,(R Z3236 u64 64)⟩,⟨⟨(R Z574 u92 92),Z4148,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1616,Z2464,Z3491⟩,⟨Z786,(R Z1875 u5 5),Z2762,Z3835⟩,⟨(R (R Z1054 u69 69) u93 93),(R u57 Z2072 57),Z2893,Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3980,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z373 1),Z4065,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u60 (R u28 Z1395 28) 60),Z2365,(R Z3311 u124 124)⟩,⟨(R u6 Z644 6),Z1695,(R (R Z2565 u52 52) u58 58),Z3613⟩,⟨Z875,(R u70 Z1944 70),Z2791,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),(R u107 Z2254 107),(R u57 Z3111 57)⟩,⟨⟨Z442,Z4100,Z442,Z442⟩,Z1519,Z2398,Z3341⟩,⟨(R u70 Z679 70),Z1742,(R u115 Z2683 115),Z3735⟩,⟨(R u115 Z933 115),(R u71 Z1999 71),Z2821,Z3910⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4021,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 (R u29 Z1223 29) 57),Z2301,(R u122 Z3197 122)⟩,⟨⟨(R u107 Z504 107),Z4122,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1566,(R u107 Z2425 107),Z3408⟩,⟨(R u71 Z730 71),(R Z1820 u52 52),(R (R Z2748 u113 113) u125 125),Z3801⟩,⟨(R Z998 u92 92),Z2042,(R u115 Z2849 115),Z3935⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4043,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2340,Z3257⟩,⟨⟨(R Z578 u92 92),Z4158,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1628,Z2482,Z3517⟩,⟨(R u1 Z798 1),Z1889,Z2767,Z3859⟩,⟨(R u6 Z1067 6),(R Z2086 u43 43),Z2898,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3964,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),(R Z2138 u58 58),Z2908⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4050,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u60 (R u28 Z1379 28) 60),Z2346,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u29 Z596 29),Z4167,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1637,Z2487,Z3546⟩,⟨(R u65 Z830 65),(R Z1901 u69 69),Z2777,Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3985,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1124 7),Z2223,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z396 65),Z4072,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u29 Z1453 29),Z2371,Z3318⟩,⟨(R u6 Z653 6),Z1707,(R u115 Z2639 115),Z3656⟩,⟨Z886,(R u70 Z1951 70),Z2797,Z3898⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,Z1189,Z2264,(R u57 Z3122 57)⟩,⟨⟨Z453,Z4106,Z453,Z453⟩,(R Z1532 u93 93),Z2412,Z3373⟩,⟨(R u7 Z700 7),(R u107 Z1774 107),(R Z2699 u124 124),Z3757⟩,⟨Z951,Z2005,Z2836,Z3917⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4028,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1269,(R (R Z2327 u105 105) u125 125),(R Z3208 u125 125)⟩,⟨⟨(R u107 Z516 107),Z4138,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1579,Z2444,Z3441⟩,⟨Z771,Z1848,Z2754,Z3825⟩,⟨Z1004,Z2051,(R (R Z2880 u52 52) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),(R Z2143 u58 58),(R u57 Z2919 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4055,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 Z1386 28),Z2357,Z3298⟩,⟨Z610,(R u1 Z1647 1),(R u57 Z2505 57),Z3572⟩,⟨Z858,(R u6 Z1921 6),Z2783,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3991,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1142 71),(R u60 Z2239 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z421,Z4090,Z421,Z421⟩,(R u29 Z1485 29),Z2381,Z3325⟩,⟨(R u70 Z667 70),Z1721,(R (R u115 Z2645 115) u123 123),Z3701⟩,⟨Z898,(R u7 Z1968 7),Z2804,Z3903⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4013,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1200,Z2280,Z3178⟩,⟨⟨Z463,Z4112,Z463,Z463⟩,(R u29 Z1547 29),Z2416,Z3380⟩,⟨(R u71 Z717 71),(R u115 (R u107 Z1780 107) 115),Z2707,Z3763⟩,⟨Z981,Z2023,Z2840,Z3924⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4033,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1294 u58 58),Z2332,(R Z3232 u64 64)⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,Z1587,(R Z2460 u64 64),Z3469⟩,⟨Z778,Z1852,Z2759,Z3829⟩,⟨Z1037,Z2061,Z2887,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R u107 Z2201 107),(R u57 Z2923 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4061,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u60 (R u28 Z1391 28) 60),Z2361,Z3305⟩,⟨(R (R Z630 u69 69) u93 93),(R u65 Z1679 65),Z2548,Z3593⟩,⟨Z868,(R u70 Z1938 70),Z2787,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),(R u107 Z2250 107),(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64)⟩,⟨⟨Z434,Z4095,Z434,Z434⟩,Z1499,Z2390,Z3335⟩,⟨(R u70 Z674 70),Z1731,(R u115 Z2677 115),Z3712⟩,⟨(R u115 Z928 115),(R u71 Z1993 71),Z2814,Z3907⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4017,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1210,Z2297,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z499 u43 43),Z4118,(R Z499 u43 43),(R Z499 u43 43)⟩,Z1553,(R u107 Z2421 107),Z3386⟩,⟨(R u71 Z726 71),(R u115 (R u107 Z1789 107) 115),Z2730,Z3780⟩,⟨Z990,Z2035,(R u115 Z2845 115),Z3930⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4039,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1322,Z2336,Z3245⟩,⟨⟨Z575,Z4149,Z575,Z575⟩,Z1617,Z2473,Z3495⟩,⟨Z789,Z1879,Z2764,Z3837⟩,⟨Z1057,(R u57 Z2074 57),Z2895,Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3981,Z35,Z35⟩,Z1110,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z376 1),Z4066,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u29 Z1430 29),Z2366,(R Z3312 u124 124)⟩,⟨(R u6 Z647 6),Z1696,(R (R Z2567 u52 52) u58 58),Z3620⟩,⟨Z876,(R u70 Z1946 70),Z2792,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),(R u107 Z2256 107),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z443,Z4101,Z443,Z443⟩,Z1520,(R Z2404 u43 43),Z3351⟩,⟨Z682,Z1744,Z2685,Z3739⟩,⟨(R u115 Z937 115),(R u71 Z2000 71),(R Z2829 u51 51),Z3913⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4023,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1225 57),Z2304,Z3198⟩,⟨⟨Z506,Z4132,Z506,Z506⟩,Z1567,(R u107 Z2427 107),Z3412⟩,⟨(R u71 Z732 71),(R Z1823 u52 52),(R Z2750 u125 125),Z3803⟩,⟨(R Z999 u92 92),Z2043,(R u115 Z2850 115),Z3936⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4044,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2341,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z579 u92 92),Z4160,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1629,Z2483,Z3519⟩,⟨(R u1 Z802 1),Z1890,Z2768,Z3860⟩,⟨(R u6 Z1071 6),Z2117,Z2900,Z3958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388758 ok2388758)
