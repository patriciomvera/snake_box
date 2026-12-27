import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2477428 : Store4 := (node (node (node (node (node (lf 548899) (lf 69823350956079) (lf 69826438291535) (lf 16912449553)) (node (lf 120407194820755) (lf 58829979607107) (lf 25636626542) (lf 128655746220096)) (node (lf 1384489) (lf 139103053717661) (lf 3522869) (lf 1384489)) (node (lf 1387141674136125476) (lf 136904835915945) (lf 12080021509) (lf 1387141674136125476))) (node (node (lf 1613957) (lf 1581121) (lf 13577312605488510992464) (lf 16644374568)) (node (lf 14966579355) (lf 8707854109071898132676) (lf 141304224751809) (lf 1835220)) (node (lf 1053944579064430763) (lf 1153045214564843680) (lf 3342673) (lf 1053944579064430763)) (node (lf 136901614297269) (lf 61030211084331) (lf 15704342533) (lf 136901614297269))) (node (node (lf 385041) (lf 13356277955) (lf 8892402629997261095088) (lf 139650057355316)) (node (lf 29139809902627) (lf 132505178579145) (lf 3482023) (lf 15436873830)) (node (lf 4228259887) (lf 130307766132933) (lf 3457387) (lf 4228259887)) (node (lf 855787295844155546) (lf 110016382146554406048989228) (lf 15301927012) (lf 855787295844155546))) (node (node (lf 1319057) (lf 7822338331541218279556) (lf 2089195) (lf 14228602938)) (node (lf 125906229469349) (lf 14967087323) (lf 3522845) (lf 139653412798566)) (node (lf 91880723694654925561987088) (lf 1071984270166769830) (lf 3187075) (lf 91880723694654925561987088)) (node (lf 139101174472891) (lf 9298226494919463764140) (lf 1638417) (lf 139101174472891)))) (node (node (node (lf 1597573) (lf 106115691405471) (lf 140203907735783) (lf 98967321215016)) (node (lf 10537361557) (lf 1053962173398221003) (lf 210015244632126) (lf 139650862661696)) (node (lf 1333122667527872548) (lf 123710025195679) (lf 3522875) (lf 1333122667527872548)) (node (lf 103366442524836) (lf 132506789388457) (lf 12483338298) (lf 103366442524836))) (node (node (lf 756683911430455428) (lf 175926223028272) (lf 13577312605488242360368) (lf 102266661453876)) (node (lf 123708011454621) (lf 14966989007) (lf 141303956250849) (lf 16107864176)) (node (lf 90673421238059478307651620) (lf 6778806339) (lf 3318163) (lf 90673421238059478307651620)) (node (lf 106115288703145) (lf 1941613) (lf 2031749) (lf 106115288703145))) (node (node (lf 1302673) (lf 1613893) (lf 811059) (lf 1736886)) (node (lf 55528357437477) (lf 8855378520966094717072) (lf 3195149) (lf 16913268860)) (node (lf 11879702695) (lf 129757943210180) (lf 3408241) (lf 11879702695)) (node (lf 68723839311931) (lf 132507057873069) (lf 16912539772) (lf 68723839311931))) (node (node (lf 10335977619) (lf 127007486173379) (lf 1925307) (lf 126456320278586)) (node (lf 1368103) (lf 68725718605853) (lf 3424553) (lf 139653681234026)) (node (lf 132504104607917) (lf 62129454243941) (lf 3416479) (lf 132504104607917)) (node (lf 106115557138589) (lf 62129856929871) (lf 1835025) (lf 106115557138589)))) (node (node (node (lf 1335443) (lf 140200686117023) (lf 140203907735727) (lf 13423149096)) (node (lf 14832378013) (lf 6241755205) (lf 141304358969585) (lf 15302459492)) (node (lf 58827831877675) (lf 1144037465621381278) (lf 3440961) (lf 58827831877675)) (node (lf 105015777091751) (lf 136905372803273) (lf 1736837) (lf 105015777091751))) (node (node (lf 630801) (lf 106115557171361) (lf 132507192107185) (lf 119858847760436)) (node (lf 2886000675) (lf 14966972615) (lf 9482770506746634698944) (lf 15034171482)) (node (lf 11879686309) (lf 7181459523) (lf 3457381) (lf 11879686309)) (node (lf 864792845495992488) (lf 59930565189677) (lf 17046741118) (lf 864792845495992488))) (node (node (lf 1695879) (lf 125907571876035) (lf 140754200363192) (lf 15436529766)) (node (lf 88255274378863047984037892) (lf 14765695124) (lf 3326221) (lf 131956697071716)) (node (lf 12819226791) (lf 129757741613220) (lf 3539313) (lf 12819226791)) (node (lf 68723570860077) (lf 139104396091621) (lf 12080021521) (lf 68723570860077))) (node (node (lf 810733704834072708) (lf 128107132035269) (lf 208915598770268) (lf 138550948364346)) (node (lf 127004935774371) (lf 139103053766869) (lf 3309867) (lf 16913465468)) (node (lf 3959857203) (lf 132506789404901) (lf 3359103) (lf 3959857203)) (node (lf 139100905971885) (lf 62129856897071) (lf 15435874321) (lf 139100905971885)))) (node (node (node (lf 565253) (lf 140200551833775) (lf 9372022478413690945710) (lf 125355600674856)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 141304358904001) (lf 2031816)) (node (lf 10994736874783114616866) (lf 1153045214564942032) (lf 3342661) (lf 10994736874783114616866)) (node (lf 104465954168998) (lf 9150666052579048063144) (lf 15301640197) (lf 104465954168998))) (node (node (lf 1417373) (lf 9445602264933327044768) (lf 141303419347153) (lf 128654940913716)) (node (lf 11476967587) (lf 1513254010252525584) (lf 3219847) (lf 131956025983066)) (node (lf 15906218149) (lf 13134568226422340206628) (lf 3424615) (lf 15906218149)) (node (lf 34638710399019) (lf 68727060930637) (lf 12483354682) (lf 34638710399019))) (node (node (lf 927837191354318982) (lf 117111747322053) (lf 2089213) (lf 16912924796)) (node (lf 125905692565667) (lf 1794139) (lf 3293455) (lf 128658296356966)) (node (lf 62126769446959) (lf 131407277777063) (lf 3473779) (lf 62126769446959)) (node (lf 68723839311901) (lf 139104396091565) (lf 12482723857) (lf 68723839311901))) (node (node (lf 155035032059931) (lf 1044949476249747592) (lf 1711436585126035516) (lf 119859653066816)) (node (lf 127005338427555) (lf 123709890928797) (lf 3375413) (lf 127005338427555)) (node (lf 33538661834789) (lf 136905372803303) (lf 3473791) (lf 33538661834789)) (node (lf 9298023808194401632412) (lf 61030076833871) (lf 16107044881) (lf 9298023808194401632412))))) (node (node (node (node (lf 141841429446660) (lf 69823216705583) (lf 69826438291503) (lf 16912621692)) (node (lf 6241361947) (lf 12175256455500821782594) (lf 210015244632126) (lf 131954281152576)) (node (lf 26940786663461) (lf 8265136760400524181660) (lf 3359035) (lf 26940786663461)) (node (lf 169328817643556) (lf 128108608430249) (lf 12080685108) (lf 169328817643556))) (node (node (lf 1122439) (lf 1441187619047702576) (lf 13577312605488510992432) (lf 138549740404776)) (node (lf 14966841503) (lf 5436465227) (lf 141304224686305) (lf 15302557796)) (node (lf 1417261) (lf 1153045214430625952) (lf 3359067) (lf 1417261)) (node (lf 106115288719529) (lf 13355938164705535475786) (lf 16107044869) (lf 106115288719529))) (node (node (lf 647185) (lf 13624713411) (lf 9445818464107209818288) (lf 12483739706)) (node (lf 55528088969251) (lf 132506252353741) (lf 3547567) (lf 15705309290)) (node (lf 3154468903) (lf 130307766132901) (lf 3309933) (lf 3154468903)) (node (lf 1548349) (lf 132507057873125) (lf 15436144742) (lf 1548349))) (node (node (lf 1450129) (lf 113812943986883) (lf 2089179) (lf 119859250413626)) (node (lf 125906229502117) (lf 999920078253801626) (lf 3195173) (lf 131957099724906)) (node (lf 132503030849705) (lf 127558852591782) (lf 3219847) (lf 132503030849705)) (node (lf 103916399665325) (lf 1957999) (lf 1638545) (lf 103916399665325)))) (node (node (node (lf 1204359) (lf 106115691372719) (lf 132507192058063) (lf 12215189544)) (node (lf 12684861595) (lf 6241755211) (lf 141304358756543) (lf 1736904)) (node (lf 6789194545579406164104) (lf 140202833862863) (lf 3350935) (lf 6789194545579406164104)) (node (lf 103366442524820) (lf 136904835899593) (lf 12885426181) (lf 103366442524820))) (node (node (lf 900799099506311300) (lf 175926223011888) (lf 13577312604388730732592) (lf 105565196386356)) (node (lf 864779649745649808) (lf 16040730831) (lf 141303956250817) (lf 2031828)) (node (lf 11611234469) (lf 6778806307) (lf 3375461) (lf 11611234469)) (node (lf 136902151184565) (lf 62129722712165) (lf 16912449541) (lf 136902151184565))) (node (node (lf 1695889) (lf 55530505150531) (lf 24831082546) (lf 14631223386)) (node (lf 55528894308389) (lf 8855446076609906966672) (lf 3244301) (lf 17047486590)) (node (lf 12819243183) (lf 129757943210148) (lf 3441009) (lf 12819243183)) (node (lf 33539064504365) (lf 139104127639781) (lf 17046757502) (lf 33539064504365))) (node (node (lf 117108525670547) (lf 927851487757353094) (lf 1794235) (lf 128655343566906)) (node (lf 56627600613411) (lf 1567303803656044572) (lf 3457321) (lf 16644964464)) (node (lf 132504104607913) (lf 57731273498665) (lf 3441021) (lf 132504104607913)) (node (lf 139101174472885) (lf 62129856929839) (lf 1835153) (lf 139101174472885)))) (node (node (node (lf 1597603) (lf 105015911309487) (lf 140203773452495) (lf 14228455464)) (node (lf 12684861589) (lf 7315628109) (lf 141304358969569) (lf 15436677222)) (node (lf 58827831894059) (lf 1144036915530023070) (lf 3473729) (lf 58827831894059)) (node (lf 104465954168998) (lf 136905372803241) (lf 14630469637) (lf 104465954168998))) (node (node (lf 9887797121271134814212) (lf 9445602264933595545776) (lf 132507192074449) (lf 15033860148)) (node (lf 3422904355) (lf 16040714439) (lf 3162371) (lf 125358956118106)) (node (lf 12685025453) (lf 1876069) (lf 3539301) (lf 12685025453)) (node (lf 1116998273120780456) (lf 68726792478797) (lf 11275395112) (lf 1116998273120780456))) (node (node (lf 1433759) (lf 117111747289283) (lf 17181909176) (lf 15704965226)) (node (lf 99517145063587) (lf 14295793812) (lf 3162383) (lf 16644866148)) (node (lf 16040452263) (lf 1892455) (lf 3359091) (lf 16040452263)) (node (lf 35738221977645) (lf 132507057823949) (lf 12080783412) (lf 35738221977645))) (node (node (lf 954848892909928580) (lf 1044949476249747652) (lf 208915598770236) (lf 139650460008506)) (node (lf 100617059377319) (lf 121510733455517) (lf 3457325) (lf 17047683198)) (node (lf 3557187619) (lf 136904835916005) (lf 3383707) (lf 3557187619)) (node (lf 139100905971869) (lf 69826572574799) (lf 15436226662) (lf 139100905971869)))) (node (node (node (lf 1122437) (lf 140200551833759) (lf 1974385) (lf 126455112319016)) (node (lf 12819112095) (lf 15906513101) (lf 141304358772929) (lf 16913072252)) (node (lf 10994736881380318601250) (lf 1013431976714698912) (lf 3162443) (lf 10994736881380318601250)) (node (lf 12752183462) (lf 8855486620552901755048) (lf 15301910628) (lf 12752183462))) (node (node (lf 1679517) (lf 9445602263833815416992) (lf 132507057660081) (lf 131953475846196)) (node (lf 11476983971) (lf 132505178595529) (lf 3227907) (lf 16644784218)) (node (lf 15906349229) (lf 13134550210374361710628) (lf 3457383) (lf 15906349229)) (node (lf 11584834534455804051498) (lf 68727060930605) (lf 1638535) (lf 11584834534455804051498))) (node (node (lf 401425) (lf 125907840344261) (lf 2072811) (lf 17047142526)) (node (lf 125906229436579) (lf 190221686366282) (lf 3162395) (lf 131956831289446)) (node (lf 35737416605737) (lf 131407143297191) (lf 3539315) (lf 35737416605737)) (node (lf 68723570810925) (lf 139104127590605) (lf 12483436602) (lf 68723570810925))) (node (node (lf 87421711769747) (lf 1044949476249731208) (lf 17249050845) (lf 15033958464)) (node (lf 127005875298467) (lf 139103322218701) (lf 3391797) (lf 127005875298467)) (node (lf 1387141674136125476) (lf 132506789404873) (lf 3539327) (lf 1387141674136125476)) (node (lf 9298023808193998979228) (lf 61030076833839) (lf 16107315312) (lf 9298023808193998979228))))) (node (node (node (node (lf 1204357) (lf 106115691405495) (lf 132507192090855) (lf 17046683665)) (node (lf 6241624093) (lf 981897982156300482) (lf 25636626494) (lf 16644571200)) (node (lf 10920940892388331929636) (lf 9298167940976811278492) (lf 3391803) (lf 10920940892388331929636)) (node (lf 103916265447589) (lf 136905372803301) (lf 1490949) (lf 103916265447589))) (node (node (lf 1368199) (lf 175926223028284) (lf 111225344864161882050265136) (lf 139649252048936)) (node (lf 123705863954589) (lf 7449747535) (lf 141304224686273) (lf 15436775526)) (node (lf 7315234859) (lf 6913040483) (lf 3391835) (lf 7315234859)) (node (lf 136902151184567) (lf 13355938164705535475754) (lf 16107217008) (lf 136902151184567))) (node (node (lf 647215) (lf 13624729795) (lf 9445818464106941382832) (lf 12886392896)) (node (lf 55528894275619) (lf 132506252353737) (lf 3383707) (lf 16107962480)) (node (lf 4228243495) (lf 128108474179749) (lf 3285391) (lf 4228243495)) (node (lf 35738222026805) (lf 139104396091627) (lf 16107233392) (lf 35738222026805))) (node (node (lf 1712273) (lf 127007083520195) (lf 2089147) (lf 15033909306)) (node (lf 6641602578041397330052) (lf 1810525) (lf 3309861) (lf 16644915306)) (node (lf 132504104607919) (lf 130857387475110) (lf 3375485) (lf 132504104607919)) (node (lf 103916399665309) (lf 62129856929895) (lf 1736721) (lf 103916399665309)))) (node (node (node (lf 1335431) (lf 106115691372703) (lf 132507192058031) (lf 102265856147496)) (node (lf 14832345243) (lf 5436448837) (lf 17114718431) (lf 14631370842)) (node (lf 8560118009301034123428) (lf 140202833862815) (lf 3375425) (lf 8560118009301034123428)) (node (lf 101167217803412) (lf 136904835899561) (lf 1638405) (lf 101167217803412))) (node (node (lf 237585) (lf 106115691421857) (lf 132507192107241) (lf 13423247412)) (node (lf 1008894837821505680) (lf 13893198023) (lf 141303956119745) (lf 16913170556)) (node (lf 12684992683) (lf 7181492323) (lf 3391845) (lf 12684992683)) (node (lf 136901614280873) (lf 68727060930667) (lf 16912523388) (lf 136901614280873))) (node (node (lf 1302663) (lf 1459208065340948484) (lf 141303956185273) (lf 1835190)) (node (lf 55528894341157) (lf 121510330671253) (lf 3260685) (lf 126459138850916)) (node (lf 16040468655) (lf 1062977070777794724) (lf 3457393) (lf 16040468655)) (node (lf 33539064504349) (lf 130307900350669) (lf 11274616849) (lf 33539064504349))) (node (node (lf 117110136283283) (lf 1035937878814244998) (lf 1144052859522465978) (lf 131953878499386)) (node (lf 56628003282983) (lf 123709890978005) (lf 3162411) (lf 138554572243056)) (node (lf 7084346957107568115856) (lf 62129454243881) (lf 3473789) (lf 7084346957107568115856)) (node (lf 139101174472877) (lf 69826572574823) (lf 15301640209) (lf 139101174472877)))) (node (node (node (lf 873787397950718084) (lf 105015911309471) (lf 140203773452463) (lf 119858042454056)) (node (lf 14832345237) (lf 13758980293) (lf 141304358969537) (lf 15705112682)) (node (lf 58827831861283) (lf 141302345474257) (lf 3522881) (lf 58827831861283)) (node (lf 12752191671) (lf 132506789159081) (lf 1835013) (lf 12752191671))) (node (node (lf 1286289) (lf 9445602264933595545760) (lf 132507192074417) (lf 125356405981236)) (node (lf 6644129827) (lf 16040845519) (lf 3187075) (lf 126458467762266)) (node (lf 15906250925) (lf 57731139018789) (lf 3359079) (lf 15906250925)) (node (lf 1116998273120764072) (lf 68726792478765) (lf 12080701492) (lf 1116998273120764072))) (node (node (lf 1695903) (lf 125907840311491) (lf 16712007864) (lf 16107618416)) (node (lf 125905424130211) (lf 120960574849172) (lf 3211535) (lf 138553766936676)) (node (lf 16040583343) (lf 1612349146718330978) (lf 3391859) (lf 16040583343)) (node (lf 68723839311925) (lf 132507057823917) (lf 1490961) (lf 68723839311925))) (node (node (lf 954862087519248516) (lf 936859236700815496) (lf 208915598639164) (lf 13423345728)) (node (lf 127005338443943) (lf 123709890928845) (lf 3522861) (lf 139654889193596)) (node (lf 3959840803) (lf 128108608659657) (lf 3408255) (lf 3959840803)) (node (lf 9298023808194401697964) (lf 69826572574767) (lf 15704342545) (lf 9298023808194401697964)))) (node (node (node (lf 1220741) (lf 9371810785588751483038) (lf 62129856946281) (lf 128654135607336)) (node (lf 14966595743) (lf 15906480325) (lf 141304224751857) (lf 17047289982)) (node (lf 837765199746654370) (lf 1153045214564941984) (lf 3178833) (lf 837765199746654370)) (node (lf 106115288719541) (lf 9150634525732254580904) (lf 15435874309) (lf 106115288719541))) (node (node (lf 1679533) (lf 1597507) (lf 9445818464107210014928) (lf 16644472884)) (node (lf 93469629776035) (lf 132506252353743) (lf 3416479) (lf 138553095848026)) (node (lf 8707709976289488486564) (lf 13134568224772871192612) (lf 3359083) (lf 8707709976289488486564)) (node (lf 11584834534455804051482) (lf 68726792429645) (lf 1736839) (lf 11584834534455804051482))) (node (node (lf 663569) (lf 125908377215173) (lf 2072795) (lf 105565599039546)) (node (lf 99517413531813) (lf 190221686366234) (lf 3195163) (lf 16644882534)) (node (lf 62126769446957) (lf 130857454854342) (lf 3252619) (lf 62126769446957)) (node (lf 68723570810909) (lf 139104127590573) (lf 12885426193) (lf 68723570810909))) (node (node (lf 120407060603027) (lf 58829979623499) (lf 1153060608667254972) (lf 125357211287616)) (node (lf 127005875364007) (lf 139103322218653) (lf 3424565) (lf 127005875364007)) (node (lf 169328817643570) (lf 132506789404841) (lf 11274616837) (lf 169328817643570)) (node (lf 1564735) (lf 69826438324303) (lf 2031633) (lf 1564735))))) (node (node (node (node (lf 1335429) (lf 106115691405487) (lf 140203907735787) (lf 17046839422)) (node (lf 1279072875734867994) (lf 1053955576194228418) (lf 210015244632126) (lf 138551351017536)) (node (lf 1333122667527872550) (lf 9298154428528259072156) (lf 3440955) (lf 1333122667527872550)) (node (lf 103915996881045) (lf 132506789388489) (lf 1491077) (lf 103915996881045))) (node (node (lf 1630343) (lf 1441187619047702576) (lf 13577312605488510795824) (lf 12215287860)) (node (lf 123708011454623) (lf 14027448519) (lf 141304224555201) (lf 15705210986)) (node (lf 4094009381) (lf 7181475939) (lf 3277149) (lf 4094009381)) (node (lf 136901614297257) (lf 1071986469458493610) (lf 2031621) (lf 136901614297257))) (node (node (lf 148439304618000) (lf 111063963566275) (lf 9445818463007429755056) (lf 1638582)) (node (lf 29140078370853) (lf 8265082710607389065360) (lf 3178765) (lf 2031840)) (node (lf 7449600047) (lf 130307497435301) (lf 3375473) (lf 7449600047)) (node (lf 35738222026797) (lf 132507057873101) (lf 2031751) (lf 35738222026797))) (node (node (lf 10403094675) (lf 127007486189767) (lf 1925339) (lf 125356808634426)) (node (lf 8412490009117514285188) (lf 68725718605901) (lf 3408169) (lf 138554169589866)) (node (lf 132503030833321) (lf 1908841) (lf 3391869) (lf 132503030833321)) (node (lf 106115557138605) (lf 69826572574827) (lf 1736849) (lf 106115557138605)))) (node (node (node (lf 1597575) (lf 140200686117047) (lf 140203907735759) (lf 105564391079976)) (node (lf 10805813397) (lf 6241787981) (lf 1153061708313116862) (lf 1835208)) (node (lf 8560118009301034123400) (lf 1008928926708908190) (lf 3408193) (lf 8560118009301034123400)) (node (lf 103366241058964) (lf 128108474212521) (lf 1638533) (lf 103366241058964))) (node (node (lf 368657) (lf 106115691389089) (lf 132507192107217) (lf 14228553780)) (node (lf 2617548835) (lf 16040714443) (lf 141303419248833) (lf 17047388286)) (node (lf 15906218155) (lf 6913024067) (lf 3424613) (lf 15906218155)) (node (lf 136902151184553) (lf 68726792478821) (lf 17046683653) (lf 136902151184553))) (node (node (lf 1433735) (lf 117111478853827) (lf 17181909224) (lf 15302312036)) (node (lf 88253503491431971867082756) (lf 14765695172) (lf 3293453) (lf 128658162139236)) (node (lf 11745452199) (lf 127558718357668) (lf 3482023) (lf 11745452199)) (node (lf 68723570860085) (lf 130307900350637) (lf 11275477032) (lf 68723570860085))) (node (node (lf 117110136348821) (lf 1035941177349128326) (lf 2072701) (lf 16644522042)) (node (lf 100616656707747) (lf 139103322218715) (lf 3195179) (lf 139654083887216)) (node (lf 8855234388183685070992) (lf 62129454227497) (lf 3539325) (lf 8855234388183685070992)) (node (lf 139101174472861) (lf 62129856897103) (lf 15302008932) (lf 139101174472861)))) (node (node (node (lf 303109) (lf 140200551866551) (lf 8855513644349823500462) (lf 15033761832)) (node (lf 14832607389) (lf 14027432133) (lf 141304358904033) (lf 16107765872)) (node (lf 10994520702001000833058) (lf 123709890896033) (lf 3547567) (lf 10994520702001000833058)) (node (lf 12349530278) (lf 136904835670185) (lf 1835141) (lf 12349530278))) (node (node (lf 1679505) (lf 9445602264933595480224) (lf 132507057856721) (lf 126455917625396)) (node (lf 11208532131) (lf 1712209) (lf 3195139) (lf 128657491050586)) (node (lf 12684992677) (lf 13134568226422340206660) (lf 3408231) (lf 12684992677)) (node (lf 1531963) (lf 68727060930661) (lf 1491079) (lf 1531963))) (node (node (lf 1695919) (lf 125908377182403) (lf 140754200363192) (lf 2031798)) (node (lf 99517413499043) (lf 120960574849172) (lf 3260687) (lf 139653278580836)) (node (lf 62125695688745) (lf 13208364209916567371814) (lf 3424627) (lf 62125695688745)) (node (lf 68723839311917) (lf 139104396091597) (lf 1491089) (lf 68723839311917))) (node (node (lf 50031738724379) (lf 1044945627757707400) (lf 1711436585126035516) (lf 14228652096)) (node (lf 127005875314855) (lf 139103322218709) (lf 3211569) (lf 127005875314855)) (node (lf 1482805) (lf 128108608659625) (lf 3441023) (lf 1482805)) (node (lf 9298023808194401697948) (lf 69826438324327) (lf 15704662122) (lf 9298023808194401697948)))) (node (node (node (lf 1351813) (lf 9371806279240076607646) (lf 62129856946225) (lf 131952670539816)) (node (lf 12819095707) (lf 15906611405) (lf 141304224751841) (lf 14631469146)) (node (lf 1053937981860438178) (lf 9445746397716005126304) (lf 3211601) (lf 1053937981860438178)) (node (lf 101717107974313) (lf 1925227) (lf 15436128358) (lf 101717107974313))) (node (node (lf 918828892453732484) (lf 5033730115) (lf 9445818464107210014896) (lf 138550545711156)) (node (lf 1351717) (lf 123709085556937) (lf 3449251) (lf 15302656100)) (node (lf 3288719399) (lf 13134568226422339960868) (lf 3391851) (lf 3288719399)) (node (lf 11584825526706189451290) (lf 68726792429613) (lf 1835143) (lf 11584825526706189451290))) (node (node (lf 1187977) (lf 125908377247941) (lf 2072763) (lf 13423296570)) (node (lf 125905692598437) (lf 190221619118106) (lf 3277083) (lf 138553901154406)) (node (lf 62126769446953) (lf 130857454854310) (lf 3449251) (lf 62126769446953)) (node (lf 106115557187741) (lf 9298240007368015970476) (lf 12886089792) (lf 106115557187741))) (node (node (lf 102815008776339) (lf 58829979639883) (lf 2089087) (lf 126456722931776)) (node (lf 8486285992611741450374) (lf 139103053717709) (lf 3473717) (lf 8486285992611741450374)) (node (lf 169328347856932) (lf 136904835915977) (lf 11275378728) (lf 169328347856932)) (node (lf 69823350956091) (lf 69826438324271) (lf 2031761) (lf 69823350956091))))))
set_option maxRecDepth 524288 in
private def p2477428 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x34600b80d0849b006412642b980ba0ae2087c381021d09be013826e84d7009c135426d804e09b2163c065058d0b2603282ca82df01941644071803a01c2039c01d00e5018e031816e82db018c0b640ab80c202aa014c023005100ae011802a815b01840564261804e1c2a07fc02104c101d600e807481cf009407f401f803e039a072c01f01c9090e14a82428fdf0e3422a47ed807a07ea3f5c7af0905150615a82a9088914fe21f82ab088d13f62a785408793157c27e43c78ad214fa097c3c7079200fa08fc12f023d133e0198529099d1fa61d684728fcf1e743c082f08fbf1f7c32447e58f0211ca3f1c3f709011f861d686a68a8f0e3422845358a8e14d23efc1a30b011f7625782c508891f6e21184730fb3159c2a4425b84b60d223bbc3d50eed1f5e19283ed06ad1f5607b81928fa70dbc3d047d189061f3e0ff86448f9b185c36286cb0cca1f2e0af81ff04451f2613582a7056611023e3c2150e150bfe18082ff007d1f1617d82fd007d1f0e0c68189012601ca2aac55508951f0606a834a8ed300943b4416382c6104422247bf803a008416947bd82e2190a143c0cb050e1e9a3ddc325064e1b62143c72b02f5090e12182868eff0d543bf83368f6305c40bd45f78922113a2edc3af08e116360af842a8a5f03ec0cd447b8abe14ba183c49508a50c161db858d0f6211c201bc4670bed00d6170806500c200d401b830506060c1c23d8320860b0c1417b85ea8ae31e9424043058bb60b840328061006a00dc1728305064217fc30185ef0952124c25685fb0c0e177c1db857108e11ee60fe81928bb70b840328061006a00dc3dc83050642176c30384930bfd176e170806500c200d401b87b9060a0c842ff84a9095a17ec2ef87bb0ae315942b98571090a1e740ff85da8f770b840328061006a00dc3dc8305064217fc25685df095217ec30182e509d60bc42edc5db08d217da38ec38b0e391ee63dc85fe8e3b019402f871c8f731ee41c585e28a9b153c2a647b988f6113a3d9c3750ee1174e1d5848b864e0ce2188c37106910bc61d6847085c30c442ff85d705c20bc4245874485e3175c17087650bfd0b8618885d305e20b8430187b30bbe075417284eb02e21ede2b584bf897e13f40be47b3862217fc3d985d68f6b0ea41a547b3892a018c030820f034a08e2187c1cf08e90bc623285da85c30b84025804905e20bdc187431185c2012c024831105da0c4a3d8c7130ac91ebe2b885478ae6151a3d6c78108e91eae3c084808f530f9419683548f4f032c38847a58aee14e62af853885c3012c0248037006a0b84183845906251e8e06581828e4f032c39347a182be108a3cfc3e30881043e031805f034e043a3cec3e709011df619383ab07ce1df419c473781ee1cda269c1ad08a112d625a84d3008d145607d83628987130c28a479b87ee0d52081c10308451bee37d852e8f3306840c4479787ee0d5a26ac3af08e512e626a8046896f12e425b4795842e066a3c9c0f70335131e26380328edb075423a451b83fe121a0fbc5610a3507d60fb803903e91cd6161876c821f03dc08741ef83de1cd23c8c29b052e0d2207cc40d01f20d7a3c7c1a303250f8614f803f05fa0f823c6c40d08891e2e349836b0c211e260f5818a8f0f099c1ae478582d608ca3c1c0e906bd1316262857109111e0639485648eff1c4c295473983521ce23bec77509011dee0fe81948ef3068422a477787a600fa274c55f09d11dd6394852a8ee7006400b87268ee309741a4476f87ae111a3b6c3d3088d1d6e1eb875a8ed7083c39d47558df613f22d7c20f032916361f6832506a91606102819489f703dc1af44bd8b0a005c2d385950b1a1d54256849f095216bc2c585ab0b4607f43a2858103aa06540c181a709f615f425e815f0a1e08aa3aac019002e114c22781a7034a0d9c1c8837f071615f42c585a30b3a16640af832502120cec29684e68b5f12b424f84a90926162c2d585a30b5e12142b884c50a1a089411481d502be1d542c0473381ee1cca3b4c15100b11d9e1bc844e8ecb0684229476381d21c623b0c2a509011d7e0d584528ebb15a427d452d8ad214b23adc3d9007d1d661c8844e8eaf096416744db8ac2136a3aac57d0ea70e5c39744dd8ac613723a8c3b706d21c423a7c74b09f11d361f984808e9713142b884848e9307ac0ce82348e8f069c0ca474583420652275c1c908e9130626084ea8e87112c27c85730aa5094e12982ce87bb0f7401f45678ad2159a3a0c19f03291cfe256844e8e7b06ac228473b833a065239cc16b04751cde0d381968a03130c280473583da00fa399c19f032d1cc625084528e5f06b422a472d86761cae29884fe8e5315cc2b84727864a0cea392c1a508a11c8e0dd8503898a140a390c19d032d1c7e0d284528e3b097413d471b86e6113a38cc1a1032d1c5e254844e8e2b05c40e7817a8e2715cc29a4711864a0ce2387c34f06960a741ea803e8e170acc385470d864e0eac1d2453d8ae614f2385c15500b11c261f286c08a77153c29d46ff8dfe000a298c4c10a6112de25b800289ab1354264c03309721322383c3e506ad12ce25a84b300051c16001803309661584263451d808e0ae426985610a391c0e1db870183aa11ca37fc047096e158c26a46fd89aa011a37dc4bf0ad51be607b83628def1b4c36e83690dd5) (q (ReplayFast.packedGroup 6 0xcc2413c1ff0caa1a0c411c4ad0e3d20861db84208e97071c375874b0b8513ce279856e8e97073c27c85010e5215bc24284810f3a0c3c23981cb07e61b941dc85a70bfa134417484670d75170e0e7817102f9071e00181c70b86188c3a5860f038a07fc0b8877a8e97127c38f860a837314ac0dc853d0e19174e1b785d28b87071c001874b0b861bb425986868b87208425988230cfa0dbc2e14825863a0c8c154816e9047127c3cb845309661712410c1710d0607fc0e2877b890a12fe25f85768e97071c001874b0ef6207e256871f0cb1174e06585d28ef71dec256871f0c8d1f36256871a8ef712b42e0877b0e3e193c065836f08b61f343dd857708f60ce41d586528f9b12043ce83ed0db11dee25687968e9712b438f8654838f071c34c43dd80ba016c21443db87b60f722ddc109019617b2170c47b0671008617085ba803b0074010859105ee0b5a170c06100ca0b8419145bb80c20194190453b85ee0b42290c2f7101d071e37581c70de1143615c80330a41071e00181710a1a12042ba86ab05ee071c28b8327101e1b4a286c3e7038d12ce0ff81811031000e001863283a30de422a41cb83a20eec23941038f4e0edc081871082b70dcc1a540038d96056c36386170a1a1b2425984ab0cf607fc2f48595090a16ec2bb85750d7e0f242b38715039614ec05f80c1000512ce0ad86c70a1a1b24362874b039e17a42ca8171090a15dc2ba83c90ace14141878473024a06f40dd83a907720edc04186bf098e138405a84b3065e1b041b9834b017e1c523a5c6c702b61434258864d034a1dec326450d836e128424e867b03fe07143e681818e96143200bc017030120761b38454903707fc40cc1c50e111df60ff84848b87032c3be85c2902b0f0c1a4472786e20f441a540898dca0c9c3694071859e203c12487270da5019e044806700e11d3e37e84ef023107360b881cd02f9056e0ad8632824b074423981250375156e10186fc8a4f0efc2ad415b8d96185c40a815b0a4e1d3c29386c7039e1ec40e5857f017e030435f88170d62000e2f4859502e206dc2c3830f07520a4c17484cb090a15dc270834b06e6000c19786c0902f1d2c2b24815902a1b2a19dc32506d60cea40ac2d902b6185c29385e90b2a05c40e787b70a7705c40e7830f08e60a4c29d82eb010606f40be83c90a0d149e0ff867b0c9a1c7c36342eb85d612ec293454f801a153a29dc1710a75204e0b4844690230fdc36e434d84ba0d32407c25d059d1c8e12b82ce8a77072c092872309f1135e29d84d6901b18ec1f68636901718e41f3863a86530cac19484b690130fdc36148078d8a0f9c361480581760472401c4d90a560ce2084c05b021120061f6867e8fff1a041f386828ffb027411b47fb801e002c01247cf869e0d2405b87ce8ff30f0c3fa47f7879e0d423fac37106951fce065833e8fe310141ae41cb82e2072a198c331000517c62f884b886630cc428b47d7869e0d243e7c13901c91f263c882c68397072c392c0c702f5171633a81a50c8d056e0ad86c70d921b2c31981b702e21c9433d81ff038a12142bb857b0792130c3d887cd017e1712392c45b0d86172c36083730e4a19323cbc38b089d1c260af82228b970cb41fb85170b9315d424045c7856609aa2e2c3d1070a0d2a0adc6bf02b61b1a268c2030971071e22d86e482b71b2431981710d96116c36183270a2e15d4240879d07ee1b143b386c0822303240e3815b022213422e1c45b0d0117061bf844e8b7f05c428b44dd89ba01e2268c3b109a116f628b85748b7707fc3a7856089bb137437e4561838a15822dcc2a9056209e22dbc60f06de1a0a2dac06f03d2062a2d9c2b104dd16c619687968b5b190c3e784848b4b0c9c19b45898b121b8c1d786d08b3f096413a459b849e09d22cbc7090d85163e1b786d28b130eb41db86ce8b0f161c33242d385a60254167458788e6073c3194583839e0edc2bf875508e50d96013802506c9157605c855c8aff032c38a457386d2186a2b4c18d031604dc00f456386fe11522b0c171019605ea2afc38b08a9157609580e48ab70324388428786d60a1a00ac5a5002915662c8855c8aaf161c2ad45558b5a15622a9c5970aad153e2d485548a8b16c42a945298b1e153a292c5830a89148e2cf85288a17166c29240598afe148a011c5890a15006e00d80228053006c014402b803600aa007c00f00b1003600680588017002c02c40158b8a00522aec5bd0029156e2db80148ab3172400a45578b7e00522aac5c70029154e2e580148a9f16ec00a45458b6a0052294c5c3002914962e080148a4716cc00a450b8b720052027c04f002901360268014804f009c00a4025804a0052011c0230029014602880148067142c01940478a52011a266c545099912ee2a284ba8007157400144ef8ac613ba271c56309c513b62b084ec89c3157c27045178ad21552284c5690a4914162b4850489b315cc26c44f58ae6148a094c5170251021e28b808689e7145c28444d18a9e1342225c55b089513862ab844a89b3154c22544d78ab2112a094c4f5025113462798128810f1384043404789b2011a266c4d7008d00ce26880328997132c01944bb899a00ca001c4bb00050c161b483048eff0c943bf47c7804e1f223d3c3690fad1c2e01387c685970dac3d3416180b60582067c017019d) (ReplayFast.packedGroup 6 0xcee010833a803b05dc00e40178202005a05ac47f01690ae61d882b8803b040400e401788fe005a2f3c3b70fb502d60bb80b48b3b16742f845e3864e1eda0dfc3d3037d177e196879a8a4f0dac293419987ee120a07ac40d01e9053e0d18198823b053c40240b981720472291c021001a002c007852286cb1e1c010800b001e00341b245d78c4203dc36e45cf80421da219dc00d0e49008601085ea865f0cbc1aa42ef839e0cea0e6c1cf08e5043e1b9845480cb075411880618ad611ca02fc0ef0325012e00880b70e0d01261928356806f0ebc19384d50672070c05f8188803f02dc00f403587ce1fac3e940218bae179c030803500ca178c18d80210bfe124c025804905de180c38e85ef0c0e12a42fd80850be60c4c02f837f04f609241db84ad0bbe043c2e781cd006d043e01084a90bf6043c0d385f30fde209c2f740358bce0bb401a429182b20a42417c1a30fa920b606d818e9057072423942ef85de127c2ff46f986ee1be2177c45908ba0bbc0328061063e0124025831285df0bbc01a4829875e0ce2413c49f0926180c04286068ff71e9424147c58b7a12123e1c7290e99050e13c814304f51efe0ce818a8f7305ac21f47b787560e8a3c2c4c3044505460cb815103291cbe0c6818901261cba3c1c18903cb078c0f2803e8eef06340c4834b069e024c14e872f827600fa26ec3810e5d0b7e0d6802885b70a7c04b803e81070b7c16d808309b91dce162831881eb0df407a835e8ebf175c006800b001e155a3adc4a502d6111a3a7c2c5095e0c8a3a5c3e50c710a460ae84b8800b001414843db800a0f6a152c00505491c9600287fa809f0014027404d800a0132028c00500a100960028024804f00140134365800a0d9217fc00505fd1c4600287768e1f00143e2412f800a04ba383c0050f850f8600283e08b8700143ad41ef800a07ba095c0050e1d00fe002803e823b04ac08e422f83d608bc2e140ad812202b22e1c08f031516be0d182050fa916a6107878e8b47069c004c39308ad001e1c98716800b001400480070f7e15622c8c3bf03ae11ca2c5c37d09f515f61f187828aa7127c2274543838a14d60b882868a3f07740c1450d810a0052282c2bd0879140e249845289ff06942d7415182a2039a27bc15f03aa1f6a26dc15f0446132e23984c18ace143a25fc0fd033512ce1f284228917067c0c6444985ca0c6221dc4a90ecd074e0e98724886f143c2b3876c88430754111441d87ce120a1e0c39303610cee3db8472866312943c2419981e6082c0cc4305895a1d7a17dc3ed0fb50bae26c85648573033424542a5879e0f3401f4293872209ea148c1f103e600fa137c2c504f1050e120826e8163050c0588116851f03841a5423183aa032c09f414186de0edc0af85750af2159c2a68141085507361b7832707ce0cdc0e3c7d3037b14b42a4416183b208aa0a0c3b708e6075c0ec81c908e2050414782a3054a0bac26387d309b61524284814580f20b7a0a0c47308e207640eb828f0a1904fe23d83c9067211240bd409d813a02aa093c5eb001a002c2a940c1890603a43dc40af83b60efc2394085876e0c941b483ed015e120c06083550efe0c1429b853900320a4429685670a961c4423983dd0842021409384c70ec212d2081c1a1032502be1f68369064a0edc2bb85750af211ec29c85670a9a1c4419b87730f4e040c238847307ba108c09380af052204fc04284c9099e13dc27281610e02033a060c3ed06d20edc0a281410f4e14d42114071865a1c1a022c40506bd00760ff8685008a000c05a801d0d561a6403880c105ca15ac18740c1879215fc3694071858a12bc0e785c309fe13e428085310e5215bc240847307c60ea421e836706f601c436e4045800602d425780210052007402285010ade0c3c17281cf08e60ea434c84af00420b141c382790646111c21e834b0566029c0b28169001a0392022c5c3003b07fc05a8003018212a400e86590e3e1a1a00ec1c703fe06f40e184a9003a1d9c02281cd0cfe113c1c2867d01961ec427f85310676092416741cd895200840f782c3064608c422941c783fe071a0e5c17f0e560cea0e3c4a900420074022853b05ee11f43ad844f011e10dc19141bf84be0c420dec2f705f60bbc01a859103de19da092c2c3064503060ff81fd016a000c2d485ff0de21aac32b868509460bdc16880c103de0b0c191823103290306251847d0eb6023c11b843b064502d600181c7002e187c060857d0b9a073c0b884850aee15d41e485670a0a0c3c23981cb037606f404183b9076e133c27284e1016a034438a40c183fe182c30788230c41005e0e38003002e1d2a022c6771046192200bc1cf02e2049425981bf090a15dc2ba85790ace14142a6830f08e6072c0dd81bd07520ee41db83ad039a0f240b881cf0e2a030405f8083002e133c26484f10a3e046402283f502ae0a4c1b382b908510a4e1a5844f095a19f2101c3b7085506fe09284b3039e05c40e687b7037d07362ee88230ba906fe0e78473075a0ee418781cb096607340b881bf09a20fcc25f8480839b1614411858a837f080c0b881cd010613fc27c84c10a061ca40df848107e6107c20e874f018202c40824125839e05c42d185f9104e12142bb85750ace14141878473024a06f40418293099e150c26583c902e215fc38a83c10182))) (q (ReplayFast.packedGroup 6 0x226433e428f871e0a3a477c1af072e115a471c8e308ad23b6165861e8a53002c007800d0a510a6e14d82c88edf15d428d42c185821dba01ac3ab006921f620d887c803b11fc00e415986d20562286c00f0a19005e0bb801680930dac02443fb865a0fea177c17105dd21f61a9887c90df0f644374127894a049a3c4c19d0f11008609d802091d7016c11548e982fa07b427c48e78d2e0db4308473d895a1cf23bbc0db0eed038607081ad0eed23960d0845091c7069432448e1834e192246cc6c90d7e1b0446c86ca8ffb1ff435148df8cce1834314865d038e19aa46ec6350c121f4c31547e1893e1d9229bc7e10a6d22ce37683ed0de921f644583e50dd121c6006887080e31c643a280e903fa21f4038418f826204cc0c745378c261cbc33b41998ce622cc3364103806e14dc2ba85b1033203a40fe81028fb30e443234559801a156226bc131026e08da23bc1c90f421f6423b43f182e2135a0acc15907e2179a20bc05500a6105a46dc0a9063d172644184728b7f16fc2e448d9810a1b12138c271013922ae3768687115619c23fec6a9010a1ab237dc0a30ff907b60b884d8824f0f640f6847c80e7003c0934011802201ca198c1fd03fe1a1419886568bbf19940b88632866307bc0d1833085730fdc2ef8480815f0ae437d80ae83c7078c44f48d788020d52109c2150426153a293c5270df6164246ac05b045101260768403009100de2968567006d064e0ce819283c3078423e4845894611f21abc0cb100903061fb856b0aca14e439480c106ad1c8615e872103291cbe0e4884486870d0c1e6872e91a7073c0b881ba91a3159c38048cf85ca11c2466c13703f5232e34281d50c79232618b8236918f18e43b686808fe71fcc2d286388fe716943f9861c918b1d9432d48c38eca1962460c2a9056a110a45fc88b090122364468622917b0f1c1d248bb83aa1fa245cc3e5108922de1f3866a916b013c028804d0a1922ce0428666916302d431a48af8eca191a456c6fb066d1cb6065872d0ac117ce0af85e689d717cc27548ab87da146a400c475110618a43b6865c8a8b220c2a286288f6f1df4400848088470eb4211431d8f6e0c72454c66d016a18ea453c66b016a18e23d4c7a90c75148e2918480914b02d4313480190021a0a451c19f031115160ea865c8a4719441f686548a1b002c2aa8523001a14342a2408181020132450c3b70399227e06e8188913b194444dc6590c9e021432a4899810a1a0a44bc0ad046d2256053874e8f7b1ef431348938196182a448c2710631223e33581ff0d012236065863e9117222c1f683e70db1222e36d83f70dc522261f284f6861f19bc187863c9103015444048878cc21abc05a862e910b1884375863d10aa1a12441c1cf039218aa426c1551099220602b821e8943128438f486f82d221ba43fc1e5031d21a636986f30de221a436e487d8f4a0662429c66f0dca1bc437588530c79202e405864090f719a41f6866c90f319bc37980b50c7921de33886f5016a18fa2efc7a50bbd17be2f7862890eb12ac38f4873848209aa438c00b0029153e005854e8ab3003c005855890df1294221486d817e1e62435c58908e521a604286ea83f300ec01e81f890cf19f40ea86348fb7191432186530c1607243ed48658b121b5437383ab0dd9218e001864290c3217403780d7007d1f6e0af83e5075a1f6a1abc32d06ad217e001865e90bb07a442dc19d0311204640886e490b306b40c448578dde1b6c2b886e28f771eec367832d0d991dd63ba83368a1b143428543fb81da0fec1ab4545801a1512092c4af0249135e19684d690a309244284855875a13da40cc3750509071e2e983ab038d1306260881890a7073c3f4485185ca0b3a413c413104d213e07b81a3032d21360a584428a8b002c00785448e4308342e787209097111421e813502d912662048499091d21260cf87d4908f07241d6884582be1f6a421c03f04be0b3a420c35f01fa0d92031c13100c520fe153826a8f8f05b43e3483d81fa08640c9483b81ee065a0f4c1e903ce00fa41cc1a7005120de1cb8835834e1152419c19f0e5d0276191809d063115fe1c885f6825b174c395857e824304b409048318356140a2b8c3f70ae216c23a1c561064a1d0a2e3c35f0b8e0d8a414c27d09710b6e10281928043008416d42df80420b7a397c0210e5d1e0e01087828eef00843bb4005804200121edc02107b50a9601082a4801b0084006400b8042002a007c021001d0bfe01082fe8e230084388470b80421c2a387c0210e1d04be010812e87c300841f045c38042170a0f7c02103dd04ae010812a80530084014402b804200aa130c02104c100fe010803e904f099c1b04805864e20a23f5c139031d153e010800f0a9d074e25b84c902e6074a147c02101c20a3c1a7829d0e5d0b4e18e8321053205ba0f2c02103c90ab601082f505f200fa142c02104ba203c1a4834f05a60a7c09c803e801306bc2558008848b0ab412282848f6f023c05547a9875a18e23cdc37106bd1e1e25787b88f03075c0ae82228ed30e54223474b82de0c62392c0850c751c7628d878110551c1e07e835e8c0f145c2ba84888c071eac2ed45ff8432189a2fdc82b0be71e043be45f185d611c22f7c667019618322f5c63b0e9618da26bc4d70f511556010800d001e002c2aa415382a6) (q (ReplayFast.packedGroup 6 0x198a3dbc5450fca12043db887a853f118414f86a5012e208c11d846910bd1a961e58461012e0f0c352846910ed1a9604b862f053e0f7c230809707860ea435486a5110e184c1f6836d09ee1ff433b43df88c21a741a1c38b10861aba14fc647053e118404b838b089e12b4234886285f312b417c80a910490a7e1e184610796025c1d486550cb2189c32d86510c8a0fb41ef860a84770e2c142409788c2025a0a5c2f90ab102f606d80bc812f0a940a5891702960a941e583c3012e155425887970c8d052e0a5834308a9052e0d0864880c708ec031823480fb01f40264091853e08d41198091026a00fa031c14b00c50986051826090e321c432d48098d82202436540ad847608cc04d80ac916f009413a4451916e237a1a7c70303aa11442b542c9869e1a1a155c6390c5618ec01a86348317062c15582c89107143c40d45f38c76220c30485f30c6920a61dd81d705f50f0622783c108a5127613f882885c31274498871f08be24c4170839106f20e4c489849d0eca24b2498c7d905c124be32086d70ce61a24312800d0dc124b6348862d0cbe184433a800d0d2524ae35186610c261a94317800d0ced249e02a80530831248e33c81ff0cc51ec627c87b080d301a402649198ce605c43204913870a0b8624e844e8187071c31480c308d618c2061c1c7006a08042e8836f07561e842a483c70e1a178c13f86fd09de0b8406480c3022d0b8619383ab0f420b842a5474b85a600ec048874a84b70e1c12d490b803e065a422c2f71089239e0f588db894e11f245ac13102d90c2e18588b49173124c22748b5861a002a385c70b033521c641b869c90870a1434e47d788aa114c1c884b085670acc1b185c710e61f5a3afc09b033512de1c1883486ab0da41f78354849712dc12584c88e87073c143421d80aa015c10e472b906e196a391c6970d361a4404286928b730fb424045598ab20b44391806b80d601322cfc4af11b5161e48986f084e7099412782728ab30ab4421455786960d24071825f007d155603782f905a10826104800a809f0f9c375404d809a013a028c1a90b6a07a448c404f80a2013c005454f81ee0df4022440d881a102c005452990ca161a286c6bf06de185a226c6b306de185219dc2cf05a2096416fc06f007d0b264938318853b086410d872b0015051e24081470909072e06582f7059e09240e5426f895a115a039c79d1245009e1c5855f04ba1e5c16f827b062a203a012c61d034e194a00dc1ab0e61005614e82ce801f05ac1ca87dc801b05c43a1400b802a21c4005800d001e153c013801b0a5209bc03940158a52106c2ac854f001a003c00580270036155c00a844d04ee0b242a9825d0926009428640158b3e155420d854f0f2e003c006800b0b8222d4485801511ce1d7a00ac00f001a002c19d80148b3f11642ac854f08ba113c189807305ee22441674557801e003400588b90aad09be1c8826e857f0afc2cf4143828601542dc892986320c84493c091015523be0d387ee87f309fc1fc83a2827f12b44774061827e0182492c1d103421e32491c91f0b59248607d8196923f11a4329491b8026171a41fc26b107e015c48d491d8d661af41d786b691ff0b0c47f491b8816212a3c6c7670b5312a4326414982921e32079c0f30b51246644f803e8fa3038c01f4517802612ae05b85c688a3032c1b783b7027d0d161bf838b0dc21b5c065875085af12ac3ac427587021142131c7a10f5e1f420c6c26304e905e629688050ace0c9c26a81790a2d062e15582b50641025e03781a10ef206340c58345012e0b5a48bc1ab0b6924560d0865a886f07540af84370445200611081771001244e33782ef0c79244625187728eeb0c9c1d587750f3914de29b86a890e3003c438490f856e1632068c0d10305220e441862889a70e0426945378a6e1ab21aec37106b9243637587f78b1e18822dbc5b70cf91fae36186bf0c66174c30b472b81ee209a2ddc5d10b7617322c1c0210fd504e61ba8138848f0994123452581c61fda285c6ed0c461e8434340598dca1b4c1d786f08047158439585d2802b005402c850b0a4a160c011486790ce1e52485c397089d2406135890090ab1974336860d0cd619c442a86289213104c134835c8f5b03e4006435f8f5a1202158c3a90fe9053615882b506b905260a6814906bd23f647e86d4920b241435449078dde18943e986d68fdb1a5c1f386948b9f00ec3f642619202173c130835e804b00940138362920b0f9c3534903900e1b2a3eac1a70fa924061b1815306b90ace1af82b306c50f7e1b684f683f70f7c0fd478b8f161a4244cc7e509091f5e00987d6869f226433f4139869e04e41a4489d913a196a3cac8650f2a1b42392c6370c8218fc3928634897316842fa84b88b3316642f684b891ff111c21e814d02d90b2613c8277052e0b22473c7190b9e1d1204ac8e70d2501d604a80748a8f069c2a348fd8dce18fc34386ed038e188a47dc67f0ae21a0247cc3ab0fa523de32786530756195247ac6510fc6194a0fdc13b03f522e601281968ffb06942c0410386d6040a3cac6cd0cfa186436a86cf06da22e21e9c7fd0d49096e1e9825a87bf00ec01c83de825700e4071812a81c30e34070433b86761e543af4747834e195210bc2170e8d1ff63fe86ae91e7196c0d0855f0d3923c63f0865a9133) (ReplayFast.packedGroup 6 0xfdc182846508c2170427f87bd08b217da1fbc4c109261184232845911721d642e083f703320d9c25f87650bd6196225fc5f302e212fa247c589091e124c45745898926119424783050eca22e41b38453035a1d641bf85890bd7194432a84610fb516a61db882a891f123c2f58646891f116423085eb0b52123c2fbc3f711720e441b384c10c4e21943dd84d90a56224c19c45f390ca1eec2f945eb8b52123c24984650332130423084590f7622e4229871f06ce069c2f5839110ca17ce2f984bf897e18fa2f9c00d0be61b6436f812d0c3517ce26c852b0aca0ce4165888d0e06183a006c6830c3e003436d45eb834e1c7c49645a988ca1ef422c848f09261184232819902e218fc45c84530e3e0d9c0d384bf0eb224b225fc62b0bd617ca247c4610982124c2fb843b0bfe1c7c22c848f0c721b9c2d486e2891f124c2ff871f0b8210ec26085f708ca06642308865091e18ac341812d0d0d123e2328199091e008c34b448f88ca0664249863b0c7e12fc0af85451056123c2b781fd0f0917fe21d84c10bee11940cc84610c4e194c32a812d0b1117de24988b90b820e0430845a9869e1a02260c5a909811726053800a8b5313fc32744c18b5218d4249867d0c9e11843678465033217240fe821904360c2c00584590daa114c0d3861909821b4415e89288983130445d45c98cfa16a431a864f08ca06640e2849308c217dc228845908a6069c2ff80fd0b921e522ffc19b0c9d17de1f1864f08ca066424984610cfa116445c84530daa0d9c0d385030c321cbc36885c98eb21a422d4c4930eca193a2c4c4590cb1142e38384508157124c22988b907361d2c16981af015512fe18585ff097e189a1fbc39711710ae6454819908fe21dc45883b700060ae441185c88573066445480b50c1215bc2618823057215143e542b9816a18aa149c7a103971ebc24040098a06193c32982b90c9a10ec32880090052182c1b581cb0cb60fdc32382c5052609243bf41cb8012182c21d8651106211940e587bd0e86189a15cc6530a1619343ec843b0ca217dc15c865a8a172074323864f0a1606b431386450a0615fc32d87010aca1ca42d4876711e9142e0d8860b06d6249432845038b1211bc02c85030952142a2f7c46b0331140e23780590b121d6428145af8952168a2cfc4af02d6161e162876884230c34108452383aa0d7a282c1fd0f2510fe21f853f083107460d081d08933000c0cc42c7895e103428282c68423084424c42c7881a002c0b2843e85330a64163450b8a161afa1d7c3b5075e1662285c3af0d85140e34a83af0d21082e105820d001508d625781e9046a08cc0548169007d1146185848e887306742c043e185ce11c218ec49f0b8109be0d2826e833319840cc831d0cca197c12e880f027304e4156431d863a190c0d3831d033220ec321431d887217bc3068667087218a422885330ade0c74170866d0ba6116c335431d87c2197421c8629063a20043384451887218a41f0850108a219c42a2818288a3066432f837f0aa619921f0c3e10c8510e621c8642863b190c18e843983321de41bf865e867f21b419f431d8332190c39b860d063a066433286430e6e208c21d866d08b2127c339871b08b6114218ec6650c86208c3388199087618a432e866d069e199c33082e5101e197a153c0b701c909de25685c08333198432183e1033209dc04b865f07161dc213bc669033209dc14d866d054e124c33983ed093e0c74306836d10aa009c32f42a783321e5c32f429b870a1c5a13bc65f063a06643cb825d071600a413d8277054e0a6c21c877089e709ec13b82a705370a6c3b8431d8c8623bc0ccc1990c8620dc32f41998cca066432e88230c85066633381990cca116433885030cd218341b584610cd60ebc032831c87c3208c33241998332072e0e584a90cc9072e22783910cbd066633481990ce2199433486610396127c229845b0cda19a41f084f28397199c41183050c521ef439881af0396183218ec31d0c5113ce33583e511be0c760d08642855305bc02a82a906390f860d38642878b05ac1628395001e111c1e283d107b2170c1f0859f01520ad437d823702aa002a241c73507a207bc3fa847d01be1c3a1e6c3f50402120a1e5c1cd09e6234a128c3cb0d55091e128824687970f2c1b382850d310f2e37583cd0de6116437884610dca0eb41e581b70dee1fdc32b883b033e161a1e6c6ab0d320d9c14283cc87f301ec03443cd879a1b9422d86f107961bac36986f70fee0edc2fd8685109e195a1e6c3670cae0a141e586eb0da61bdc3fb83271076067c0d1863d0d0a05c40ff87c48797195c33784690dca1bac23286f30f3a15d42b386ab08be1bc41d68699079a0f2c467880e879b1bac33786ab0d3211a437284650de61e742ba856708be1bc41d68367050a21a43fb84730b5e20ec0cf88ca87971bc436983e70eea21443014355864a0d52198c46f10cd0be61b68888854b0b84198429f865a0fe2036c2f712210136036804c80f701ec026407f80fe013204bc29f0a160e3404b82a5079a0f2c1e183a90d4a0be447788b90d36148c42146a5853e23bc32645238a4615d42b3862d0e0219d2285c38d05090a7e352823b053e0f0c1e5846107be0ea404a84690f6e1b7c45988ab0f5e142a3dbc3c308d20a7c1ef809707521eda331c631016a)))) (q (q (ReplayFast.packedGroup 6 0x133a1a1c47508e207641de84ce829700fc156875681ab0d241a5825f01aa037c0a5803e868314ac2b2833908e602fc0e18858866f1d7438a432b8b4e1bfa130c3890f7102ae43880aa829b053413042f988c21b0a177c1af0fdd0b7641b868e844f05c40e7875d02f906060c0822685a717f42ea88230bd10aa61be87b8852f1be407b870a85230cac0ba84d8812704dc049803e84330a441bf8218852309c41e940498092100c10087fa84e307d413884ad0d4109c60fa838b11c507d613781f501560a44356862f0d5219dc0ea86a7075a09c43ce429184de11a444342718aea159c23986ac84df0e2c10cc7790c9107d61c585530d4102ae05586ca83971c442ab41ad858607d2055c0ab0d3904a623481988157189430281ad0dc2072c36b80ab093e12b425486f50d121bbc094846902be0edc1b5832503320724415872f02b215ac2b683ef08f6153419b842b051a1472055c0ab118a19020fac2f5013902ae0e5844f07220864055845b0251072e3cb84a907be04a20d6c34308760dfc2a981ad0cb609bc05541ad86fe07d4320414385ee11f429d82cf012609c2006c139089e0e2c1bf8199001200340a181cb03590036368800d0c75072e33b83ed039607fc28d80b50af6182426187088397116c0e581ff038a0aac30441cb897e18aa0a1c8a5125d04fe0e5842882730b142548391005210ec0a141298dde1ba4094856b08f60a4432081390d3a1cac31285d30dae0e2c2a986ca82731abc14b82910c821ba4094856b08f61a7439586f50dde04fc3448625015602dc12e880f02721b8209fc13f095a18941a2844e852f1a7414b872b0c490a5e14886410dd21bbc094856b08f6174c36b816f0d5d0a46094856d0a9a1ba43778047052e189447986d707560dbc14883050d950a4637787a10d1104a614886cb060a04a414bc7530d3904a609486f50d121bbc14b86e90dae0eac14880470c4a241c1b78549122a00da148c1290dea1ba437782910d9504a637486ef052e1b5c1d586af0d960aa4320849f089e0d9c17b845308be04a40cc82cf04921694299850102fa05fc0e280cb0d1206bc31242a991e21b2a14bc6af0d960a5c24f879705ee113c32d84a10a760b3c1a0825f08fa024c154809c852f1b2c37486ef0dea23cc148c64111761a2410cc8230cb507d63bc865a82df1e5c2af84b1035e00a40734129922a2462063c05710e5011e0608009008e07d432d826f01820024023865b0252031c0fa816f0ef219020b7c0090cb611bc0b784b701562064357416f80121a72094c047018200240fa85530de90306060868f018e07d4481864d053a1f52060c64d008e1b2c34780c703ea030410c821b0016209c0c885628183031c3478129018211bc23287450d422064294856b08f61faa094c90308b21b2208dc29d1091031e0608047052e0be2060c16f008f011c03c83590dd901e6482847f03ea01e43ff873f120501e6023847f00f2202c0fa87790ca901e602381f508aa1d1c110804703ea222c22a847f08de113c25881d502ee06c406088190fd9011e48283e703ea115401283f307ea0f9c2fa83590dce11fc0fa86c30e7e1ffc063880b008e231c2b784c3099a137c2b284f502be10dc40d8161111e01e423582dd05a5031e0fa83e7069e1152023c1f507ce11541a781f507ce1b0c22a873f0ffe11fc1ac86e70bea16841f983f5101607541cd856b0ade0f2426183bb05de0b4c17382e909720a4402386fd0f0213c40ff802503a6031c000811b02510bbe17785ee8777107c1dc83bb02c212e21cdc3e706b21b9c0ea888b0e0221ac1d487b30fd90d660fa8553100d0d3e0d08652866b117c45342d38d720f9c35b41f585a61a5c19a800905a61a541f381f4866b0b4c34742f990fa1b82169c2d306fe222c0b7c16f0ddd0b4e1bf888b05a60a5c37442d386fe222c1f286e1052f00242cb41f58dde21f4370837f0d39040e0d08102838f22cc36f41ad8cfe20dc30d85530fc20e2c31b86cd08b61b6c44581c70db1062e1f385e281831b8c368832703160304376418b90461a0c2a982f7093e0d9c229845f034e0b3c0cc861f04921cb2060c6e30da20c9c00486ef0a0613542b5847b0792062c0c180cb066a187c0d3873701821b6a0c5c33d066e032c1b388350c3d05be00486c4827b16e43d287a681cf09741c584f2817702141a7861a81571bd434486d70dde0d3c31240098926002422980ab044222e41c585c48157118405580091172124c38d838b0d2502ae00488b9071619d400488b9071a0e2c308800911720e2c249829b01561a5c05d84590d3502ee05b88af0c5902de1d682f88157002445c838b0d290026249848f07c60fdc05583050eca22e42298367035a002423084650876105420981990616116443280e7016e14dc0cc40b78e9602ec01e80b702de1122073c4930156116446140bb807e0ab418c8297059d02de322865508ee182a004c0ab0926114c0d688b90eca0fdc247839b05c2101c004865881570fdc247849308ca116424688b905a602ac208840f072610b4219843500160c6419080a7078207d43af80e7017602dc09e82ad0d1502ae169849308a622e4247848d08c20fdc1cd8417035e062c05542d38926114c45c848f091a0fdc204841508260d641c082d300161d7c05381b0897f05dc49543f78926) (q (ReplayFast.packedGroup 6 0x11c05586270ba61314295413d8012154c1cb838b06ce02ac170845f08b6066402386550ca6193c1d5826281db051c16940eb81d61b2425487590d3503ae364881f01da03ac32c81570342158c34d40ed86ea03ae376818b0daa04fc37a85ab0dbe071c192836903ee188c2dc813d0aee03b4075853911ae0cbc1a241f78d3620dc32c4157831604fc37a82b908d2055a0c5c69b027e062c32c838b027e1b242af81a703ea113a0c5c38b0e7e0b5c177834282af011c47e413f80121b2208bc267057609e2081c37b081204fc4254001876a1ac41ed80010d720ecc09c868c8003106c3588001060a040a000c00101560f6c33141038002066405583db0c2a0eec3598679124600d435b845b0d7a0724057c3b709b5000623486b1000218c405783050cf102be000863107761acc35b845f123a1af435880ab07b6185408186b508761ae4023844d0fa615241ee80368003117c1dd891d0d6e1af435883db0c2a1acc00086b9015e0d5c298856d022e1c0433c411787761acc22f86bd07b6185435880010d7202bc1ab852b0e2602ac21d86b50b62192c07481a505b502be1ed861507761acc1b5843b0d6900061dd86b308be1af40db80ab07b618542c9844d07ce174c057852b0a6214b429e856d0a921c340c582f10fd2108c410828b03ba055c151822b09da07dc08b80010505040e1ed861507761acc081864a878b0fcc16943bb87760f1433c84ad0d610f760d0864a878b0f141da80aa878b0eec35884a90d720f7435a83ed078a12020fac4a9047607d21e2c3bb078a0f6c30a86b109521ae41ee864b0d6a0fb41b6815f0d7a15e42a684230d6e0f7c0bb84690cc50f7e31881a10abe1a321eec69f06e60a1434643db8d1a20dc32543c58776127c35843bb8f2e1a321dac0090d610ece35888230c950ebe255834a848b0dc412243a783de236a131c60b04c61912071c1a101c61e0a1cdc4a90ec90c06149862a82930e3c18083db02910e461f6829286ff0134168437980ae014c4804187830e0b521b7c37906de15ca1bcc61f06d61b6a1bac7370cb103c6078891a869b1f4442e4115870e0d32089c113022a0d12027c047009d0d662818470809f013c372434f876a0ecc115434382de09c2016c02d06850cae016832a868b00b437f4337805a1272125c02d04950c86016870483a700b40e94083805a020a0a0c02d02810bfe016855a85bf00b426842d3805a1bf2147c02d096909be01684ba806700b4019424f805a1322115c02d098d088615682df05a1026637d832080f701ac03d8098837b05ac1be848282b705a43874149869a037c17f413f86f60522084c3950f71041e055872501e71d4c391402d8bfa00b42e685e1106e175202ec2bd0a820c6202dc2bd0015010e2cf83c507ae07ba020c19f051d00c624d820f01e61142016c02d0bf900be0f5885a805b17a40048605020e18040ad8041005e010c01680310b3a0b842fc83ed06da016c02e813e820f01040178043005a00c40ad859d020211bc08385f9021217442f085e90012181410c8085004e17b2084c5e1020e17e40de85ed071601040178043005a00c40ad859d06da042405f82210aa2130c2ea855f034a17740ea88ea844317e402d805d0f6a10aa084c1070bf201040178043005a00c40ad859d06da016c02e810909ce13a419b854b0bb210a42348046837b01040178043005a00c40ad859d06da016c02e80cb076e1d440de842a820f041c2ee88750ba9041e11085d1020e23540fe87450ba9041e11085d10a22041c1b387790ba9041e27485d100b6041c074834e844301040178043005a00c40ad859d020205dc0ea88eb0a2213a4110859906d616ea110c1d511d6143c2b3822102021db42f082e50272203c3504203849e0b3a0adc5fd040600bc0188041008600b4137859902b602fc169836f045617e2169c02f008600c4020802d0972016c02e810909ce13a4296854b100a180417085f9008e0eac212426f84de178214ac4d701c909be40c85e4845710ec2f4408d811a01a20adc5fd005e010c0188041005a080c25c826f0c020b842fc822b07520eac0ad85ec8457080c137860105c2011c2fc822b0ba20a542a985e8852b00bc0218031008200b410184b900b601741b38373084a0a542cc426f8456174413785e8852b06f42e9426f805e010c0188041005a080c25c826f052a177402d805d087617e402384270a9611ec2e987cd0bd90a560ea84cb11d509be0218041006200b41d4815b075d08ae2fe822b035611541bf85e08457080c49285f90456154426185dd068a23aa115c02f008600c4020802d0972106c023805b00ba109c1ee83a907560d9c1a585ec840709bc11582030bfa1cf42f4426f8bfa17a4115843b0bf20a541b785ed0bc2009c1374295887617e42ee845b0c020d6447581c906e908ae22d86010ba2016c16985dd03aa08ac287822706e909161e18815080a119c1d38295048a1fc21acc20300b6144428984e90a9a041c2be83dc868b070c3cc85d4840717f41bc85f9005e00c40208043005a0d142cc836702020d642dd84e90a96080c22d860086eb11a42ec420380b6017410143598bfa0de42fc802f00620104021802d068a16641b3805b00ba0d64074810709d2152c22d82030c010d662fe834f8e3217521a2c3750bc10d0e1a182e905ce) (ReplayFast.packedGroup 6 0x7dc23480c10e8a07f424385750d8600dc34840678156208c04280c30e6e10ec033867d00e21864368806b034220741498469009d01ae33e80710c6a1c042b2872908d21b443ce86ce80cf071c411846f08761cdc055881906e6043c3bc8469008e0acc07e80fb03221f3c12b806705a20b9403586830a4618ea035c7e70d29019e03380e900d6038c1a540e9823e07ec0e040e38aba23340e040c3904602ac05a80c311de0a6c05d809501c6203431d860908d21ea418040e3838e23bc14d88230176025405581a108d2011c07182ad0ab2036c0c4818707521c6430880e910ae0a4c47d40e3807a038a061c823016a021423780ab0c6a19f4366839b0ef21b441b380c30c3201c41c840c38c6a0e6c0834085838e208c237833308d2140c10180b50f76030c0d3800708aa1c941b382070109030e23481c70406208c05a80c3073604e431640c3838e11a410180ab06de030a101c3330a06208c05587370876011c10180c3808e0ccc2818481018615dc2ba82e508f6159c16784730492070c19f87f284070ccc05583670b6e1de424082030aea234431d42078e520d02101c4810aea15e42b3854d0e0223720e3c46908ca080c22f86a1038e18bc103820984321a2a0e3c20301561a84353861304121aa43ce857708f6174c0e386a2841312a43ac868a840f10ec025c1a10095080e22f82030b5e1a82101c8ef0406002439b83d2840723bc3ef81a7042e12c413a83d283ef0d9c22741f5833219ba0dcc0ab0de506c6140827d0641012e0cb804b02a1061e0f2825f030e0d42000c0010d75040e16284970205062e02681b48307080c1bf40a3885e10c425783d70b8607bc17e80a9046e0c7c0aa80a3056a002a0a0c2c5070e10f2092c2070411017e0b581a90465005602882f5025212bc0928319002a08b402f812384a60dfa00ac05102d608cc1058015118104061c7828481ab1014220407380e6196c004864c80e701cc006864c80e71934039865101aa11bc44d84a90eb2191a06ac6490476191a039c0730c8e09dc32640738f1a1934323800d0c92002432d86450caa035430585850ac606c4013864f028201ca06ac64d01a300340c1843b0caa137431383810e7e1914068864f0e06159439480090cb6120402384690b5903460c18381001a192439f84dd0c4e002432d864501aa0ea438085650e5215ac1e4881903aa10ec32a810101e20f343e182d309c603441568481079e011a068c33302fa15640b9812301a1060e326800d0012001c237889d05de038405a862682bb1db43aa81d50305051641e890900150096012800c82870e1c12e82c5027e09ec06f8028827f0ab44074129833a1c8205bc86f0e1d02d623780090156009405a80b7059219d405dc8ef001207d43cb40b7816a009425485a3027219d205ac645004b009400480ab0252025e0ff822700f315d42424025804a140c38085650e5201e40038085801222fc055407980f2002405580250a061c042b5847b02ee025c09c8331010a23b204bc6910596184203cc0090156009428187010ad61b3403c80bb0c361b6c11881390f1501e6012817700f212a42d1814280f3002405585030e0215943948079090100960c580b5004a0e3404b80d4804b02d4477829b0caa002405580b5020223bc3f780251176159439488f4816b0a6c0ea8009015605dc05b80b5033211ac1dd846900f206e40fb85a10c3a057c1b6815d05f60ee424085750af215ec2b385090a9a130c09f842908420ba4100826f0972137c151814483ef1eac45d41b983160024055829b016a066423481b9101e1a5a0dcc00901560a6c03c81d505ca0d7a05bc0b703160a6c00480ab0db6186c0af81f7033206e417284690eda01e436c856d075a153427b842706ce025440e82b704ba20e413d41b9801202ac0c5829b0db6186c0fb819908d206e20fbc227110506e630d86db00f21b641d684f7101e025205bc65100120a6c05580b50332195430580b7123d062e0dc818a838f09c4345418b801211bc1e9818b08de00241e981390d1506e63458009053609c44778648831712a41c988e108ad05760ae882882af00f447f414389520f0209fc2f1118d04f60cc80b50155030e02387ab06b101c62348502802f1df433d400d81d600340618113002e04f400480ab093e18b422d8695027e1a4c32388e506ce01c209fc49f08b6002434a80ab033207fc2698611006a1a441b988e50c8d04f600680eb05c21a5a00bc11301d6005c0cc800901560b842a9838d0169005e061811301d600343488199001202ac170845b008e005c3dd81710b7a146a00bc009015605c40ff849f05c21f1405a8017064e22da089c45f01d5030e006864701d60034250867480370e8c1d2827f0502044a006c0eb0aa60e5c00480ab05c2006c3f0800d027a1822006c0eb003612843f08553072e0e2c24f831d001202ac17080c30da21b6c341863b08be066400685430752050a061c2e108b6006c3f08553072e0024055833509421f842a9838b001202ac170813f07ce0e7c15586350c5607fc061413f801202ac2a9839705c204f622f80b50331006e2a9839707160c74170813d0036116c0238651027e117c0cc87bd0caa194c47b86270c9e182c16581b9050d04fe170865508b6194c2a98397027a182c2a9838b0c9e0b84004801b08b6))) (q (q (ReplayFast.packedGroup 6 0x11c01b814101ca01641b880db0116061c07b8409062202ac0df803f0126029428a807a81270154121835b0126069c0cc815d013e066a03dc1c700f503de1b880db00a601542c5816d08820b140f040db881a162c383800b057a22d422040d181ca0ac402c4093842a066a045c0e500b20ea43fa83a9008e00dc0a080e500b2061c188813706e2045402a82430126091c12a824103c200fc37c83630812022c15381e5034e06640ae4093826e0c4408a80f706e203fc12d8093007e0fe406d87c101a103fe02a80ff03f2173c0838185032904561b8840d0b160d74383836510e609a43e340f786e204540df81c70fea04dc049803f0a2e171c1bc83f901ee05b4005840d057a1102072c1870282011c1d484a308fa02ac072803b80760012072c047075202ac01b8141030e128c23e820308be11640dc80c103ea07fc0e181bb06e21c9c08a80e5062106ee04a81710176022427081ba8407015c15e840b088610f4099837d02d907ee17b80aa83ef05ec05541878156061c02341e1862221cc1ae4141808e02ac0c38047095e05043b980ac83ab224415782a0830f0bdc0ea40e5830e21cc09b86f901c90756023805902f704540564141808e00dc1d4814100b2022422c845f03ea009403984af03aa082c0a781ab0186029c3a4809502e207b406584f902f6070c42280aa83ab117c0fa84af057a230415a816b016e030c473847d012a070c0f680cb0f61056e25782c5070e096c223815b074d05060ea80370752011c25781f703c205040058165088e0b1405641f7857a0ad421e4141895e0c34493814083c312bc163814d014e1cec297882f052a0d2a0eac387015905060a080ac8377141c2bb81bb074212220e9c53f0f910346068892083a3213c01b41c784ae0d220e0c18903e906d623281f4836712940f04143817602d41d58072827f02ec1d680b4822b050c09f83d50229053e0d1816b029e172411c41af82e223a20d6c36d072106ae16c8312834f0b6423641a585b20c0a040c2d905110006040800080fb01f400041a185e600020ccc3090001062e1768000831311ac000418780260eba08dc83f04d900560d48014807700ec0d640198032092a08bc37b022d02461c1811a804300840484043894e010a0c0c383053905f6204879a82df10342c5415d85c60002001c003102104f6001818a8273000c486411f80060caa044c0030111044e0018250821f000c3fb405980060162083c0030425041600188ca81fb000c43440f38006214a076c003061d03ae001887881d3000c2eb401d80060072073c0030b1d038600181b281a3000c0da40c380061882060c0030d0902ee00186e4816b000c37540af80061bc2056c0030d3102ae00186aa812b000c31e408580061b72039c0030da501c6001839880d7000c1ce406780061bda025c46903e9011e00186c6806f000c32b40278006221437240238812162a00bc0ad08f9000e00180170d1e208c0394017800600dc00b82770b82158c24a81af0356126200bc00305ae005c0d28072802f000c2af830708a61cc425688d8801b118c000400988ce0002003c4590371000e0138071000e003401b81990006001c33d800d0c2e005c36280230052002407386a0804700dc0cc86330d7e008c17c4017808e15dc00b857f0011005e00380370332005c0554047800e0b840758037033219ec0e48027079219340d085df02fa18ca013c007004e011c36282e10fae1a3a023c007004e02ac01b81990cf607fc242800d008e001c286867b0c2e00dc0cc80270156057c35f81ff0aee15ec27483c90986158432682230c66070c3cc80bf0ec60412023c0270156001c01b81990cf607fc0068617008e1b14242815f0af6130c1144047870a1152013c007004e158c3474027800e009c2af868e804f001c360867b001a185c35f836b08b203ac229849108c21b1401b81990d86011c423402588ba0002006c00705ba001c32640098d1e001e013804b004a18bc26e800d08de002400380e107a5009602580270cee009439b80d0809700340138037033219dc025862f0012025c055404b801a009c004846f00962494104404b804e012c0394027804e019c1cd807280cf0034013843b016a12a43ac862c804f003423780090156009c03380e109ba03ca033c02700d6019c39b807280d7009c4778072804f01ac01386110d2e00240558037033200340e481ff02be0602035c675004f009c01b8199001a11bc00480ab00d6158c16481ff090a003423780090156009c0358563059200dc0cc81c903fe15ec261822480d701ac038c1a100e501ae013800d001202ac01b81990a8a22a409e86090c5618d40ff80ae80cf00342378009016a1c92013c00d004e206405a80bb0c4d00de039846b08ca044c3fe807100ce00dc234850308de02142ba85670d1e01ac0d087d6810b02ac24281fd0a0602ac3a2806b0aca1ca4404848080e311a42378067015600dc0e3807102de12c42a380950d8a19ec36186c10c2e0eb41c8407180ce071c3478385050900de03381c7006e206434740378ffa11a400080ab00ce01c401b806b0aca13d4394856b079211ec39b81b7090218cc2ca86bf0c2e19ec36180cb07fa0c9c1ff815d067a147c076808305ce08fc0e9406b88e618cc0ea867a806f019c23780ab034207442b184390962) (ReplayFast.packedGroup 6 0x125c107814f081e00c2007c00f03720254039805f00220304082809703ea00dc00b80c308d20004380856b07921e8a00bc05f002204142a780010a0a2262008c04701560744005c4af0015003e01b8047000e01cc04280ad06d6030c1b381b9012a017c00781f500420304008800100061eac3804011812a06e4061804b001f017c1138575012e030400783e30901001e0dc80070022017c04a80c1016a01cc1db801b020a018406287030aca1ca42b6854d007213bc00b81f50f3a01ea00bc3cd03fe0f2c20e8118802300dc02f8073012a06e400380c1012e07d400b80c30022019200bc00700be01cc04a81b90182041404b81f5002e153c00080bb01121c0403081790ada1594062857509fa13d40c48481028e0ff4049808e802f06e40038016803b235c169401780be0254060809703ea11a4042805f012a01cc05d81790aea1f8a003c1b9012a01cc02f8017017605e42ba80070f3a02d2003c095097a011c039805f017605e42ba80010036022400e8481028e000c1fe800703a2030c065835700c2200c29581dd02e613d40d88082803b011c04a807300be02ec0bc85750002007400381c0803b02ec3f18084802f11a402f8073012a06e400b80b5097a07d40b888a1044e15ac2ba874d090a138419482fe802f011c04a80ab095e020402e800703ea005c005c00b0159005e20284af02d60df41548445002e04ba003c09500be073c44c8037003a001a02ec05f00ba030c03c804a810301cc04a80850102012c02f832502e20bac0e6408180e6021402f83bf077a00242348325012a017c25e81f5010205c42df82e90f8a100416f4079844e007403c4081812a017c0fa80ed02e20baa03dc4690175001600281a680b3001402c4075800a03f2035c00501e5017e00280ae80b71f8c2b88575016222f202bc37d081208440b5844501ea016a005c37b058a002c02b82ad027604d4222840d014e026202ec37d0752140c202878680af12bc1bd800b058a204c1564017857a02a400b400b86f62254014840d022e1f740b2800a80a30d5408f404388c2007e044801e80730f3416980570ec22082017c1d10185008625782050b3e003c0b581a30f1e0084064805d02a500960b881b48037076c0668060800f001c061401783be0292008c4690001001e257816b034603240b74005800a00e40234005806e010c012801108b2117c0fa800508b606e402780070272022405d800100e612f401780bf067214ac29e801a8023011c0218017006e00440028127000e00bc0ce890a802f00140f582f7108a049c03d401185fa001400380170f120674094820b002202dc20581508087116c04a80730112117c0fa80070186032c0b8844b0a0205fa00fc1ed0369005e002819d005e07ac2528007032608cc0b4801e800f0284003801708b2028a00bc043000a028400383d107121d6c3e084a508b605ac29f802501b2005c16081ef0102116423e80d10292069403a82470119010e00280a1000e0f441c4875b094a05ac29f81a3041608cc3c881ee802f116400b40078086001a00bc005094a07ac0d4873900be08bc22f809b0b8601ac002816b094a0e5416081ef002d010e0558037000a028422f81f508b602240d1884f0086014404a817101bd0146002816b094a07ac02883d7002d037e050800508b6000c22f81f502d6129430380ad054a0e5416040a18156028406dc1010159028622d80ab01b6019c023845f03ea037c050809481bf02ec05a83f10109036e0e8800481b3001425283d103a5028e00284a50712116c1e88261037a028a068c00502d60e5425282c103de042421f847d124e055444b40a3800a05ac25280a3087e1d6c0aa82c303de23241d34043800a010c05d40c9814e083411c40a5824a08da050c2f7000a07ac0d480ad113e0cea04fc001096602ea04ec3270762032419c4005800a02aa049c281023d02460c08792811f020c1fe83a2800b1164002845f03ea03040dc809502e207140ff877b0129022e162809d0646023c168403b82720244033400588b6001417b8046800b011c01b80c1007600140f881f3029602b2002c0b5017611640dc800500e602b40c1845f03ea07fc01a80c301a6228a03fc123007d00ee02384a3007621141ec807b87ae0882036c0ef032d010e0568085073e00040fd80430b8602a43a740438086030c25188e708fa06cc0ad8095038607d429a80728057042c0868395005501ae252822d1102087c23e82991099015e1fa83c480ab0db40614053808e148440782e5037202ec05a87e7015d00060238001028604fc05780398156001629080ac8003011c0fb83a9008e00dc0a081870002016401c800508b206e4251847d0386030422f81f503fe06ea002c2bd00ae128c23e845908be00140f8821d0e82055c0b6806b11820754221403980020ea4023814100b2128c0c3847d0072116420c80ad058a110c21e8133072a05b201cc0530156011c02c8459004a06ac03680ac80030504072805901a201ec06f837102620ea4023803701b6061c000805506e20c44120826b058a040c04984408003039402c80d100f6036406f8371025600e41d48047006e050406d8055030e0d742048311048602ac02a81c701160004034815d027a069c08381948003000403f81a681170664050814d01c6069a03dc0d10752)) (q (ReplayFast.packedGroup 6 0x2b2006c0ad000a002c00980010012017c25e8073001a15ac23d85a50ade130c2b6854d002a03041f583e9006e0244061809d02be16341698161051a093a006c0090006004425e805f001a004c00a80c107d60fa403985db10d60ba40eb800e8033024401b4015806e00bc002400d801a001601b80ab0016012c00580150182001401c80110006017c25e8013001201cc0dc804f018604e40af88f9006a179c2a4820103ae07641e383370bc500160c48004802b00ec002c011000a02ac000805f000600440fa81b9009e005438e80c0802b02b402c80468027004405d400180020046056800b002e118423480ab015a002402f81f5037201cc00880c103fe205c2d44011806e002c001801100d2011c490802900d601740264011806e00e4005c037015a002402f80150022002c06080850082030c02a815f0032118404f85490ace119400940198006017c230813e802b02ac0048047010a06e4008800b0182040406181ad0006017c12e813f012e023c0a54011802202b2009c82b03e9004600180110186002c0148071010a01cc192806700ea06d402f8009076e03042d480990ada09242a6890f04f50046055805f0012011c0188061010a01cc19283b7001603040478025029600841728081010601fc23885f1038607d4026856b02ea056411e853900a1002e01b802f015a00dc001804700ea02ac034806d012a00f40a54009816a000e055800300120dc440c800b008e0044204817d092e0d7402b8036802300dc008800900060dc40228047055a002c0df803f004e206416a82570b8e03ec1fc811507860d1c03e8004802300240018371008a011c156800b037e00fc013881900260b5412b801100de03c407040138006002440c818900a5002e0018009037e0dc40138079012600da004c037001200bc00180470046006a004c037015a017c02381b900e6000c1bd8039058a007c014811704f602ec02182e5055a0b34301808d01121e7a001c0ab008e05ec055803700be01cc001800d0026030404284610176000423281f50392002c23c856b0ada15942b7847b0a7213f4148829f0012030c1b581110b4a0fec169801900ee021a004c003008e125c00482ad05ea018c0b3807b0b0e02b2005c2e5015a000c02384970026022a004c015008d000e055800302f6011a001c05f097a06e400e8009036e004c060808500e60c9423480bb0002000c03287e30b960ba417385770aea11ec2b383c70b2200b41d283a30066139427880b30502146402d824d06d6002c19e401d8312002602f84bd002603040428073064a06e40fa81ff0056030c1b585270092002424285fb09d615dc1de82e90a72093c00e409980be22b4415402b8156017c0238013018207d40dc84eb006e0b9400ac061005602b2004c013018207d4004805f03720004001871c802702ac0238015006e00a40348013015900560238015006d019602f81b90176000c301402780ca009a01dc0690b01001e01d8006812f14940034095869a001a049c7bf000d01060208006809b0134003408f8aaa001a046c18f000d02262c180068107078c0034081913e001a03fc48b000d01f643f800680f720cc003407983d2001a037c777000d01b62da800680d715a40034069833a001a032c06f000d002e00580ce80c703740034061833e001a02ec0070b6a00940a582f503ce2174132859b062a0c5c031402b800e060c2aa80ef01a6052c0b3802a802b00540034013800e04a400982ad05ea079c11a885d0f7e082c06b82cd031a0132009c007095e1dcc01280130b660afc0f488610f7d0166003818b004a0b3c168825910c1015e20480230a16046c10d81910289014e003805306e201140df803f00de068416a8257002203ec41680f9024202f2029c371008a101412287f9102a047405c80c706c10116095800680870b141bd802501f61eb43af831b029a14ba00fc007058a0dec1398045003e03ec012804d07f20ab4097818f01a900e639980068063001c0cf806c801f0a3c007402f8ed6001a013c1cb000d00960c180068043001c06e80d3055a01fa005c177000f02ac003804b0049001e01780c1001602d404a805f00e61c0c2b28007008606e2003c00b006e044c23f80070062009c0058020806300941bb84fb07c600c414b81f4806300bc060809500be089c3b7400788fe002c05a800701ce00dc01780c1001602d404a805f00e61c0c2b28729004a0d4c074819b03fa1212013c05f005e002c0278026804b00e40188085012a002c05d802508ca01ac19682ea80731184018402f8156014c02580390016014c02f846503ea118405d80b5012a01cc096802e80a700e42328085012a017c0fa81cf00a602ec19681ae80a7118401cc0ab007200c4025c819015900e600580b5000e043c0e880318156002c03a803100a602b2018c469001601d406d80ea804311a4075401f881a210200bc8190155004603e8068801702ac023817b0015003e1a783e10455002e023800f0016004400b801b820602b200bc023006d004602f809500e6003c02384610112016404280170186002c08280ad08c2016424b805f072a0b140b1830b06320b9400f856508f1002e0078047092e02ac008808500ae002a008c00f08c20164044809500e6005c00880c2802f0094065836b100500460078047006e) (ReplayFast.packedGroup 1 0x56800b002e02b40018005000e001423280010012017c002800b001a07d400a80c10e5e00640614007800e00da006c003000a002c00681390032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477428 : (runProg 6 (evenMask 217) (s2477428,get4 s2477428 0) p2477428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  intro h11 h12 h43 h44 h58 h64 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u10 := (R u44 (R u12 (R u11 Z531 11) 12) 44)
  have u16 := (R u44 (R u12 (R u11 Z534 11) 12) 44)
  have u4 := (R u44 (R u12 (R u11 Z536 11) 12) 44)
  have u28 := (R u44 (R u12 (R u11 Z537 11) 12) 44)
  have u107 := (R u43 Z2170 43)
  have u41 := (R u44 (R u43 (R u11 Z2174 11) 43) 44)
  have u47 := (R u44 (R u43 (R u11 Z2177 11) 43) 44)
  have u35 := (R u44 (R u43 (R u11 Z2179 11) 43) 44)
  have u59 := (R u44 (R u43 (R u11 Z2180 11) 43) 44)
  have u108 := (R u44 Z2223 44)
  have u42 := (R u44 (R u43 (R u12 Z2227 12) 43) 44)
  have u48 := (R u44 (R u43 (R u12 Z2230 12) 43) 44)
  have u36 := (R u44 (R u43 (R u12 Z2232 12) 43) 44)
  have u60 := (R u44 (R u43 (R u12 Z2233 12) 43) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2477428 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1543,Z2823,Z4011⟩,⟨Z619,Z1869,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4097⟩,⟨Z951,Z2374,Z3570,Z951⟩,⟨(R (R Z1294 u10 10) u58 58),Z2682,Z3907,(R (R Z1294 u10 10) u58 58)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1587,(R Z2880 u64 64),(R Z4045 u60 60)⟩,⟨(R u71 Z727 71),Z1952,Z3303,(R (R Z4115 u42 42) u48 48)⟩,⟨(R Z1054 u69 69),(R Z2486 u108 108),Z3696,(R Z1054 u69 69)⟩,⟨Z1405,Z2704,Z3929,Z1405⟩⟩,⟨⟨(R u7 Z286 7),(R u65 Z1670 65),Z2908,Z4062⟩,⟨Z847,Z2049,Z3335,(R Z4141 u48 48)⟩,⟨(R u7 Z1118 7),Z2579,Z3806,(R u7 Z1118 7)⟩,⟨(R Z1475 u89 89),Z2776,Z3966,(R Z1475 u89 89)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1741,(R u125 (R u121 Z3142 121) 125),(R Z4079 u42 42)⟩,⟨Z886,(R u125 Z2305 125),Z3458,Z4157⟩,⟨Z1184,(R Z2643 u113 113),Z3866,Z1184⟩,⟨Z1511,Z2804,(R Z3991 u36 36),Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1563,Z2837,Z4032⟩,⟨(R u70 Z664 70),(R Z1902 u69 69),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4101⟩,⟨(R (R Z977 u4 4) u28 28),Z2412,Z3596,(R (R Z977 u4 4) u28 28)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2686,Z3912,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z1612 u16 16) u28 28) u64 64),(R Z2884 u64 64),Z4049⟩,⟨Z781,(R u71 Z1993 71),Z3307,(R Z4119 u42 42)⟩,⟨Z1079,(R u57 Z2496 57),Z3756,Z1079⟩,⟨Z1412,Z2753,(R Z3934 u60 60),Z1412⟩⟩,⟨⟨(R u71 Z301 71),Z1693,(R u57 Z2927 57),(R (R Z4066 u27 27) u42 42)⟩,⟨Z858,Z2060,Z3373,(R Z4145 u48 48)⟩,⟨(R u71 Z1142 71),(R (R Z2588 u113 113) u122 122),Z3827,(R u71 Z1142 71)⟩,⟨Z1485,Z2783,Z3976,Z1485⟩⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z1784,(R u125 (R u121 Z3149 121) 125),Z4084⟩,⟨Z898,Z2339,Z3510,Z4161⟩,⟨Z1204,Z2648,Z3875,Z1204⟩,⟨Z1519,Z2809,(R Z3999 u48 48),Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1570,Z2841,(R Z4036 u36 36)⟩,⟨(R u70 Z674 70),(R u6 Z1923 6),Z3295,(R Z4106 u36 36)⟩,⟨Z1013,(R Z2433 u107 107),Z3616,Z1013⟩,⟨Z1353,Z2690,(R Z3918 u42 42),Z1353⟩⟩,⟨⟨(R u6 Z257 6),Z1625,Z2889,Z4054⟩,⟨(R u1 Z804 1),(R u71 Z2002 71),Z3314,(R Z4132 u48 48)⟩,⟨(R u70 Z1095 70),(R u57 Z2505 57),Z3780,(R u70 Z1095 70)⟩,⟨(R Z1422 u76 76),Z2760,Z3938,(R Z1422 u76 76)⟩⟩,⟨⟨(R u71 Z310 71),Z1722,(R (R Z3100 u122 122) u123 123),(R Z4071 u27 27)⟩,⟨Z868,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3380,Z4149⟩,⟨(R u71 Z1153 71),(R (R Z2592 u113 113) u122 122),Z3832,(R u71 Z1153 71)⟩,⟨Z1490,Z2790,Z3983,Z1490⟩⟩,⟨⟨(R Z468 u76 76),Z1837,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4088⟩,⟨Z928,Z2361,Z3524,(R Z4165 u60 60)⟩,⟨(R u57 Z1223 57),Z2674,Z3880,(R u57 Z1223 57)⟩,⟨Z1525,Z2813,Z4003,Z1525⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1578,Z2858,Z4041⟩,⟨Z682,(R u70 Z1946 70),Z3299,(R (R Z4110 u36 36) u60 60)⟩,⟨(R Z1027 u5 5),(R Z2482 u108 108),Z3641,(R Z1027 u5 5)⟩,⟨(R (R Z1373 u75 75) u123 123),Z2695,Z3925,(R (R Z1373 u75 75) u123 123)⟩⟩,⟨⟨(R u70 Z277 70),Z1638,Z2899,Z4058⟩,⟨(R u65 Z824 65),(R (R Z2033 u36 36) u48 48),Z3320,Z4136⟩,⟨(R u70 Z1102 70),(R Z2563 u58 58),Z3787,(R u70 Z1102 70)⟩,⟨Z1430,Z2767,Z3952,Z1430⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1730,(R u125 (R u121 Z3132 121) 125),(R Z4075 u27 27)⟩,⟨Z878,Z2276,Z3388,Z4153⟩,⟨Z1172,Z2627,Z3839,Z1172⟩,⟨Z1497,Z2794,Z3987,Z1497⟩⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),(R Z1850 u108 108),(R (R Z3183 u58 58) u61 61),Z4093⟩,⟨Z937,Z2368,Z3563,Z937⟩,⟨Z1274,Z2678,Z3884,Z1274⟩,⟨Z1531,Z2818,Z4007,Z1531⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z1549,Z2824,Z4012⟩,⟨(R u6 Z642 6),(R Z1874 u5 5),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4098⟩,⟨Z952,Z2377,Z3589,Z952⟩,⟨(R (R (R Z1295 u10 10) u28 28) u58 58),Z2683,Z3908,(R (R (R Z1295 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1609 u28 28) u64 64),(R Z2881 u64 64),Z4046⟩,⟨(R u71 Z732 71),(R u7 Z1962 7),Z3304,(R Z4116 u42 42)⟩,⟨Z1057,(R Z2487 u108 108),Z3733,Z1057⟩,⟨Z1406,(R Z2721 u61 61),Z3931,Z1406⟩⟩,⟨⟨(R u7 Z287 7),(R u65 Z1673 65),Z2909,(R Z4063 u27 27)⟩,⟨Z849,Z2051,Z3339,(R Z4142 u48 48)⟩,⟨(R u7 Z1122 7),Z2580,Z3816,(R u7 Z1122 7)⟩,⟨Z1481,Z2780,Z3968,Z1481⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1773,(R u125 (R u121 Z3143 121) 125),Z4081⟩,⟨Z889,(R Z2324 u105 105),Z3489,Z4158⟩,⟨Z1196,(R (R Z2644 u113 113) u123 123),Z3868,Z1196⟩,⟨Z1512,Z2806,(R Z3992 u36 36),Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1565,Z2838,(R Z4033 u27 27)⟩,⟨(R u70 Z667 70),(R u6 Z1914 6),Z3247,(R (R Z4102 u36 36) u42 42)⟩,⟨Z998,Z2416,Z3613,Z998⟩,⟨(R (R Z1318 u89 89) u122 122),Z2687,Z3913,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z1613 u16 16) u28 28) u64 64),(R Z2885 u64 64),Z4050⟩,⟨(R Z786 u76 76),(R u71 Z1994 71),Z3308,(R (R Z4120 u42 42) u60 60)⟩,⟨(R u70 Z1089 70),(R u57 Z2497 57),Z3775,(R u70 Z1089 70)⟩,⟨Z1414,Z2754,Z3935,Z1414⟩⟩,⟨⟨(R u71 Z303 71),Z1699,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z4068 u27 27)⟩,⟨Z860,Z2061,Z3375,(R Z4146 u48 48)⟩,⟨(R u71 Z1144 71),(R (R Z2589 u113 113) u122 122),Z3828,(R u71 Z1144 71)⟩,⟨Z1486,Z2784,Z3978,Z1486⟩⟩,⟨⟨Z454,(R Z1794 u107 107),(R u125 (R u121 Z3150 121) 125),Z4085⟩,⟨Z902,(R (R Z2351 u42 42) u48 48),Z3512,(R Z4162 u60 60)⟩,⟨Z1207,Z2651,Z3876,Z1207⟩,⟨Z1520,Z2810,(R Z4000 u48 48),Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1571,Z2849,(R Z4037 u42 42)⟩,⟨(R u70 Z676 70),(R u6 Z1925 6),Z3296,(R Z4107 u36 36)⟩,⟨Z1019,(R Z2434 u107 107),Z3617,Z1019⟩,⟨(R (R Z1370 u89 89) u123 123),Z2691,Z3921,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1635,Z2891,(R Z4055 u48 48)⟩,⟨(R u1 Z809 1),(R u71 Z2003 71),Z3317,Z4133⟩,⟨(R u70 Z1097 70),Z2541,Z3783,(R u70 Z1097 70)⟩,⟨(R Z1426 u76 76),Z2761,Z3946,(R Z1426 u76 76)⟩⟩,⟨⟨(R u71 Z311 71),Z1724,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4072 u27 27)⟩,⟨Z873,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3382,(R Z4150 u60 60)⟩,⟨(R u71 Z1155 71),Z2594,Z3833,(R u71 Z1155 71)⟩,⟨Z1492,Z2791,Z3984,Z1492⟩⟩,⟨⟨(R Z469 u76 76),(R Z1846 u108 108),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4089⟩,⟨Z929,Z2362,Z3531,(R Z4166 u60 60)⟩,⟨(R u57 Z1225 57),Z2675,Z3881,(R u57 Z1225 57)⟩,⟨Z1526,Z2814,Z4004,Z1526⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1579,Z2859,Z4042⟩,⟨(R u71 Z720 71),(R u70 Z1947 70),Z3300,(R Z4111 u36 36)⟩,⟨(R Z1030 u5 5),(R Z2483 u108 108),Z3661,(R Z1030 u5 5)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z2696,Z3926,(R (R (R Z1374 u75 75) u89 89) u123 123)⟩⟩,⟨⟨(R u70 Z278 70),Z1639,Z2901,Z4059⟩,⟨(R u65 Z830 65),Z2043,Z3321,(R Z4137 u60 60)⟩,⟨(R u70 Z1103 70),(R Z2565 u58 58),Z3789,(R u70 Z1103 70)⟩,⟨(R Z1450 u61 61),Z2768,(R Z3956 u36 36),(R Z1450 u61 61)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1731,(R u125 (R u121 Z3136 121) 125),(R Z4076 u27 27)⟩,⟨Z880,(R (R (R Z2297 u41 41) u47 47) u61 61),Z3441,Z4154⟩,⟨Z1174,Z2639,Z3841,Z1174⟩,⟨Z1499,Z2796,Z3988,Z1499⟩⟩,⟨⟨Z607,(R Z1851 u108 108),(R u125 Z3187 125),(R Z4094 u48 48)⟩,⟨Z939,Z2369,Z3564,Z939⟩,⟨(R (R Z1291 u28 28) u58 58),Z2679,Z3886,(R (R Z1291 u28 28) u58 58)⟩,⟨Z1533,Z2819,Z4008,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1561,Z2833,Z4013⟩,⟨(R u6 Z653 6),(R Z1900 u69 69),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R Z4099 u60 60)⟩,⟨(R Z973 u28 28),Z2379,Z3591,(R Z973 u28 28)⟩,⟨Z1306,Z2684,(R Z3909 u27 27),Z1306⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1610 u16 16) u28 28) u64 64),Z2882,Z4047⟩,⟨Z769,(R u7 Z1968 7),Z3305,(R Z4117 u42 42)⟩,⟨(R u6 Z1067 6),(R u57 Z2490 57),Z3735,(R u6 Z1067 6)⟩,⟨Z1408,(R Z2722 u61 61),Z3932,Z1408⟩⟩,⟨⟨(R u7 Z297 7),(R u65 Z1679 65),Z2910,(R Z4064 u27 27)⟩,⟨Z854,Z2054,Z3341,(R Z4143 u48 48)⟩,⟨(R u7 Z1127 7),Z2583,Z3823,(R u7 Z1127 7)⟩,⟨Z1482,Z2781,Z3972,Z1482⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1775,(R u125 (R u121 Z3144 121) 125),(R Z4082 u48 48)⟩,⟨Z892,Z2329,Z3495,(R Z4159 u60 60)⟩,⟨Z1198,(R (R Z2646 u113 113) u123 123),Z3873,Z1198⟩,⟨Z1513,Z2807,(R Z3993 u42 42),Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1566,Z2839,Z4034⟩,⟨(R u70 Z668 70),(R u6 Z1918 6),(R u125 Z3251 125),(R Z4104 u36 36)⟩,⟨Z999,Z2418,Z3614,Z999⟩,⟨(R (R Z1319 u89 89) u122 122),Z2688,(R Z3915 u36 36),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u6 Z255 6),Z1616,Z2886,(R Z4051 u36 36)⟩,⟨(R Z787 u76 76),(R u71 Z1997 71),Z3309,(R Z4121 u42 42)⟩,⟨(R u70 Z1091 70),(R u57 Z2499 57),Z3776,(R u70 Z1091 70)⟩,⟨Z1416,Z2755,Z3936,Z1416⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1715 u36 36) u42 42),Z3096,(R (R Z4069 u27 27) u48 48)⟩,⟨Z863,Z2161,Z3376,Z4147⟩,⟨(R u71 Z1146 71),(R Z2590 u113 113),Z3829,(R u71 Z1146 71)⟩,⟨Z1487,Z2785,Z3981,Z1487⟩⟩,⟨⟨Z457,(R Z1796 u107 107),(R u125 Z3155 125),Z4086⟩,⟨Z905,Z2356,Z3517,Z4163⟩,⟨Z1210,Z2654,Z3877,Z1210⟩,⟨Z1522,Z2811,Z4001,Z1522⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1572,Z2850,Z4039⟩,⟨(R u70 Z677 70),(R u70 Z1938 70),Z3297,(R Z4108 u36 36)⟩,⟨Z1022,Z2475,Z3619,Z1022⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z2692,(R Z3923 u48 48),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩⟩,⟨⟨(R u70 Z271 70),Z1636,Z2892,Z4056⟩,⟨(R u1 Z811 1),(R u71 Z2004 71),Z3318,Z4134⟩,⟨(R u70 Z1099 70),Z2557,Z3784,(R u70 Z1099 70)⟩,⟨(R Z1427 u76 76),Z2762,Z3948,(R Z1427 u76 76)⟩⟩,⟨⟨(R u71 Z312 71),Z1725,(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4073 u27 27)⟩,⟨Z875,(R (R Z2168 u105 105) u122 122),Z3384,Z4151⟩,⟨(R u71 Z1156 71),(R (R Z2615 u35 35) u59 59),Z3835,(R u71 Z1156 71)⟩,⟨Z1494,Z2792,(R Z3985 u27 27),Z1494⟩⟩,⟨⟨(R Z473 u76 76),(R Z1847 u108 108),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4090 u36 36)⟩,⟨Z931,Z2366,Z3534,Z4167⟩,⟨(R u57 Z1234 57),Z2676,Z3882,(R u57 Z1234 57)⟩,⟨Z1529,Z2815,Z4005,Z1529⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1584,Z2860,Z4043⟩,⟨(R u71 Z721 71),(R u70 Z1950 70),Z3301,(R Z4112 u36 36)⟩,⟨(R Z1051 u69 69),(R Z2484 u108 108),Z3689,(R Z1051 u69 69)⟩,⟨Z1402,Z2697,Z3927,Z1402⟩⟩,⟨⟨(R u70 Z279 70),Z1640,Z2906,(R Z4060 u60 60)⟩,⟨(R (R Z840 u89 89) u113 113),Z2045,Z3331,Z4138⟩,⟨Z1105,(R Z2566 u58 58),Z3801,Z1105⟩,⟨(R Z1451 u61 61),Z2770,(R Z3958 u42 42),(R Z1451 u61 61)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1733,(R u125 (R u121 Z3137 121) 125),Z4077⟩,⟨Z882,(R (R (R Z2299 u41 41) u47 47) u61 61),Z3443,(R Z4155 u60 60)⟩,⟨Z1178,(R (R Z2641 u113 113) u123 123),Z3854,Z1178⟩,⟨Z1500,Z2797,Z3989,Z1500⟩⟩,⟨⟨Z613,Z1860,(R Z3210 u122 122),Z4095⟩,⟨Z942,Z2371,Z3566,Z942⟩,⟨(R (R (R Z1292 u10 10) u28 28) u58 58),Z2680,Z3905,(R (R (R Z1292 u10 10) u28 28) u58 58)⟩,⟨Z1534,Z2820,(R Z4009 u60 60),Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1562,Z2834,Z4014⟩,⟨(R (R Z656 u10 10) u16 16),(R Z1901 u69 69),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4100⟩,⟨(R (R Z976 u4 4) u28 28),Z2380,Z3593,(R (R Z976 u4 4) u28 28)⟩,⟨Z1312,Z2685,(R Z3910 u27 27),Z1312⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1611 u16 16) u64 64),(R Z2883 u64 64),(R Z4048 u27 27)⟩,⟨Z775,(R u71 Z1991 71),Z3306,(R Z4118 u42 42)⟩,⟨(R u6 Z1074 6),(R u57 Z2493 57),Z3746,(R u6 Z1074 6)⟩,⟨Z1410,(R Z2749 u113 113),(R Z3933 u60 60),Z1410⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R Z1687 u105 105) u113 113),Z2911,(R (R Z4065 u27 27) u36 36)⟩,⟨Z856,Z2059,Z3372,(R (R Z4144 u48 48) u60 60)⟩,⟨(R u7 Z1130 7),Z2586,Z3826,(R u7 Z1130 7)⟩,⟨Z1483,Z2782,(R Z3974 u60 60),Z1483⟩⟩,⟨⟨(R u65 Z399 65),Z1778,(R u125 (R u121 Z3148 121) 125),Z4083⟩,⟨Z894,Z2337,Z3509,Z4160⟩,⟨Z1202,Z2647,Z3874,Z1202⟩,⟨Z1518,Z2808,(R Z3994 u42 42),Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1567,Z2840,Z4035⟩,⟨(R u70 Z670 70),(R u6 Z1920 6),(R Z3262 u123 123),(R (R Z4105 u36 36) u48 48)⟩,⟨Z1002,(R Z2430 u107 107),Z3615,Z1002⟩,⟨(R (R Z1320 u89 89) u122 122),Z2689,(R Z3916 u36 36),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u6 Z256 6),Z1619,Z2888,(R Z4052 u42 42)⟩,⟨(R u1 Z795 1),(R u71 Z2000 71),Z3310,(R Z4122 u42 42)⟩,⟨(R u70 Z1093 70),(R u57 Z2502 57),Z3778,(R u70 Z1093 70)⟩,⟨Z1419,Z2758,Z3937,Z1419⟩⟩,⟨⟨(R u71 Z309 71),Z1721,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4070 u27 27)⟩,⟨Z866,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3378,Z4148⟩,⟨(R u71 Z1148 71),(R (R Z2591 u113 113) u122 122),Z3830,(R u71 Z1148 71)⟩,⟨Z1488,Z2786,Z3982,Z1488⟩⟩,⟨⟨Z466,(R Z1798 u107 107),Z3158,(R Z4087 u60 60)⟩,⟨Z926,Z2358,Z3519,Z4164⟩,⟨Z1212,Z2660,Z3879,Z1212⟩,⟨Z1523,Z2812,Z4002,Z1523⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1573,Z2855,(R Z4040 u48 48)⟩,⟨(R u70 Z679 70),(R u70 Z1944 70),Z3298,(R Z4109 u36 36)⟩,⟨(R Z1025 u5 5),Z2476,Z3620,(R Z1025 u5 5)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z2693,(R Z3924 u48 48),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩⟩,⟨⟨(R u70 Z273 70),Z1637,Z2897,Z4057⟩,⟨(R u65 Z821 65),Z2011,Z3319,Z4135⟩,⟨(R u70 Z1100 70),(R Z2562 u58 58),Z3786,(R u70 Z1100 70)⟩,⟨Z1428,Z2764,(R Z3950 u27 27),Z1428⟩⟩,⟨⟨(R u71 Z313 71),Z1727,(R (R Z3103 u108 108) u123 123),(R (R Z4074 u27 27) u60 60)⟩,⟨Z876,(R (R Z2169 u108 108) u122 122),Z3386,Z4152⟩,⟨Z1170,(R Z2616 u59 59),Z3837,Z1170⟩,⟨Z1496,Z2793,(R Z3986 u27 27),Z1496⟩⟩,⟨⟨Z590,(R Z1849 u108 108),(R (R Z3182 u61 61) u64 64),(R Z4091 u42 42)⟩,⟨Z933,Z2367,Z3546,Z933⟩,⟨Z1269,Z2677,Z3883,Z1269⟩,⟨Z1530,Z2817,Z4006,Z1530⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1586,Z2863,Z4044⟩,⟨(R u71 Z726 71),(R u70 Z1951 70),Z3302,(R Z4114 u42 42)⟩,⟨(R Z1053 u69 69),Z2485,Z3690,(R Z1053 u69 69)⟩,⟨Z1403,Z2700,Z3928,Z1403⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u1 Z1647 1),Z2907,Z4061⟩,⟨Z845,Z2048,Z3333,(R Z4140 u48 48)⟩,⟨(R u7 Z1116 7),(R Z2567 u58 58),Z3803,(R u7 Z1116 7)⟩,⟨(R Z1453 u61 61),Z2771,(R Z3964 u48 48),(R Z1453 u61 61)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1736,(R u125 (R u121 Z3138 121) 125),(R Z4078 u36 36)⟩,⟨Z884,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3446,Z4156⟩,⟨Z1181,(R (R Z2642 u113 113) u123 123),Z3861,Z1181⟩,⟨Z1510,Z2803,Z3990,Z1510⟩⟩,⟨⟨Z618,Z1866,Z3211,Z4096⟩,⟨Z947,Z2372,Z3568,Z947⟩,⟨(R (R (R Z1293 u10 10) u28 28) u58 58),Z2681,Z3906,(R (R (R Z1293 u10 10) u28 28) u58 58)⟩,⟨Z1538,Z2821,(R Z4010 u60 60),Z1538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477428 ok2477428)
