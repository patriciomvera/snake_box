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
private def s2462743 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1794235) (lf 286725) (lf 286725)) (node (lf 11879686309) (lf 1490949) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 123710025212065)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 11363446580124630417428) (lf 15302008932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 62129454243941)) (node (node (lf 12819112095) (lf 3440955) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860085) (lf 136351925076026) (lf 68723570860085) (lf 68723570860085)) (lf 12544182333624451366932) (lf 68727060930667)) (node (node (lf 100616656707747) (lf 3391845) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691421873) (lf 138554572243056) (lf 106115691421873) (lf 106115691421873)) (lf 1810525) (lf 140203773452495))) (node (node (node (lf 303109) (lf 17114718431) (lf 303109) (lf 303109)) (node (lf 7449600047) (lf 15435874309) (lf 7449600047) (lf 7449600047)) (lf 119310502125765) (lf 6778806307)) (node (node (lf 954848892909928580) (lf 3522841) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104465954168998) (lf 105564391079976) (lf 104465954168998) (lf 104465954168998)) (lf 7449731143) (lf 66528037642313)) (node (node (lf 1008894837821505680) (lf 3342661) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 139100906021037) (lf 123158724870216) (lf 139100906021037) (lf 139100906021037)) (lf 12618104422856315781190) (lf 110016824881924623227781164)) (node (node (lf 26940786647049) (lf 3244397) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 105181121531399715726917660) (lf 111225344864161882050265136))) (node (node (node (lf 630801) (lf 8389599329) (lf 630801) (lf 630801)) (node (lf 62125695688745) (lf 12483354682) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719529) (lf 116560312827956) (lf 106115288719529) (lf 106115288719529)) (lf 62127843434569) (lf 132506789388457)) (node (node (lf 55528088969251) (lf 3440975) (lf 55528088969251) (lf 55528088969251)) (node (lf 69823350956091) (lf 139652204838996) (lf 69823350956091) (lf 69823350956091)) (lf 5973385289) (lf 9298240007368016167084)) (node (node (lf 128104984289445) (lf 3408249) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 9298167940976811344076) (lf 1085497268139327664))) (node (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497320592) (lf 12080783412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1053955576194228418) (lf 57731273252903)) (node (node (lf 4093878293) (lf 3440941) (lf 4093878293) (lf 4093878293)) (node (lf 34638576115755) (lf 15302312036) (lf 34638576115755) (lf 34638576115755)) (lf 8855378520966094717072) (lf 61030211084331)) (node (node (lf 125905692598437) (lf 3490135) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 126459138850916) (lf 140200551866527) (lf 140200551866527)) (lf 52233044189211) (lf 69826438324271)) (node (node (lf 837765199746654370) (lf 3408255) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 12913288357932669026382) (lf 13872496543862660726840)))) (node (node (node (node (lf 1335429) (lf 8389500989) (lf 1335429) (lf 1335429)) (node (lf 15906218149) (lf 12885426181) (lf 15906218149) (lf 15906218149)) (lf 927851487757353094) (lf 123709890961617)) (node (node (lf 10335977619) (lf 3326221) (lf 10335977619) (lf 10335977619)) (node (lf 103916265447573) (lf 15704662122) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 66528037642343)) (node (node (lf 14966841503) (lf 3195197) (lf 14966841503) (lf 14966841503)) (node (lf 35738221977629) (lf 116561118134336) (lf 35738221977629) (lf 35738221977629)) (lf 121510599237781) (lf 59930565189709)) (node (node (lf 127005875314855) (lf 3539301) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691323553) (lf 139654889193596) (lf 106115691323553) (lf 106115691323553)) (lf 53332555816989) (lf 8855513644349823500462))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 12819243183) (lf 16107044869) (lf 12819243183) (lf 12819243183)) (lf 128107668906183) (lf 7181459523)) (node (node (lf 466965) (lf 3277083) (lf 466965) (lf 466965)) (node (lf 4362543157) (lf 123156577386536) (lf 4362543157) (lf 4362543157)) (lf 14027448519) (lf 132506789404901)) (node (node (lf 6644080675) (lf 3408201) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472885) (lf 131954818023496) (lf 139101174472885) (lf 139101174472885)) (lf 8120901717) (lf 132507057873069)) (node (node (lf 89464347826474012186542088) (lf 3342703) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 139103322218715) (lf 132507192074449))) (node (node (node (lf 368669) (lf 8389402689) (lf 368669) (lf 368669)) (node (lf 91882494649641645491191824) (lf 14630838362) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3309863) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184565) (lf 126455917625396) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192777) (lf 136905372803273)) (node (node (lf 55528894308389) (lf 3244369) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691405495) (lf 128657491050586) (lf 106115691405495) (lf 106115691405495)) (lf 8120967257) (lf 1957999)) (node (node (lf 8560118009301034123428) (lf 3506553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 9298154428528259072156) (lf 811091))) (node (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 12483436602) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 108203214755541699262988326)) (node (node (lf 10805813403) (lf 3211569) (lf 10805813403) (lf 10805813403)) (node (lf 11584834534455804051482) (lf 16644489336) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704933443) (lf 61030076801067)) (node (node (lf 8412490009117514285188) (lf 3473755) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9371810785588751548590) (lf 138553766936676) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 52232909905995) (lf 132507192090855)) (node (node (lf 1417261) (lf 3178881) (lf 1417261) (lf 1417261)) (lf 8412670170696942895236) (lf 140202833862863) (lf 16711876792)))) (node (node (node (node (lf 1597575) (lf 16980484285) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 14227767301) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 1013431976714764496)) (node (node (lf 5704687637) (lf 3260687) (lf 5704687637) (lf 5704687637)) (node (lf 103366442524820) (lf 16644186232) (lf 103366442524820) (lf 103366442524820)) (lf 15906480325) (lf 66527500754985)) (node (node (lf 6509830173) (lf 3350935) (lf 6509830173) (lf 6509830173)) (node (lf 95509714830349899919622172) (lf 126456722931776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 990910679573102740) (lf 68727060930661)) (node (node (lf 6715398561535624495238) (lf 3457383) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115288670369) (lf 68725718605901) (lf 7584211053))) (node (node (node (lf 1630343) (lf 8523849793) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 16912449541) (lf 16040452267) (lf 16040452267)) (lf 128107668906181) (lf 59930162520133)) (node (node (lf 466953) (lf 3178785) (lf 466953) (lf 466953)) (node (lf 8120639541) (lf 131952670539816) (lf 8120639541) (lf 8120639541)) (lf 14966972619) (lf 136905372803303)) (node (node (lf 6644129827) (lf 3539273) (lf 6644129827) (lf 6644129827)) (node (lf 139100905971869) (lf 119860995244116) (lf 139100905971869) (lf 139100905971869)) (lf 794713) (lf 139104396091621)) (node (node (lf 101716168335525) (lf 3359091) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 121510733455517) (lf 132507057856689))) (node (node (node (lf 1679505) (lf 7584096321) (lf 1679505) (lf 1679505)) (node (lf 132503030849705) (lf 15704580202) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 127558718357668)) (node (node (lf 981886983952629915) (lf 3457321) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1116994424628740264) (lf 138550545711156) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 123709085573321) (lf 9150666052579048063176)) (node (node (lf 88255274414894044026257412) (lf 3424597) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691372719) (lf 139652607492186) (lf 106115691372719) (lf 106115691372719)) (lf 136903762026697) (lf 62129856929839)) (node (node (lf 8560118009301034107016) (lf 3375485) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 53332690034767) (lf 8523817079))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 33538661834789) (lf 13422960712) (lf 33538661834789) (lf 33538661834789)) (lf 7315497035) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3375413) (lf 10805813397) (lf 10805813397)) (node (lf 855787295844155546) (lf 109963645616186) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 13355938164705535279146)) (node (node (lf 1368103) (lf 3277149) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 136354877866086) (lf 1581121) (lf 1581121)) (lf 12765570287955625001034) (lf 140203907735783)) (node (node (lf 7315267629) (lf 139269) (lf 7315267629) (lf 7315267629)) (lf 4899528771) (lf 1144036915530023070) (lf 2072811)))) (node (node (node (node (lf 873787397950718084) (lf 8523735135) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154468903) (lf 15033171973) (lf 3154468903) (lf 3154468903)) (lf 99135754527523827993837576) (lf 1013430876934635680)) (node (node (lf 117108525670547) (lf 3408153) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 17046839422) (lf 105015777091751) (lf 105015777091751)) (lf 5436465227) (lf 62129454227497)) (node (node (lf 123705863954589) (lf 3391811) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740) (lf 68726792429645)) (node (node (lf 1384489) (lf 3391851) (lf 1384489) (lf 1384489)) (lf 869299194305052832) (lf 53332555767837) (lf 62129856716849))) (node (node (node (lf 756683911430455428) (lf 8523751521) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8781505959783715651750) (lf 1187975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560226109437932765320) (lf 13134568226422340206660)) (node (node (lf 50031738724379) (lf 3359011) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 12215287860) (lf 8120639529) (lf 8120639529)) (lf 16040845519) (lf 136904835915945)) (node (node (lf 11476983971) (lf 3342667) (lf 11476983971) (lf 11476983971)) (node (lf 9298023808194401632412) (lf 128657088397396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287332425) (lf 139104396091565)) (node (node (lf 128104984289447) (lf 3506547) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 139103322218701) (lf 1085498367919587504))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132504104607917) (lf 17046757502) (lf 132504104607917) (lf 132504104607917)) (lf 129206375243971) (lf 57731273482279)) (node (node (lf 4093878299) (lf 3195179) (lf 4093878299) (lf 4093878299)) (node (lf 34638710399019) (lf 13423263816) (lf 34638710399019) (lf 34638710399019)) (lf 132505178579145) (lf 9150666052579047833768)) (node (node (lf 99517413499043) (lf 3359063) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200686117023) (lf 131956428636256) (lf 140200686117023) (lf 140200686117023)) (lf 136354006204616) (lf 69826438324327)) (node (node (lf 58827831861283) (lf 3473789) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 6376087631) (lf 1040503))) (node (node (node (lf 270353) (lf 3178761) (lf 270353) (lf 270353)) (node (lf 33538661720085) (lf 14630920282) (lf 33538661720085) (lf 33538661720085)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3506485) (lf 14832345237) (lf 14832345237)) (node (lf 35738222026781) (lf 125356808634426) (lf 35738222026781) (lf 35738222026781)) (lf 46734814781461) (lf 15906726059)) (node (node (lf 1324083581899038754) (lf 3408225) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 4362575905) (lf 136355146301546) (lf 4362575905) (lf 4362575905)) (lf 12765570287405265141786) (lf 140203907735727)) (node (node (lf 11879686315) (lf 11274616837) (lf 11879686315) (lf 11879686315)) (lf 6912811079) (lf 6510223393) (lf 2089179))))) (node (node (node (node (node (lf 548869) (lf 1144052859522465978) (lf 548869) (lf 548869)) (node (lf 12685025453) (lf 1491077) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 11363464594523139899412) (lf 15435874321) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 66527500755045)) (node (node (lf 14966595743) (lf 3506491) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (lf 12544200348022960848916) (lf 62129722712141)) (node (node (lf 127004935774371) (lf 3424613) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691421857) (lf 139654083887216) (lf 106115691421857) (lf 106115691421857)) (lf 53332555817045) (lf 140203773452463))) (node (node (node (lf 565253) (lf 17114718399) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 15436128358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128106595147973) (lf 7181492323)) (node (node (lf 954862087049461892) (lf 3162395) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12752183462) (lf 109962437656616) (lf 12752183462) (lf 12752183462)) (lf 7449862223) (lf 66528037642281)) (node (node (lf 1335331) (lf 3227975) (lf 1335331) (lf 1335331)) (node (lf 139100906021021) (lf 125357748158536) (lf 139100906021021) (lf 139100906021021)) (lf 1777753) (lf 132507057873125)) (node (node (lf 89462576903014139050622984) (lf 3342701) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 105181121531399715324264476) (lf 132507192107241))) (node (node (node (lf 237573) (lf 8389599297) (lf 237573) (lf 237573)) (node (lf 35737416605737) (lf 12886007872) (lf 35737416605737) (lf 35737416605737)) (lf 58829979623499) (lf 130307766132933)) (node (node (lf 120407194837147) (lf 3162407) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184567) (lf 119858847760436) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783) (lf 136904835899593)) (node (node (lf 55528894275619) (lf 3539279) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705583) (lf 123159932829786) (lf 69823216705583) (lf 69823216705583)) (lf 8120901717) (lf 8855504637150434525356)) (node (node (lf 128105521160357) (lf 3424633) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 8265136760400524181660) (lf 974947))) (node (node (node (lf 1433745) (lf 3260675) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1490961) (lf 3959857203) (lf 3959857203)) (lf 1053962173398221003) (lf 108203214782563847118798918)) (node (node (lf 6241361941) (lf 3457325) (lf 6241361941) (lf 6241361941)) (node (lf 34638576050203) (lf 15436529766) (lf 34638576050203) (lf 34638576050203)) (lf 8855446076609906966672) (lf 59930565173323)) (node (node (lf 125906229469349) (lf 3359067) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551833775) (lf 128658162139236) (lf 140200551833775) (lf 140200551833775)) (lf 51133398278219) (lf 69826438291535)) (node (node (lf 1053937981860438178) (lf 3441023) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 123710025195727) (lf 136904835801273)))) (node (node (node (node (lf 1597573) (lf 8389369917) (lf 1597573) (lf 1597573)) (node (lf 15906349229) (lf 12885991488) (lf 15906349229) (lf 15906349229)) (lf 1035937878814244998) (lf 123709890961569)) (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 16107044881) (lf 101716973625493) (lf 101716973625493)) (lf 14832771277) (lf 62129454243913)) (node (node (lf 999903581619609754) (lf 3277117) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 68723839311925) (lf 119859653066816) (lf 68723839311925) (lf 68723839311925)) (lf 119311307415701) (lf 59930565189677)) (node (node (lf 127005338427555) (lf 3359079) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171377) (lf 51133398294605) (lf 9372026984762365821102))) (node (node (node (lf 1613957) (lf 8523849849) (lf 1613957) (lf 1613957)) (node (lf 16040468655) (lf 16107217008) (lf 16040468655) (lf 16040468655)) (lf 119310502125705) (lf 7181459491)) (node (node (lf 270345) (lf 3375389) (lf 270345) (lf 270345)) (node (lf 66524816023605) (lf 125355600674856) (lf 66524816023605) (lf 66524816023605)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 2886000675) (lf 3424585) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472877) (lf 136352864600136) (lf 139101174472877) (lf 139101174472877)) (lf 729173) (lf 139104127639781)) (node (node (lf 89464347826477860678582280) (lf 3408241) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644359235) (lf 123709890977949) (lf 132507192074417))) (node (node (node (lf 9887797121271134814212) (lf 8121098337) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 106114751783085) (lf 15033491552) (lf 106114751783085) (lf 106114751783085)) (lf 12175328513094859710530) (lf 129757943210180)) (node (node (lf 120407194820755) (lf 3375401) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614280873) (lf 128654940913716) (lf 136901614280873) (lf 136901614280873)) (lf 101553901350691461298487312) (lf 136905372803241)) (node (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691405487) (lf 131956025983066) (lf 106115691405487) (lf 106115691405487)) (lf 8120901705) (lf 62129856929895)) (node (node (lf 8560081976655523119240) (lf 3539321) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 9298167940976408625308) (lf 811059))) (node (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 33538930286643) (lf 12885426193) (lf 33538930286643) (lf 33538930286643)) (lf 5436448843) (lf 108203214782563847118569510)) (node (node (lf 10537361557) (lf 3244337) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455803985946) (lf 16912924796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 745555) (lf 58830516477995)) (node (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9371810785588751548574) (lf 139653278580836) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 52232909905947) (lf 140203907735787)) (node (node (lf 3020251173) (lf 3211649) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 140202833862815) (lf 136904768684216)))) (node (node (node (node (lf 1335443) (lf 139104127525053) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 14228168788) (lf 3288719399) (lf 3288719399)) (lf 40136939708425) (lf 1013431976714764448)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217803412) (lf 16912449553) (lf 101167217803412) (lf 101167217803412)) (lf 15906611405) (lf 57731273269289)) (node (node (lf 6510092321) (lf 3408193) (lf 6510092321) (lf 6510092321)) (node (lf 106115557187765) (lf 128655746220096) (lf 106115557187765) (lf 106115557187765)) (lf 120960776315028) (lf 62129722662989)) (node (node (lf 8486285992611741450374) (lf 3506535) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7121298999747529801888) (lf 68725718605853) (lf 62129856946257))) (node (node (node (lf 1122313) (lf 8523817073) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 16912523388) (lf 12819226791) (lf 12819226791)) (lf 128107668971721) (lf 59930162520101)) (node (node (lf 729145) (lf 3211553) (lf 729145) (lf 729145)) (node (lf 4362543145) (lf 136350717116456) (lf 4362543145) (lf 4362543145)) (lf 16040714443) (lf 132506789404873)) (node (node (lf 87650737709102135901454371) (lf 3162443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7084401006900703232156) (lf 123159530176596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8120901705) (lf 132507057823949)) (node (node (lf 92919941079177) (lf 3391859) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 123709890928845) (lf 132507057660081))) (node (node (node (lf 1417373) (lf 14167666968140198969408) (lf 1417373) (lf 1417373)) (node (lf 132504104607919) (lf 16107233392) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 129757741613220)) (node (node (lf 1286173) (lf 3506473) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780456) (lf 139650057355316) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 132505178595529) (lf 9150666052579048063144)) (node (node (lf 95119098552483) (lf 3473749) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691372703) (lf 125359358771296) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930377) (lf 69826572574823)) (node (node (lf 1400875) (lf 3391869) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 69825498701915) (lf 8121147495))) (node (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 33538661834773) (lf 14227767313) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3391797) (lf 12684894365) (lf 12684894365)) (node (lf 1548349) (lf 116560715481146) (lf 1548349) (lf 1548349)) (lf 48933972369477) (lf 13355929156955920744490)) (node (node (lf 25841275035683) (lf 3342685) (lf 25841275035683) (lf 25841275035683)) (node (lf 35738356162593) (lf 138553901154406) (lf 35738356162593) (lf 35738356162593)) (lf 12765570287955625000986) (lf 132507192058063)) (node (node (lf 7315234853) (lf 1187845) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 1843297) (lf 2072795)))) (node (node (node (node (lf 1089541) (lf 8523735103) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 15033475168) (lf 4228243499) (lf 4228243499)) (lf 99135754527527676485877768) (lf 6913040483)) (node (node (lf 117110136283283) (lf 3424537) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465954168998) (lf 98967321215016) (lf 104465954168998) (lf 104465954168998)) (lf 5436465223) (lf 66527500738633)) (node (node (lf 123708011454623) (lf 3490115) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399665325) (lf 139650862661696) (lf 103916399665325) (lf 103916399665325)) (lf 6376022087) (lf 68726792429613)) (node (node (lf 22542605918217) (lf 3441003) (lf 22542605918217) (lf 22542605918217)) (lf 869299194036617376) (lf 68725718556749) (lf 7584194665))) (node (node (node (lf 900799099506311300) (lf 8523751489) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 11275395112) (lf 1450033) (lf 1450033)) (lf 8560262138234951729288) (lf 13134568226422340206628)) (node (node (lf 155035032059931) (lf 3391779) (lf 155035032059931) (lf 155035032059931)) (node (lf 106115288719541) (lf 102266661453876) (lf 106115288719541) (lf 106115288719541)) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 93469629776035) (lf 3375437) (lf 93469629776035) (lf 93469629776035)) (node (lf 9298010295745849426076) (lf 131955623329876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526963769429) (lf 139104127590605)) (node (node (lf 101716168335497) (lf 3539315) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715075) (lf 139103322218653) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 132504104607913) (lf 11274616849) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 61029942616135)) (node (node (lf 6241361947) (lf 3244331) (lf 6241361947) (lf 6241361947)) (node (lf 34638710399003) (lf 14228570196) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353741) (lf 9150666052578913616040)) (node (node (lf 125905692565667) (lf 3408215) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911309487) (lf 136354475212896) (lf 105015911309487) (lf 105015911309487)) (lf 136354476007624) (lf 61030076833871)) (node (node (lf 10994520702001000833058) (lf 3539325) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 8523604059) (lf 974951))) (node (node (node (lf 401425) (lf 3211529) (lf 401425) (lf 401425)) (node (lf 93089501971846011145191444) (lf 15033171985) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497029) (lf 127558852591782)) (node (node (lf 14832607389) (lf 3522869) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 126456320278586) (lf 68723839311931) (lf 68723839311931)) (lf 51132995510293) (lf 1071986469458493610)) (node (node (lf 1324114368224616482) (lf 3514795) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 4362477601) (lf 138554169589866) (lf 4362477601) (lf 4362477601)) (lf 14967087323) (lf 140203773485287)) (node (node (lf 11611234469) (lf 11275378728) (lf 11611234469) (lf 11611234469)) (lf 6912794691) (lf 106389051217826615441096736) (lf 2089147))))) (node (node (node (node (node (lf 141841429446660) (lf 2072701) (lf 141841429446660) (lf 141841429446660)) (node (lf 15906250925) (lf 12482723845) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 11363464596172608667668) (lf 15436226662) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 57731273498697)) (node (node (lf 12819095707) (lf 3522875) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 139650460008506) (lf 68723570860061) (lf 68723570860061)) (lf 12544200349672429617172) (lf 62129722712109)) (node (node (lf 100617059377319) (lf 3457381) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691389105) (lf 138555109113976) (lf 106115691389105) (lf 106115691389105)) (lf 53332555817037) (lf 9372026984762366017742))) (node (node (node (lf 1122437) (lf 17114587327) (lf 1122437) (lf 1122437)) (node (lf 11879702699) (lf 15704342533) (lf 11879702699) (lf 11879702699)) (lf 110514274869385) (lf 6913024067)) (node (node (lf 954862087519248516) (lf 3195163) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 116559507521576) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 62129453998121)) (node (node (lf 2617548835) (lf 3342663) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138605) (lf 126457259802696) (lf 106115557138605) (lf 106115557138605)) (lf 6510288981) (lf 139104396091627)) (node (node (lf 89464347826477860678582308) (lf 3285391) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570601027) (lf 123709890978005) (lf 132507192107217))) (node (node (node (lf 368645) (lf 8389533793) (lf 368645) (lf 368645)) (node (lf 62125695672361) (lf 13422878792) (lf 62125695672361) (lf 62125695672361)) (lf 58829979639883) (lf 130307766132901)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614297257) (lf 123157382692916) (lf 136901614297257) (lf 136901614297257)) (lf 53331750395977) (lf 136904835899561)) (node (node (lf 29140078370853) (lf 3178833) (lf 29140078370853) (lf 29140078370853)) (node (lf 1432179870104240174) (lf 125358956118106) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 66526963769417) (lf 9298240007368015970476)) (node (node (lf 101716705222793) (lf 3449251) (lf 101716705222793) (lf 101716705222793)) (lf 55530505183301) (lf 9298167940976811344028) (lf 974931))) (node (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 1491089) (lf 3557187619) (lf 3557187619)) (lf 1053962173263995074) (lf 108203214782563847118798886)) (node (node (lf 6241624093) (lf 3522863) (lf 6241624093) (lf 6241624093)) (node (lf 32439015923739) (lf 15704965226) (lf 32439015923739) (lf 32439015923739)) (lf 696403) (lf 59930565173291)) (node (node (lf 125906229502117) (lf 3391835) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 131956697071716) (lf 140200551833759) (lf 140200551833759)) (lf 51133398278171) (lf 69826438291503)) (node (node (lf 1053944579064430763) (lf 3473791) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 140202833862875) (lf 16712007896)))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 13422362629) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035941177416278150) (lf 123709890896033)) (node (node (lf 3557007381) (lf 3211535) (lf 3557007381) (lf 3557007381)) (node (lf 103915996881045) (lf 16107315312) (lf 103915996881045) (lf 103915996881045)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 1318945) (lf 3162431) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 123158187999296) (lf 68723570810925) (lf 68723570810925)) (lf 121510330671253) (lf 68726792478797)) (node (node (lf 127005875298467) (lf 3408231) (lf 127005875298467) (lf 127005875298467)) (lf 106115557171361) (lf 68725718605909) (lf 9372022478413690945710))) (node (node (node (lf 1122439) (lf 8523849841) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 16643981317) (lf 11745452199) (lf 11745452199)) (lf 119311039013061) (lf 106993846205060452603936802)) (node (node (lf 466977) (lf 3490077) (lf 466977) (lf 466977)) (node (lf 3825639465) (lf 126455112319016) (lf 3825639465) (lf 3825639465)) (lf 16040730831) (lf 128108608659657)) (node (node (lf 3422871587) (lf 3457353) (lf 3422871587) (lf 3422871587)) (node (lf 139101174472861) (lf 138551887888456) (lf 139101174472861) (lf 139101174472861)) (lf 6510288969) (lf 130307900350669)) (node (node (lf 89464347826477860678565896) (lf 3441009) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97322144410151951708749891) (lf 121510733455565) (lf 132507191877809))) (node (node (node (lf 1286289) (lf 8121098305) (lf 1286289) (lf 1286289)) (node (lf 132503030849709) (lf 15301927012) (lf 132503030849709) (lf 132503030849709)) (lf 12175328519692063703115) (lf 129757943210148)) (node (node (lf 837756402579759250) (lf 3408169) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184553) (lf 131953475846196) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573325) (lf 132506789159081)) (node (node (lf 88253503491431971867082756) (lf 3375445) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691405471) (lf 136354072559706) (lf 106115691405471) (lf 106115691405471)) (lf 123709622493385) (lf 69826572574827)) (node (node (lf 8560118005452542083208) (lf 3187075) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 1826911) (lf 679987))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 31339638579237) (lf 12886089792) (lf 31339638579237) (lf 31339638579237)) (lf 5167996997) (lf 108203214782563297027211302)) (node (node (lf 12684861595) (lf 3260721) (lf 12684861595) (lf 12684861595)) (node (lf 11584825526706189451290) (lf 17047142526) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 680003) (lf 13355938164705535475786)) (node (node (lf 8412526040113556504708) (lf 3539291) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751483038) (lf 128658296356966) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52232909840411) (lf 132507192090831)) (node (node (lf 4094009387) (lf 1105925) (lf 4094009387) (lf 4094009387)) (lf 8412670172896167501956) (lf 1008928926708908190) (lf 136904768684216)))) (node (node (node (node (lf 1597587) (lf 139104060407996) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 14630469637) (lf 4228259887) (lf 4228259887)) (lf 99135754527527676485877828) (lf 1013431976714698912)) (node (node (lf 10182981059645553156100) (lf 3326223) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103366241058964) (lf 16912621692) (lf 103366241058964) (lf 103366241058964)) (lf 8707854109071898132676) (lf 66528037642341)) (node (node (lf 10625756967207516209168) (lf 3522881) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (lf 118761551593620) (lf 62129722662957)) (node (node (lf 8486322024707362447494) (lf 3539303) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 869299194305118384) (lf 53332555767885) (lf 7584211025))) (node (node (node (lf 4899282953) (lf 8523817057) (lf 4899282953) (lf 4899282953)) (node (lf 16040452263) (lf 17046683653) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769540) (lf 57731139018789)) (node (node (lf 10330573028833030733832) (lf 3244321) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 66524816023593) (lf 138549740404776) (lf 66524816023593) (lf 66524816023593)) (lf 14966972615) (lf 132506789404841)) (node (node (lf 11208532131) (lf 3244363) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 125358553464916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 729161) (lf 132507057823917)) (node (node (lf 128104447402149) (lf 3424627) (lf 128104447402149) (lf 128104447402149)) (lf 111063963566275) (lf 139103322218709) (lf 132506789224625))) (node (node (node (lf 1679517) (lf 14167657960940944228416) (lf 1679517) (lf 1679517)) (node (lf 106114751766697) (lf 16644104312) (lf 106114751766697) (lf 106114751766697)) (lf 129206509478091) (lf 1892455)) (node (node (lf 2214830107) (lf 3522857) (lf 2214830107) (lf 2214830107)) (node (lf 1116998273120764072) (lf 12483739706) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132506252353743) (lf 8855486620552901755048)) (node (node (lf 99517145063587) (lf 3490133) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200686117047) (lf 126458870415456) (lf 140200686117047) (lf 140200686117047)) (lf 123159866671304) (lf 62129856897103)) (node (node (lf 58827831877675) (lf 3416479) (lf 58827831877675) (lf 58827831877675)) (lf 125907571876035) (lf 6510338127) (lf 991351))) (node (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 14228267092) (lf 29140480991253) (lf 29140480991253)) (lf 6241787981) (lf 130857454854342)) (node (node (lf 14832378013) (lf 3424565) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026805) (lf 119859250413626) (lf 35738222026805) (lf 35738222026805)) (lf 51132995625029) (lf 13355938164155175485482)) (node (node (lf 56627600613411) (lf 3318163) (lf 56627600613411) (lf 56627600613411)) (node (lf 4362592289) (lf 139653412798566) (lf 4362592289) (lf 4362592289)) (lf 12765570287955624935450) (lf 132507192058031)) (node (node (lf 7315365933) (lf 1089553) (lf 7315365933) (lf 7315365933)) (lf 5302198343) (lf 6510338081) (lf 2072763)))) (node (node (node (node (lf 73733) (lf 8523604031) (lf 73733) (lf 73733)) (node (lf 7449468971) (lf 15301640197) (lf 7449468971) (lf 7449468971)) (lf 99135754527527676485861384) (lf 7181475939)) (node (node (lf 117110136348821) (lf 3473689) (lf 117110136348821) (lf 117110136348821)) (node (lf 12752191671) (lf 12215189544) (lf 12752191671) (lf 12752191671)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 123708011454621) (lf 3178821) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665309) (lf 116561655005256) (lf 103916399665309) (lf 103916399665309)) (lf 778323) (lf 110016382146554406048989228)) (node (node (lf 57727112241189) (lf 3457387) (lf 57727112241189) (lf 57727112241189)) (lf 869298094524989600) (lf 68725718556701) (lf 62129722499121))) (node (node (node (lf 237585) (lf 8523620417) (lf 237585) (lf 237585)) (node (lf 26941189365801) (lf 12080701492) (lf 26941189365801) (lf 26941189365801)) (lf 8560262142083443769480) (lf 13134550210374361710628)) (node (node (lf 155037179543579) (lf 3522851) (lf 155037179543579) (lf 155037179543579)) (node (lf 101717107974313) (lf 105565196386356) (lf 101717107974313) (lf 101717107974313)) (lf 1712209) (lf 136905372803301)) (node (node (lf 1351717) (lf 3359055) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 6510288981) (lf 139104127590573)) (node (node (lf 128105521160359) (lf 3252619) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 139103053717709) (lf 1085498367919390896))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 7084346957107568115856) (lf 11275477032) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 61029942616103)) (node (node (lf 4093911069) (lf 3260715) (lf 4093911069) (lf 4093911069)) (node (lf 33539064487963) (lf 14631223386) (lf 33539064487963) (lf 33539064487963)) (lf 132506252353737) (lf 1925227)) (node (node (lf 125906229436579) (lf 3424599) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911309471) (lf 138553498501216) (lf 105015911309471) (lf 105015911309471)) (lf 1794139) (lf 61030076833839)) (node (node (lf 10994736874783114616866) (lf 3359103) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 69825364451407) (lf 2039929))) (node (node (node (lf 663569) (lf 3227913) (lf 663569) (lf 663569)) (node (lf 11363464596172608782372) (lf 15033573472) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 130857387475110)) (node (node (lf 8117414157133615939732) (lf 3359035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504365) (lf 128655343566906) (lf 33539064504365) (lf 33539064504365)) (lf 12544200349672429731908) (lf 1941613)) (node (node (lf 1324114368627269666) (lf 3342691) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 96716463925156082222497824) (lf 139653681234026) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 14967070875) (lf 131407411994831)) (node (node (lf 12684992683) (lf 12080021509) (lf 12684992683) (lf 12684992683)) (lf 6912860231) (lf 123710025212121) (lf 1925339))))) (node (node (node (node (node (lf 1204357) (lf 8389501021) (lf 1204357) (lf 1204357)) (node (lf 12684992677) (lf 12483338298) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 15704342545) (lf 103916265447589) (lf 103916265447589)) (lf 15906480331) (lf 57731273498665)) (node (node (lf 14966579355) (lf 3178813) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977645) (lf 109964048269376) (lf 35738221977645) (lf 35738221977645)) (lf 121510599237829) (lf 68726792478821)) (node (node (lf 127005338443943) (lf 3506533) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691389089) (lf 139654620758136) (lf 106115691389089) (lf 106115691389089)) (lf 68725987057755) (lf 9372026984762366017710))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 11879702695) (lf 15704563818) (lf 11879702695) (lf 11879702695)) (lf 119311039013063) (lf 6913024035)) (node (node (lf 172041) (lf 3244315) (lf 172041) (lf 172041)) (node (lf 35737953542185) (lf 119858042454056) (lf 35737953542185) (lf 35737953542185)) (lf 14027448523) (lf 66527500509225)) (node (node (lf 2885984291) (lf 3375433) (lf 2885984291) (lf 2885984291)) (node (lf 106115557138589) (lf 128656283091016) (lf 106115557138589) (lf 106115557138589)) (lf 5973385289) (lf 132507057873101)) (node (node (lf 89464347790445215167578120) (lf 3309935) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644342851) (lf 123709890977997) (lf 132507192107185))) (node (node (node (lf 630789) (lf 8389533761) (lf 630789) (lf 630789)) (node (lf 62126769446953) (lf 14228185172) (lf 62126769446953) (lf 62126769446953)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288703145) (lf 125356405981236) (lf 106115288703145) (lf 106115288703145)) (lf 62127843418185) (lf 128108474212521)) (node (node (lf 55528357437477) (lf 3211601) (lf 55528357437477) (lf 55528357437477)) (node (lf 1432213955031851054) (lf 126458467762266) (lf 1432213955031851054) (lf 1432213955031851054)) (lf 6510288969) (lf 9298226494919463764140)) (node (node (lf 6789194545579406164104) (lf 3473785) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 9298167940976811278492) (lf 974899))) (node (node (node (lf 1302663) (lf 3293443) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 12482723857) (lf 3959840803) (lf 3959840803)) (lf 1053962173398212802) (lf 108202919607636519910162470)) (node (node (lf 85837127663781805736280084) (lf 3178801) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11584834534455804051498) (lf 16107618416) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107603027) (lf 59930564976683)) (node (node (lf 6641602578041397330052) (lf 3440987) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084410014100092207262) (lf 136354743648356) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 51133398212635) (lf 110621361578709332299202606)) (node (node (lf 1053944579064422562) (lf 3506559) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412634141899923931268) (lf 123710025195679) (lf 16712007864)))) (node (node (node (node (lf 1335431) (lf 16980484317) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 13422862408) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 123709622460577)) (node (node (lf 5704491029) (lf 3244303) (lf 5704491029) (lf 5704491029)) (node (lf 103366442524836) (lf 16643981329) (lf 103366442524836) (lf 103366442524836)) (lf 14832738501) (lf 66527500755017)) (node (node (lf 4362346525) (lf 3277119) (lf 4362346525) (lf 4362346525)) (node (lf 68723570810909) (lf 125357211287616) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315076) (lf 68726792478765)) (node (node (lf 127005875364007) (lf 3424615) (lf 127005875364007) (lf 127005875364007)) (lf 106115557105825) (lf 51133398294557) (lf 1974385))) (node (node (node (lf 1368199) (lf 8523849825) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 16644087928) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 1876069)) (node (node (lf 729121) (lf 3522845) (lf 729121) (lf 729121)) (node (lf 66524279119913) (lf 128654135607336) (lf 66524279119913) (lf 66524279119913)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 3422904355) (lf 3490121) (lf 3422904355) (lf 3422904355)) (node (lf 139100905971885) (lf 139651399532616) (lf 139100905971885) (lf 139100905971885)) (lf 8120967257) (lf 130307900350637)) (node (node (lf 97318121824421) (lf 3482023) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 139103053766869) (lf 132507057856721))) (node (node (node (lf 1417361) (lf 8120967233) (lf 1417361) (lf 1417361)) (node (lf 106114751783081) (lf 15436144742) (lf 106114751783081) (lf 106114751783081)) (lf 12175328519691929477186) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 3424553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864792845495992488) (lf 136351522422836) (lf 864792845495992488) (lf 864792845495992488)) (lf 132505178595533) (lf 136904835670185)) (node (node (lf 88255274378863047984037892) (lf 3391829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117051) (lf 138553095848026) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930389) (lf 62129856929871)) (node (node (lf 8560118009301034123400) (lf 3219847) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681115943859833552900) (lf 6510338139) (lf 1666396739890462770))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 31339638579221) (lf 13422362641) (lf 31339638579221) (lf 31339638579221)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3309873) (lf 14832345243) (lf 14832345243)) (node (lf 11584834533905444192282) (lf 105565599039546) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586627) (lf 13355938164705535475754)) (node (node (lf 8412526040113757855876) (lf 3195229) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9371806279240076607646) (lf 131956831289446) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 50033349713947) (lf 132507192090799)) (node (node (lf 7315234859) (lf 1106053) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 1144037465621381278) (lf 2089213)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 14630821978) (lf 7449485359) (lf 7449485359)) (lf 99135754491495030974873608) (lf 1013431976446263456)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163456660) (lf 17046683665) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 62129454227529)) (node (node (lf 106113677910173) (lf 3547567) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (lf 120960574849172) (lf 68727060930605)) (node (node (lf 8486322024707295297670) (lf 3359083) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 869299194305118368) (lf 68725987057749) (lf 7584210993))) (node (node (node (lf 9740205152083120300036) (lf 8523817025) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16040583343) (lf 17046741118) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 1269787) (lf 3277089) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 139649252048936) (lf 8120705081) (lf 8120705081)) (lf 16040714439) (lf 136904835915977)) (node (node (lf 11476967587) (lf 3260747) (lf 11476967587) (lf 11476967587)) (node (lf 9298023808194401697948) (lf 126458065109076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 991321) (lf 139104396091597)) (node (node (lf 101716705222823) (lf 3473779) (lf 101716705222823) (lf 101716705222823)) (lf 1613893) (lf 123709890928797) (lf 1085498367919587536))) (node (node (node (lf 1679533) (lf 3162371) (lf 1679533) (lf 1679533)) (node (lf 132503030833321) (lf 16912539772) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 57731273482311)) (node (node (lf 1946378261) (lf 3162411) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 12886392896) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 9150634525732254580904)) (node (node (lf 125905424130211) (lf 3539285) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200686117039) (lf 128657893703776) (lf 140200686117039) (lf 140200686117039)) (lf 136354476007636) (lf 62129856897071)) (node (node (lf 58827831894059) (lf 3441021) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 8523620447) (lf 8523800679))) (node (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 31339638464533) (lf 14630469649) (lf 31339638464533) (lf 31339638464533)) (lf 7315529805) (lf 130857454854310)) (node (node (lf 12684861589) (lf 3473717) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026797) (lf 123157785346106) (lf 35738222026797) (lf 35738222026797)) (lf 51132995624981) (lf 16040960235)) (node (node (lf 56628003282983) (lf 3342687) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738221944865) (lf 131957099724906) (lf 35738221944865) (lf 35738221944865)) (lf 12765561280206010400794) (lf 140203907735759)) (node (node (lf 90673421238059478307651620) (lf 1187973) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630151028807) (lf 6510321745) (lf 2089195)))) (node (node (node (node (lf 172037) (lf 14093884494345342271550) (lf 172037) (lf 172037)) (node (lf 7449468967) (lf 15301910628) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 810733704834072708) (lf 3490073) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12349530278) (lf 102265856147496) (lf 12349530278) (lf 12349530278)) (lf 5302214727) (lf 57731139051561)) (node (node (lf 864779649745649808) (lf 3227973) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 139100906021045) (lf 119860189937736) (lf 139100906021045) (lf 139100906021045)) (lf 974919) (lf 110016824881924623630434348)) (node (node (lf 57727649128487) (lf 3506539) (lf 57727649128487) (lf 57727649128487)) (lf 1597507) (lf 105180088500219139439820828) (lf 7583965233))) (node (node (node (lf 368657) (lf 8389599345) (lf 368657) (lf 368657)) (node (lf 35737416622121) (lf 1491079) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443753096) (lf 13134568224772871192612)) (node (node (lf 87421711769747) (lf 3178789) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614297269) (lf 109963242962996) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412361) (lf 132506789388489)) (node (node (lf 29139809902627) (lf 3408207) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356244527) (lf 138552693194836) (lf 35738356244527) (lf 35738356244527)) (lf 66526426865737) (lf 9298240007368016167116)) (node (node (lf 101716705222821) (lf 3375481) (lf 101716705222821) (lf 101716705222821)) (lf 55530505150531) (lf 139103053717661) (lf 1085498367650955440))) (node (node (node (lf 148439304618000) (lf 3227907) (lf 148439304618000) (lf 148439304618000)) (node (lf 8855234388183685070992) (lf 12080021521) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 981897982156300482) (lf 65427989127207)) (node (node (lf 6241394717) (lf 3309867) (lf 6241394717) (lf 6241394717)) (node (lf 33539064422427) (lf 15033876576) (lf 33539064422427) (lf 33539064422427)) (lf 8265082710607389065360) (lf 61030211084363)) (node (node (lf 99517413531813) (lf 3473751) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866551) (lf 139653010145376) (lf 140200551866551) (lf 140200551866551)) (lf 52233044189259) (lf 69826438324303)) (node (node (lf 102816082665643) (lf 3383707) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 8523604047) (lf 8121032761))) (node (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 11363464596172608782356) (lf 15301640209) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 1908841)) (node (node (lf 10805829787) (lf 3391803) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 131953878499386) (lf 33539064504349) (lf 33539064504349)) (lf 12544200349672429731860) (lf 62129722712165)) (node (node (lf 96218610196643) (lf 3375461) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691421881) (lf 136355548954736) (lf 106115691421881) (lf 106115691421881)) (lf 999920078253801626) (lf 131407411994799)) (node (node (lf 15906218155) (lf 12080685108) (lf 15906218155) (lf 15906218155)) (lf 12027736546106405347394) (lf 123710025212113) (lf 1925307))))))
set_option maxRecDepth 524288 in
private def p2462743 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ee43a88fa98b30b3412d81ce98af0cac02c4c55857a0a7a629c50118a321cc4aa4c4f8c7a31362808c4b930a26bc4a94c498502311e4aa8c4592f623e2621c929188327544a74c3f85961faa61ec63d18772f1c47b4c3993be277261bc163051d30d63318c3397e626fa618cbd30fc130b64e289ac98430fdc3314bff8c3618f21adc92d033f26bc4e3400382e202b40cf800314023084516835b092e05c460189fd021a010c4f88021003e2ffc50280bb114a0a7c151885d05860cf41af888d141228d402f8113043e286461689dd10ee23c4142830b185f1fd45184c2d8fb2207c2e685db107620c450a8a29146216a4615c4d50c292ffe60189fd17fe098c478887711fa130c50482f51855130e161829e86b7300c4fe84c306b6282450282f517fe098c478887711fa30ae61182e69853153c3f24c23867a0a8a610ca010cfe05c44f989ed0d461a443538a291442283433d8677080a1dc43ba8073146a0a8c1a988371411303e4f8800100be05f444788c7937a231a1b9c2c30fcd000e0cf8171015e02b4010801f003a28040018a2d180627f41b981ad119a21b4479829f05860de6504837905092ffe60189fd17f3008400f893784c60a021b9c1711402308c1098c0313fa010c010801f00020dcc3e387db050205f447888c510ee217447e88a50176307c173437382e228046118213180627f402189f106e6017c446885d114a02ec1318c1f181e0b9c330c87711f90dce24b835b06e628121adc35b05450dce24b84c314120ddc1b98c0313fa098c60789df1841130e4f989ed05860a841a9835100e5000e05780ad004200743ea8003035a2344438866086b727cc4f6835d06b601ca001c213015e02b44f8800300be2ffc445400398520dec3ea800310ee26fc3f0444f85760a7a001c213008e011402189f1000624f44ac898b182202f445188a51152216442e88651162239c4628937022a09245fc8755089e130a614c213000205f44618bff90b22ffa613c3550545309616187e898470cf41b982a10586282260fc23b021a307a610c23b021a23f41738c1f85e60ddc5048c1d85860e7260cc6bf07c210fa430c6ab0fc919864e387e08cbf272413dc41903b721cc497419f82e202bc0568021003e08640ed82e505be067c4308a01183219fc32c86930d22198432f8a0d145a300c4fe827b11e221dc4ac89b1183a14743e74c1d8a4213945088c1b8aa21f9260cca0103b60b7c17280af015a008400f801d035a2334468886d10e223cc4e3827b13fa300c5168c178fa61f82604c3fd0a42128c3314861833e08640ed82df05ca0b8c0b880af015a010c4f880230042007c0008a21140205f446288c710ba2184452888f017a017c2ec84eb181219fc60b8a2d180627f413d88f910e625542808a110fce1f94161854f1412044c50c4c178cfe1f543518a290cee19ec3a4877107de28d460ac521103e25744e289e29813008400f801d035a2334468886d10e223cc4e3827b13fa300c51689238faa1f8246ec2c90fcd23664de8922833f08640ed82df05ca05c405780ad008a010c4f88001033e237405e8a0109d630243ed8c0f10ee25644d88c1100be223442e88d903ba188c3e74c13941a0fe420c4c118fb613ac2ec83fd0a41303e010801f11e226fc13d89fd18061f845164c0989d6280410c8171008a27c4010801f000228840be88c3118a231c42c885d10c2236444781dd00be11142ec8bff145a300c4fe827b11e223cc47b88f910ee21b4438887312b2265c494898512aa30240118021003e1adc60687c30c7a140450e8a1107c219dc32587490dfa1bb2606c52118170fbc33d4c0997f62832603c7710f7d3016010801f04f61f845e8cbd111e52fee011801d17f52ff6194839c91bb067c10c8171008a27c400088a3114a22a442c885d10ca223446288dd00be07745fe89fd1402300c5ff8a2c98070afc14f4c01865228c25ffc8e71162011402189f106f60454425824897fb02b4010801f04f623c443b898b17f12fee20c849b08392fe6000817d0fb60ff4311875b0cc5076e0228043000202ec0ed88a9134a23725fbc263060209f25fac8f117e7277c4c54bf1878e18f25f7c61b0c752fb6192805897d7139c3e7491d9266273448e4be98ca21934248873500b12f9e328864d09220f925edc4b717b52f9630e86ff0ddd2f8e11b877300e52f864a789810a0218f4045813d05292f7e30e87070dd92f764ef899697b708dc0394bd98c3a1bd25ebc74b16a92f564c589df11952f4e4c08bd193aa27025e7c09115892f364d7899097332e640024bcb811613fa5e4c3c10c712f1e4388984978b05245544bc3878e2f0629384fc97732ee44ac4bb582862ed25dfc86d11e609fa5dec85b00092eee436894f09fd2ee643b894c976f024413f4bb5800a052c5d24bb3939e22ca5d8c88d175f012c440c85d11012eb63a586649757216442b80049753024c5d3c005174b012c42b89cd10fd2e8e34a863a973f2e7c4454ba192662e7e4e68944973b21dc1fc898b0cc52e6e3ed86629733017c42d89cf11192e5e446805e972b21bc4eb45d5831219ea261c3fd0baa130c2524b9382c619425c8c52f0a662c825c7c53315b12e365c68b6716e21a045bf4b8d971a2d843448b64971b1a0c34a8b6e97172e2c294852f16652e2e59e852516b5) (ReplayFast.packedGroup 6 0x33461aa819e996b2e5447a4c2f985e2812640ca01000202cc64082a5196a28d46628a09199f0d5414e4cc5854a008c00e82a9056627f44fc8c0303121f9c510867f0d9e1f6c5068cc507f209ee13d8992998f2e544a84cb5800228040598c81054a32d45048cbf10ee262c66389fd055a27e4666c7d90fce303433f86cf0d961b145108a0d145228741fc87531997186c3314cc78fb2006c6018c6b19460d443f38cc5198e288435586b1031a28a441c882d143228c464583290c160a3c40a8cc9841205a2663c9ed003619540c98013026a0a3c1498329064e28c4050882f0a9e2862662c67f02e2062436786c51442283450e8cc387f2330630d8668997f0a94493879d13fa0ab44fc8cbd99721f9a3cec97f124e232c0118021003a300c6358ca302e20d443f3867f197227e40d38c1314421adc35586b1141a2874514841d0f3a1902609c9ed0046007400d86550326004c09a828f05260c9c0508551182532e633f8023003a30343678c13144132d615282b313f21f9c365883b14513206010801f003a02d444e887111a224b463b89fd19560bcc65a8a35197228241618355072a0a8411d817119021f9a65ac01d003e02d444e887111a224b463b89fd1956226443688f3004232d450482c31976281416e828099770d2414e4c7b831219da63bc0230042007460182bf02e21f9c33f8c7b035231dc5064cb98ff6281417d8cb78fde28c265ac831107a28c450c87f5140a31e44fe82f5195531e6601817118f102ce50085230a6e14d40598a2d141a32ce0118021003a1fa43f282c5058619fc36486b70d8627e45048a2914422874123861b035a18f4658cc99119932be25b87be8cb31a0c32c4cad83123152655c021003e007405a8285193a2262654c23300e5329e35e87e4994b1ac43f24ca3857e1fa2650c1711805228e02280430176228c42c8907062131ee010801d0cfe1b3c63d4c9f85921fa264ec9d511e5326e4948c9993aa260264bc73900b1325605a8c93939232364bd889e98fb1b243f24c6d8eb219b261fc3dd0a1d270e43789c28caf273445140af8d9e30fa000c0ad015e00046368a091402043432b8a1918fa0d541a88349146a281441a8a2d191a20bc5184c918046008400e8c710fce1fa4508867f0aa206a450689f908320fe46068a20991f1c443408bee991b0b0c010801f0fce322c4fe8263050219fc010801d11e621b446681a9107227e43658a2899170b0c3f389f300360ca4601828f073a04d40da820104be1af40b44c7d9412280463e8a2d190f0b0c14e4c8183723202641c6b1032531f650c8c7d108228c263ec8351915195e5048a01021a010c4f885f3022a22c445988b710b22174432888b114624344b788ed017602f42758c8306aa28d42ed8657145a321c518802118fa31e45fb89fc990f008400f8c8513fa098c63e82808caf0d5451a8657105628c232bc10d06aa28d43ec833d0042007c32b8c8593e627b41a8835300e6006c19482bb073a0a3c14f8201026a06bc0b4825f03261cc426a86a917c61eda641ca091402008400f8c83145a0b0c635839713fa0bcc63e8284990728046438a31190620ac1a3ca091402008400e8347042a067c4fe8bf711e621b446681a313f220fc6424c838faa13ac5048c83180b282402289f1004200740cf87f713fa0a74512830117ee098c1608c0511e223cc4fc887710da1a8c47e88cd05ce068c0eb8248990f1f5427585f314122804023804313e2008400f8805191227f41318c87050223c447c887710e625644b1895518e2168c64585db068615c4290849f00bd322e3f78a3499130ca415d8396990f13ac3f78c83946a176c6414c85858228a412d839a99071f54010801f033e195e4fe8263050223c4479887710da25644d889dd138214843e7881f0fc20fbc32b87490cfe19d45104c81834627e263fc28d0ca531b60898a191402000405780ad0042007c6318a2d18da28c463c89fd18fa0c2c1424c7d8042007447988f910da21cc466895518e228442a787e90fca0b1433f8c7b835227e2638c023003e31ba636c021003e31b463c89fd0502098c6384c798046008400f801d18060afc3f487e70a9e154c33f8a11141a1394280894f10da233449481a918ef10644fc83f903122882631c83718c628d263ac6c70c9931ce1f1805898e31fd45024c6d8046007c47c887312aa31b44fc82c50fd2153c5088c6f89ca1402636c8f310da2334010801d06f6068a635c2bf053931a647b81a918cf21c44684c658f9e23c44ef89b098c71fbc4218a3098c31fec5024c5f87ae143a62ec73d00b1303635c88a5859a1f9a32ec13703c5196661b8a1c8a3b27544e94379857a0a720cfc2bb053905ee0cf88d08007096c1ce40018006000450089f902e20cf415082c106ea2822000c003140227e40b88c5d000628044fc800102e23154151829f13fa0b041318a09140a0d7c41b8a34800302b4057800306f21f5433f8a0113f205c402189f10042007c0008c5513fa0a04478887711fa25644d889dd0a3a05ec51088c3118a216442e88b1114a02ec05e84eb181a17642e78c0f022a086417a82e68a3b1f5432c865d0f9e13ac28e8a15103e1fe451a4379940227e40b8837918bb28b462dc2c5053d0de650089f902e21f543f089c110da23cc010801f18aa0a7c4fe82c106f1)) (q (ReplayFast.packedGroup 6 0x2ef2698c7d3125d34be041807f0d9634b60e88d2b858a2992333c6550a460214041807f00ca018c51c86cd0f7e072c21c81d10e9205c41f782a50cce262c43b89bf182e2a44694c2c5032e005c207435f86be0a8a693c2ab04c60bd413e4c07810a020c6034d2582e2308a691c091050934860c482a29a3f21fc0254d1d810a020c33f869519f5346e1528bb69a330b045324d1794ba2a146728a649a2b2a64689c35514c934460e78d0f83122992686c4e51a17024427f4d098d36341e1e386389a0b313431c4d038a421404680c3ef076e10e267fc3f90a4133f667a8a6499f333e44e44cfb8f822a3267ccc5109fd33de5328a9919eb0d541cd4cf3973a26fa678c3c719df18e462584fc99db07540ec85730ae202e42238443174d33a63e1814919d233ae61d863a99d31f1c0488149055a0a02499c9cd12650cde1d8848307d50cd619b80530669339e1408283054a0bcc1ce4c9789b6325a672c2c119c706240e74c57865a315a670c48d0912192a66fc775031619da666c2c10535332624980590b761d1a662c0c30afd32fe24783e4997b123c1f54c6198c232f45518699164532f63528697155532e63ba87be996f1dc45424cab809e014404287470f813246597869f16d531866308b6499172a3441c8a98990b0ab463cc035016931de1318ad50ff62bb2630cb290d3e2ac2617cc1f164a1a7c5564c1f8d0a1a1c55149978fde1fcc5c385d3169915a640689d110ee265c4d886ed0ad21f3a609c3290521303e2028674980b1dc433a4bff8d6619da5fdc25b07292fe62948c7097c71f0411587b6976726bc49649ed944a1c1c50e49cf988227024b7c1710ced09ee13d8662921f3104282490d92fe1d4c484c87713ba207a479c171053d23b633f86c30d6e02ca448c877131619a2432c9c512b919663348bd50351168e5dc852086ef277c4ac4347848e06b21a2cbf312fd02ce0598a2080030ddc5168a0100020ae415882b713f227f450482a513d902ce5ff8a1c808b017c1a28891134a243a021c4bd0c2900065008377145a02cc0008937008a28d465b8a01141228d41aa819f13fa168c02189f10cb232ac0868115116222dc42c8865121a23b45008a09146a0d543ea87fb054628140b88347180919661808c608b47210465b4047899a1252022ca09008a010c4f88021003e007441a882b143228c432c89fd008e2844638894f12aa21b4439889911f202d41428bf9022a0c4445989cf1211011e5188047008627c400f801d09e21fcc3fa8a15140a13ac2ed8bf911e223cc43b886d12c622642b980b50b4604545d9896e8cb3007c00e819f190a043405a889d0cb221c44fc88d117c524de1bb8c63145924be1fc866280070b1c001489586260a3a435c05f10d622521bbca0101660ddc1528cc5141224bc4fe82ad13f2008c01087e71972303433f86c51252288450e886d0c36260431e492f94020ddc15280b3198a282465f88770fd2262c00d8c6b18061f9c1a88355146a33344978a19126e28c41948c8b051e182c09a88150c8a332249bca0106ee0a940598cc5141232fc43b87e9125e28642a78a11131631ac1aa8a35199a1f9c33f8351180631c44a7886d1252303a497cc6b06aa28d41a9835113e617cc4178a310652322c14880f1024123f618082e88f3b262c4ef892686ef007400f80b3140200041bb8bfb14120b0c65d8a05126e02d43ce89fd058632ec50282630fce19fc010801f003a0a0447888f311f221dc436887311fa23344948955192232f40b889f9054206b419e8c1f05d11e7650080b306ee2fec50482c30fce19fc00e801f1976281449b80b5021a00840cf8c030f3a0d541a8817110ee28d4645898b199a28c44fc81a911a621cc4978c0f98262884358882d145124de010801f11322274436887111e623444968c77126e27f25fdc021003e303c0898a190a9e284463c89fd18e2255443988f9050a0c2c5fd4c0f803e007405a889d10e223444968c7713fa32ac66f8bfb85ea30ba1bbca0117f6303c0898377143132ce47d828486ef043465189fd0046008400f801d0fd21f9465982c50cfe28344fc8377035a2334469886d10e623cc4a7892f050a107418584bd146218642c085b50a0a28421bbc67f0042007c1bb8247050a28a447b86b10d7a21c45108a1d130a2ffa5fdca0117f6303e6128a0897f7007400f80b5113a21c449688d11402008c01087e90fca32cc162867f141a27e45fd8419035206b411f83f9181d337e1858caa99bb0cf414e4cdb857e1faa66cc73300b132064e581a911ab21d446a48cf938a233a451cc4d17e100060008a01016632044518a2c97ff008c0108bfe99af05c41514cd587c2192a451cc631412228c15282b9056227e44fe89ed93e627b400d819f18aa0d441aa8353146a01cc419882b106a28a45188a1904b60ca464284d5051e04740da815f00b2334e39b87c0992f1ccc3e048a398c6282400f801d016a226444e886d10e223cc468865913f22f8c4fe8bf91956281445187fb105628d25f1c2bb13e627b4010801d033e0a7c1a8835506a605c451a80730352068c41a867f0d221a8c11d8a19144228a426a8be30f7d196600e801f016a227c43989c9113221b447982c10cb227f45fc8cbb1409300639b8c968cb30b043ea819f18aa1f841aa8189146a28844158c010cb1) (ReplayFast.packedGroup 6 0x147e626863e81572a24333886d11322334489898d0fa22a4428f8d151a1e02aa0d0ccc7101902ae30e813d10b629740a48a6114da2974696808b027a148c0318a39009a27dc159828f14ca0bcc601829d02e20cf43f3867f0342044c0558a7d0356153c12380a1151a004c64141a1856602d40d0837c9a5b04f41494d0f8fa22a446968d0f14c134b60a48d199a56297268ac7d11522345416682c914ba05245304d158fa22a443f38a89027a1874333886d131a1f44548851f10b629740a48a610c5e020c0408051009e0e741cd8329152a1d1c68a86b1151a29941aa882d153134563e88a91010a020c03280631a2a2a343de8d130f193456317878f0daa33de2a98be1908a29f242dc08300fe071c0e881710cfe1b2c35c8a8d175a2a1228fc7d1152204f4041808100fe147c536885b14c2052452e82cd03a21ae41cd8a850fae345242dc2c910b52e564068981972a260a42dc08301021f6467b451f90b61f44548866710da24a409e8be1151a34644c08a5d0a3e29c42a9885114f934a61798d1d857e0a3a4c0c98114c9346668e8a710a3e297435c8d189a3b1adc68cc7db1509147e291885114fa153c53a83c7006a147c20c4be18fa2351c5484981810601fc16281d090b71f44548813d10b6351c546485b8cfe020c03f86991a5a29723e8c5230cce21b44c689c10fa229b409e87d510b62a1434182b70fc1216e4c087e1054a0ad442d8a64930319fc34a8a8d180e20dc54c485b94ba020c03f8189038d1f4609e8a890106020442d898114ba2f843e88a9914ca0b0467a4be18c3a3464041808100fe071c0e881710cfe1f841ce832914c234dc5328a9903122a145d2c7590cc926060a4892d94c20ca4041808114ca234615d839c90b704f4544861d0c5e01440278a950e8e1f5442d8a5d1a3a0214041807f0fc20a9441f81c703a22a340b886b50f7a2a143a4866490b7020c040869d0fc20a944158cf68ccf199c52e814914c2216c4688a6d05762992468cd291522210c54a88371a75227e1e28638911b0eec1f8841890e713b45d5485b8cce29740a48a61027a0a3c4c08d291522199c52e89d315120bcc5f0885b152a2176383880c90b7148c3ea869d027a052453082b90fc22724439889f138e21c449688d1028227cc03a832914da354c53e854d14e200d4149808b14ca2e941f883f5000a216c14f885d02e222340d5823f00bd2e9601a869d0a46106420d847317492f863338a5d029229846948a910b022f846a08d5314f93506042808100ca018430a87ef1a7b1fcc2f84be18c5e0214041808100a2013c54a87471082210c415883f14fa29b454c8a8d0c2a0e6c41387bc974b0ae40a48a610282051c29189f300ea0ca46a98a6d14fa15345388035077602d4002810f17492606544894f0cce29740a3814102922984694898115221a7453a8d4f0c3a139429189f300ea356c54a8d411a7a2f841e0800510ae216443f804b0b1e35663f98a789a83353c6a084ff0782352269eca89129e26043338a5d028e05040a48a611a522a4434e861d14ea353c6ac8d5b152a0ca4536855914fa0214041806500c6357469e8639151a1bf467d87bd0fde1acc3c64d5d8b0205040a389f3010a020403a83c1000a215c42c887f0096163c53c88370c2a179454c4d5b8a4629d46a784e50c3a27cc03a87070c720f046a484ff0b3a2e9a6acc5f30aad355e41a8d3a9aab13a45d34d538652213c5364d4f8c3a1c241e486389a83187431c850509fa1c246a74d298cce29740a48a611302253c09e8d291a1e35026a7c4e91a9135062918d4f14ea1544538869f1a81354635887e69a832a2430e86390dfa1c1c37f8a951a822a326a7c4e50a023536045829299f7021404186fd0dfe33ea6a5c847151934a63338a5d0282051c4a7852313e601d46948a710aa2154c53a8a7d07920f042728d4909fe16645d34d4993e601d46a1c08f174d34a63338a5d0292298409e83c714ea34a45468d0f0c5e01440278d430e8e20441474d478fb21f6c54c8a851a8b1ac46034d438a9e29f46a08a95109220bc5368a9919a229926a0c0850106019403187c10f7a1fbc358878c9a53199c52e83c714ea0524530813d14ca153c53e82bf051e31ac6948845152934a60318061063e0ca43f7836c9a1f0afc5324c2d985a226a333c13d010601fc3338a851a522a4435c8d0e9a7f021404186fd0f8134f630e86ff0d2a18e2694c667150a04f46944bb19762017a694c08300fe34f454686b51a1f343c0e54667930204f4544861d0caa199c54686ff0d0218e46948a911a7b20fc4198a951a771fbc54c4d29876e2a346948a71078e29d42a78a7d108a322c69cc7ef152934a6042808300fe01940318a390d9e072c0e88d29087134be37a86ef08e21122333c655129e2a24042808300ca018c69786670dfa1c1c3de8a950fde1e3269bc08301020aac699ccfd14d933ce6798c169a63023413f4d2f827a148c041807f0cfe1a0c342863503a22a4453882cb0aa2298453a8c6f812231ba333c981027a2a2430e86391a5e2a443338a651a620ac45304d31854a020c040828f056e29b41cd832906aa2a544158a988fa70adc53646678a462a2430e813d076e199c5388d2f1522305c4df887713161f4c1dd8d311a6634d61fc86689a671d74092819913e605e44628bbd90ba))) (q (q (ReplayFast.packedGroup 6 0x365441f8843151a29b43e9867f196d1f4e3ea87e1138e26bc4c88d1310521d243b88d331a8101fe42d807f15321f4c3ea85230b0220cc41b882b151a29b454a85b514ea357c409867f10da1f82409c085010602043e08d7d10261d241cc833d103e21bc048892c9abf1f742ac4d178d52192a3e9c07f1532359c15b82b1125a29b203fc85b010a020c02680510fa6357c33f807f152a172441f854d151a29c465bc7bf0d1e32da03fc67f010601fc6b48a8d109a1a243518d1714d91f4e1528a651b121f4a6caca95108635945364d5f90b61f5453c84eb0a4621c402680510fc226fc4ef89590a421fbc54a85c9107e210c2a68a8d14da29c41fc8a8514ca1dc44f3c3551051216e53c804d00a2170c2e38a7d1a1e2a442a88a7109d6173c3f78c8b1abe2a643ec8523010a020c54283f90a42257c4b089af12f626444f38d951afa1ef435e872515022a2430d885a9b2b2a6404280830102018c03287490f1a207c392883d067a1f0453687e30735357e04280831af61ac43b487e70f821cc45408a650d62340452e869f1abd32ae3558cab1501364e6c88a6c9ad30214041867f1ad136466b58a649b1b1bf43264d6b810602041aa8d4b85860e6a534c7fb14d133f667e8a649a072a243b587bc99fb020c040804f009a0d546a5839a90e3340c54a8d9101060204027804d10e22a444218a6d19fa29941aa8d4b87321fec15d833a9a671dc43b58a850c462a2243bc6b30d7e2a1430d8a8090e3340c54a8d911ad6020c04088710fd2153c53e88491a6521c66818a951ad621c42a788769a0735ac03280610b5e16d42f648718fca21c43ed8a65150a0b0c3588d4b14d921c6438887794fa21246ad48719ad61f9433f85cd0b4a29e42758a6519460b0c1628a6114da29744238a8d0d621b2435e8a8514e22a041fc85350c3614844ac895f10ee21c44bf89911a0636326c8cd6b00ca01842f785a50be1363e1a48a689b1b021404187e50cfe1ac43de86bd150a1bf46bf8a809b1723540d64d898106020467a4d878e96361631186629b03022c6c04d8381360a526c0c3b70a2935fe0a48bee9afb021404187be9af7021404186b10f7d35e637e86389aef2fcc4a64d7581220a026b9c9e3131f27144c74d71829209f461d8bf099f3150c0488cf90fc133f6041808119f935be4ad89d5136535b615f8a60995719fc6554bb98fb613941fc83c70a422ee427e4d6b80ca0184028804d0af617243f785f09ad31efc3e087710e622a143418a8090db14a40418081138221b44a78c8314ca024453082bb19a20e7454c83291acf20ac54a4d65810602041528cfc9ac3139436186ab14e22a1429383f90b47168c6414d5d82920a126acc2470355354e1f784369a8f0ddc4df4cfb811602441488a6092bb32ac4ae80ab15121874291808501022a6467d8a7d0aa6153c5388a75012213941e38bf114c225fc4c2887710e227744a984fd0b02351c546874d1a56173430a4d2b8fb234aa6a3c7d9010a020c04087bf0c2a1d242e68d2b903e0cf46358a6499f72a646558d5d0fcd33de179827c995702ac544861d19ee2a643ec8cab14fa20e454686c91aca29c431d834510b532ae6558cf701562a2430e8523010a020403280610aa6153c5388a7509ca0f1c5f8898510e2254c27e85811a7a1852655ccf715322a24055861d152a1c1c31d897f10ee262c655882d151933de0558a890c3a1fbc54a87070c7625fc43b898b19562a3467d8cf714e133ee544861d01561fbc54a87070c76261443889530a4602140408cfb14ea13941e384fd0b02165c2c68a7d14f234462f2861499f72a2430e80ab152a1c1c31d897f10ee262c6558a8d0a9e2f82655c6c9195629c2603c4e509f925760558a890c3a148c6a385510aa629d453e8c0712ba1b2454686ff0c76261443889531a22322a4aec95d180e351c2a88a750aa629f40558a890c3a148c67d863b130a21c44a98d119906165c69c4d038e92198a603c67f12ba301c33f8a8d0d321a046884d01810601fc1628ce2980f301c3f38a850d0e34624aecd470aa629f454c85d70fb2154453a84e501562a2430e8523010a01fc67d895d129a254c43b887112b226142908d010c7d2576291855114ea154c53e8c830b2e160c6ac8a9490df1394042807f13ba278c43b886f129a25746814d11950a29746958d109a8f29c448aca890a4602ac48a8a750a9e29f46a98d47151a322c2a78a7d108a34e26a3c54f14fa02ac544861d1a8e357c6b08a991aca18ec4bf88771316216c3f34d6595120214041806500c61bf467d86b11ac71e343de4d618a9e29f46af80ab15121f9c3588a851ac221dc4bf8bef0e0e34e26b0c98b0fde32aa6afcd4701562a2430e808501061f8c67d87bf0c761d244bf88771316357454c8c071a81357641e8d5b94da355e1618a649aa71a1434f8a851aa62972688c08300fe34426a9ca6518b7062462d49158c3a13941e3850112a621c44c2863f122a2fc2445c2cb0fcd216642c888b00bd32ae028804f0c5e1d1c544861d010a020c65587bd1a8e1ac43a48d41925e2a1243fc04b089224cc43f4d3f97a618ea42dc67f0d62216c5424d37831a300a696c18d0cf934560c6867a9a1f355c53e4c8389ca13fa48ac6ff151a19fc69f4913906a29f243ac8751229216e1fc87d18eb2198a333c83d1531) (ReplayFast.packedGroup 6 0x222402548839106012a434c88500950016434800490cf219c002486390c6001242fc85f000937ee30e8bea9ae31a7c6b84d5f8c36357a678c68519e130263ed8c089b6300c46d8480f8d16203a67cc2b119f1215e010885698db188c6364daf806236ba6fcc6c5114935fe3438d7e849301ec124411580f2045204ac01f012905460108150829b00840a6414f8042053a1e6c02307990f2e01183ca879f008c1e744cb80fa132a01bc01d006d37de16488949b8b0b1c6e24d9b810a366a65fc02b197d32f60158cbc881f00c4207440980621022205c03108151036018840c87d300ac1f444df810a137a271c08509c5138604284e0813f009c04f40a3804e028a050c0270141097e041825e84bb020c12e411f8102047a01cc02d007100ee016803a824302040904bdb80622f6a0cac02f03290646017819087cb00ac1f240a5804e0292130c08304c105be014816e832f00bc0cb4193805e064a1f5c02b07d50f9e01583e687db00ac1f6416d805205b20b4c02902d105ae014816a82cf00a40b34dc38102370a6b0c4831ac136766cf8d9c866f00ac19b4df58d8a1faa42bc61b0c4a189c002814f10ae273445f4df38ab218426f8c11d073937be25c84ab0f7d37b63dc84ad0f8137ae4208b32933b26bc4ce41b3836610e2605c171181537a60b081d091eb271447a499993aa26626f3c0e9072d37961ef864e9bc7136c30a4de18e4e1ca402c4ddf8bd220a26c2c3f91b093776046830f04fd376e071827e910f012c4ba88869bb3176c6ebc4eb0a4137562c38b309ba7183c3e04dd1823a0e62474c61b16692206025888111d1247e4de891e9b9f022c13f4dcd9b7e2b6a6e5c7491b930fbc33a4dc7827a05c40e44b9f973e017a6e2c1631129370e07f80e90241370636287e69b7f0b0465d4dbd89d62cc26ddc4dd0f7d33661ef864a8e831cd466c473f8e7e015c3a04db983120a6a6dbc34115ad36d63ec8aec9b671f645ba436b80aa014c3a1436986d601b41b44db1881212a425b87ba9b5f0d745ed4dad85e21ffc11881e29b5716fc2de80589b5316e42dd80589b4f015402b83329b4b04241b64da38a4a301a6d0c293051e03dc0504d9f8ff220045824d9d96a21fec57a4be797ce00ac3284d9b891a137a678c61b19e13666365888a99df139c29c8cee936726cc3e74d9782ae1932621cc430831365664d8418995300bc6544d8984a21de43df4d7d804e00ac28a4d7b84060cca6b7c26315a92fae1e38beb0c722f1c4db4d638292358c6bf4d698c3618745b64d67996206a26b1cc3b04f935861d884609abf198c1a286389ab71f3c6b785209a57009c01585169a33098c13e4d1389fa3406625863c99571f6c68049d397fa14824c5c681078e105462184fc929f34ac03f8a95129e169453e882f109229b46c88a98930b00d420d494f952a32ac54287db00fe21c40428081009a01442c08a750b96139430b85230aa629c41fc89851502262c546868b129e274c33186231a2528e6179880c93a71d2c689494f89ca018c51c898d13aa253c27f808b012229845328c03057e1f9c14986c502ba064a4c5ca850fb613941fc89851502021404186bd0f821efc37e87230e922a2431187e7131627544c686630d2634624c5c94f13a626644d984fd09fe203437787cf07860ee409781ed1a91261604280830c360f1c34284fd129a253c4a989df13aa26bc4c58929130a198c20c880f0e9200d45468a5d0d961efa6a5c18d054525464e28950995701fc3fe807f0b022a246558d4b0cfe1aac35886b715022a34538861d0dfe356c2d485af14fa29d429684e519e1356e438808501022a5430b8be09a971f94655ccab1a9526064c0863a9a9734ac03f8d4b0ff2356a4c1c9c51305356e028804f1a561d145468063009a01943c586751abe172c28385510c96356c5384d5f947201942a98a7108120ebc3258d5b95021a5c4ae4d4b8fce2a5404280830f7e1dc454c88311ab535064178a949a571fcc03f489b938a226a689c7fd151124ae4e2892a9a1f058c0e3480f8c361c44683407f90e20214040804d00a201fc40786170b853406290866317fb2f344af480f901e2a445fe85b51a1d203e5fe8d3b17fa16d453e807f102e1fc44078c8b010a020c0318065194a358a67dcd570fd12ff603f8871010a0204026805117f932de19e829a988b1aac33b4bfd8c2e171a4eec6ad19a9264635f8cd492ab021404186bd0f81223e0b186af0ca1216e4aa8c4504fd01fe42d852314f20134028858109d601fc548854f0aa629d42e48a71111e2a041e384fd129a277c4ee87ef1532176c5dc8a85122a35ec54686970fe2257248aca650fb2020c0408749103e34ac19e8a61012224543b48a8d1076352c53649598dfe21b2447c07f15220144026885b0a9e17242a98a7114ea29e427585230b02223c54c85db12b22984532892d15321f6403180610b020afc3f38d6119f60c7c1b68c6a92b31f640488c831ac225344a789df13aa25644ee88990a4229941f783f9150a1f9c68082c30cea29745368749190a0dd440f492d810602041648bfc911f216c028804d00fe2a442a7888e8fa7098c13f407f94f20134028807f0bb62a643e9888f8fde1722437c6bf0f8121b630e863a9027223c02f47d394f201fc2ed8a9910b6148c4388085010615342da8a71152a)) (q (ReplayFast.packedGroup 6 0x25926eac5971ba93c6e33f86509e331ff45be49718c361a1c31e459f8b3e21a44b84f17801e250a78ac00f12f93c4e35e83729e2309643e04f0f8eb22dc2786c7fd15c93c2e1f0864e9e13144c59e4f078ffa2de2782c3e10a1d3c0e68c8e871e0304fc5d34eff89521eda77ec09305053bee5e688e09df3186c6b843bd90b20ef45cb4ef79a3e0f045d54ef58c3a2b2a779cacd0ea62b22778cacb0e9a2b32777c08f01690ef668f83bd17793bb625085209dd7188430f8bbc9dd32d543ac8b569dcf13944714ee596b21d345ab44e989d22ef2771c3b70ca13b8609c81e09dbf216c6414edd91c625fc31d4edb817a0ba276cc3c70a013b5e4e08c9d1ae93b5603b807b03593b4e10b821f03493b461d3893e877b13a41de84fc9d9f0edc3294ecd878e1902765cb650e9a2d8a764cb130e9a2c52763c3c70a093b16274862911c93b0e27288e49d830aa45504ebf84c60bfc049827e9d7b040c1cc4ebb802200340174eb9806a06aa75bc6ef08e21bd2745c6510c9604d47454eb5817a0bb2759c7231d5d3ac601a841c9d5f1aa43264ead8ffa2dea755c37315d53aa63b486749d4f0abc743c2631d0d13e614087c909f218f2752cc3b05013a8e4a884fc989302446248d0a9d431aac3284e9f89d22eaa74ecb0f0d562c42685c53d1a150b7e37982df0ae91c7e38f804b134504ce0ec81329d372a0c5d84e998d4e2c8a6c0cc99193a18f46c082809d2f022c28a4e958c523a4e277893e9d2312f43de4e8f827a1932746c6510c963a2e10481669d13338426f4e8785fa051413e4e8589de2e62741cb0705862b62740cb7709922c9a73fc01f00420a0273ec90112ce33b41734e7b8a020a0473cc3b7027a194273bc191002e04d45f34e759cea2ccc2938b209ceb14942968b1c9ce70dcc5764e718c4639be1fc8caa9cdb1b0c3f24e6b8d561b0c5924e69968e399e35587e705862b72732c4b70811398e3f88b269cc31aac33a4e5f8d7a193272ec5211b931aa46e44e5b86862ec272cc7f11691395e3f88b789cab14c45ae41f7828e0bdc12181d503ed394e1618aec9ca30ab468c4e4f8fe22b92726c5511c971adc3f24e498fe22df2723c17702ea2e62722cb530b9e2d1253cca790022003400789109c8714ac2988b32879b0f34720c005124138fe1aa8adc9c7b098c49f4e3b922e2f7467686ee9c73035405d4e378fb22d0271ac7d916d507de38581f69c67127c492844b0d3e0f1423886409c6305c40d54e2f8fe22d5a492c49f07fe001449245958b2a38b61e484fc9c571fbc5814e298fde2b42713c44b1c4b217c49a4e238c3624fa710c7ef169d387e54e82af157127be17a89ee9c3b38742eb85db168538765af85cf16a1265e4cb8b5a9c372d6c2c38b4c9c3312ac25a843c9c2f027419382909c2b0ae454e4e1395ca1c1c5704e11857200d40d64e0f96d61a7455b4e0d82060482705c74100b20f8c3294e09831619f2703c6b30ce9381625884669c0712d42074ba58c461f5c5d24e0196ae161c5a44dff8fae2b8a636cc6d1bfb2df43838b6a9ac72df45c18b750e961bb2636cb7d14b22daa5ebcd6917731c1c31c4a598c3a18e2525ca4b16ee1c1c5b249858992261252bc029004e0a4a52acb9116b6151c5954a5387ba10da528c3d3086d290629b8a40949f2f5c5ab4a4d8d321a8c5b34a4b8e021c445b14a4996a6161c5a24a4795c228ec55c4a458a2a03e42874a438a5e2692519c013146529062988b5a947f01540664a3d806200bc33e49c5826e271251dc14917ed28ce04d8a2385260a441038168942f0f9c28749fb8aa21adc3f549ef84c6277e153814904f927562a889cd8d861faa4e2c1fb02cd26f60a38bee93771a1c6b149b98a4e2ee24dbc7d718d900665158018936b284c4da49b3941626ca4d8ca03136126be51989ae934b286c4d2497d945e25f24bdca3712f525d6513897492d7283c4b5496593fe25924b1ca2312c5258650f8960928727ec4a14941940e2502488ca17122101ce4fb8072805b00940164039804a00e201dc025007500de03b803680e727bc0394011802201ca007c00f00e5003600680728033294c00c49b5948e00624d9ca43003126c651f8018935f295c00c49a5949600624beca55003125ee52c801892eb294400c496b948a00624b2ca3d0031258e527801892c3293400c4943947600624a0ca4100312446524801880d301a400c406780ce0062018c031003100be0178018805b00b400c406b80d60062025c91100950016488800480bf25d402f486792ea219a434c9a510d1218e4d2886290bf26f442f48c1937a230243ec9bd10f9235e4e688d69187273446148e5938a239249fc9d513650eb64ea83ac82672754099493d93aa259247fc9d511fd238e4ef88e2917b277c45e489393be224a48bc9df12c5088e48b82229157245c4554889922e2222482c9171209228648b88a0915f25ec457488592f6221249dc97b12d5246e4bd896083ef26bc0fb47cf93761f3a48cc9b90f9d23964da87ce91c726c43e748e1936e1f3a316c97d0c5912964a184a4917b24f425248bb927e129245cc941094911fe49d847e875b24641d648af92360eb2111c8e5044507de47181f6915b23840fb4133917604ca455c8bd0265224e45c813281cf22ac0734889915e039a442c8ad01cd017e449805e8097) (ReplayFast.packedGroup 6 0x940148ea18d723f624ffc3551b7127de2cb8d0a84f3024482c40438056002c00480070052010c4be8ea1135e20fc515905d00160024003804312fa3a844d7883f1456210c4d99063128627fc78d906512ca280c4158a3706aa27dc4208a1b005600a44b18c170ca619444e089c713921bf43d887a30d7e14746338c8d1052283c13c87f92072408c4064ea180160024003804312fa00ac0148b9b14561cc43294b9b9066406a021ca0300160024003906d003241d402182c31735010e0058009000e41b475090751efa009c4b287e71b821fa433f86c31286010c5074b9b941620ec80d4043944e002c00480070032258c0218a1b1072406a021c5230e96188c7c08091055a00d41fc84e5173632ac4c689930b9a310464681db206602d420d810d008541d60058009000e41b400c8a03135e211c41689b3146e41ce1618ccea0e30a7c501506f8466064a750c02b00523a82836c02b00521af4328506b846a064a013ca03004e00a415f8292a0d3063c151427985e6280c1cc810d006a02d413c8c1999ae06a2521c193054527de4fb80270016002400380290a46290c299852912d630644da50678ff62502832ca03004e00a415d829293ff0a9415789fea0c7280c16086c1204d418615e8292a0bf04b4092827ca0bb1aa4328449b8936132a82dc3b9174d4166273858d09fd415e35a8676829f220c460814e9e03051478050558bbe0fd42905053937e0ddc4e38bb307f233fc20a85cd097a1842828c6b90fd5413e36582cea09b02442958ede9d8f1504763504b8d921fb27c9c1490d3e3e4a824c6cb204d411e3af88589e3700ac0148f1aa08b24643e7893f18a223ec4e08501050218d43f050438056009c814490b862221a448550418aa6283c81fc3c71ff13e060058009000e26d42a78f80a07b0a4c1bf8294a0770e8c22450398056009c28b85fd1af940de273903692b31a644ac503781223f7281ac02700520ca414a49ff94ae27fa819c00b0012001c2c085a9122240c627384fea05f11cc23a8c0681cb03940708c82a05b045405a502b830a0d4415050298b5e145a813c0250052409612d81d0a047284c2c68910a04319d480fc67b0eea064280ec61f0c422eaa487c90f1319406e3f78a369f270f1c5f882810f923e4a80cc82d0031405e1fc80350cfe024429584e511ee23c447c8bb306ee3144646841b19fe13fc64284bd0b9a160408686149df31af477c8a1ea02b0fe43118b9aa0270f1c0a48d12a023391c334500f8d9e1faa77cc00b0012001c35886cb0d92258c4a18ef9141d3bde1e48ef6a01b188c655500b84120a3a67fc7db19fd2e6e3a58b9a90db052c43650098e5e1cb402c500780aa014c3a34bfd97fa19a2802c7db07f21a4c01a866920071e7420d50018d9210fa7ffc3fb07fa2e627fec32f066201627fdc4e50a563d927fcc4e50a563fde048885b90b614027fac4dd08793fce1d7840e9fe3058c3264fef993226aa4acc61d1f1625627f6c98311ea3fae31d8fe98f9609f27f3c103023d3f967c58638934b29f4007800d13493f8e3ed88f30cd132de0b88cb69fc31884132893e9fbf0afc14d4fdd860216347edc27f188e13fa7ecc189058a0732639c5130a2a03ec6394bed9c2e2fb25d6c62317593f5e32286470929306635f8c1907c2009428c864f0b6e1d027eac7690ced3f4e1568d709fa3153c6124fcf876e143a7e6c2811f9730ec4b84fc9876e345a7e3c3e31a2d3f1603e8077083a29ba7e1c5b50b7216a403f8a1318ae2c227a6c3b71e993f0626d86189f7f176c5a24fbd84b20e627ddc4e70ae53ee62ed8b4e9f6f1cc440a4fb584b21ef260cc4dd18312f465e8827e9f67049c0f581dc9f6302a41414faf8d2a2aaa7d6c8f11e813eae2ce859b1cb53ea648b85709f4f32747a04fa58a023e8e6288918976f0aa45db4fa188460ebc1f34f9f8b4a144a06fc0df02293e764bf82d917ba2f927cdc69912b13e663098619095613827b1c98f10ca14d47b14f9789ca24fa7cacc2515d525660a489589f27311c2804f918aa639b27c7c37315cd3e3604585009f172f1c4704f89829206a262ec73b18b93e1e76a814914fd3e164c1863a9f070f0c20a4f7d8e5600a4015865290e321c47be4f81804e00ac50985b50a3121c6040808510e218627bfc61d11c53df604080850c2d3dee2da85129ef315342da8f049eef06b40d4821304913dd6311893e9ee7012c4a54f718af215c405c858b174d3bf613182ff1df93dbe37f86389edb022c2894f6b855e0a9c58b4f6993de2d127b3c7f31cb13d9604885009ec70fe47b0c6630f9214827afc217043e06aa7aec6ab0c993d6e31381750cc93d661d8848307cd3d5e3f98ac29eab0fe420a487d90fa220a7a9c4e709f93d46314885e9e9f0fc479f4f4d8116145a7a5c7f316a13d2610a81aa923f247c1e54f478c56217a7a2c3011e813d0e32686530d860f927a0c2ad176d3cfe27685209e7b13ac49f43ff89ca14821d5c3ab07fd3cee1568d311d0e2eba79cc7230c953cde5de8f229e6b1aa4398864c9e6316247984f3396f218745b34f31817215ca797c03508313cb60c7867c9e5703ac043809e9bb7098c17f8dda9e530fbc20d4f27827e0a02792c72b0ca534c613182ff1a613c8e1a18b969e4312fc78fc3f508353c7638d89bc94c329840068011001e)))) (q (q (q (ReplayFast.packedGroup 6 0x42a2857c28f215b0c6c18e8058a1570a4c147864d0ca203dc24890a9841601624d4c86b135140465f983771ec214843b187c909da40427b0cbf306ee3d82853c2cb007142962958d0ca14708dc1b7806f0f15428629a8e6ea1371bfc6835087892603ec02c507f89de217a074c57f100203fc07480cca0e3139c29f8a2aa0cb2054824c5170c920a52821c4dd0a9a1842820c6b5206b061c33b489f8e32227a813c2590729406e532800f001a00444d8500984b61f027fecfd9163220dc5c44fd99056210c58d4f8189ba18627bec0230042190279fc6770cea100c0c680309da7012c4d1871c9d772afc566868b07f232ac705c74b159537862188cbe9b570f1c6824bed87423cfa003c00717d936a60038ffc98bb001c62e4da1800e4022639c00718e535f60038eba9a57001c7054069800e01a2033c00700cd01ae003806a805f001c0174031800e00c251ec007147934460038daa8e83001c3a04d0f800e36a2664c0071bc1315e0038da09803001c6644be9800e30025dac00718ad2e6e0038be880b3001c02c4a57810a02046884a378906117a509c007005e284c14f89b0945f07ec0f04a2b927e27043f04a1f8fde287a503c329070e281a513c0f10731287e3fa836e943703d40904a13857626c2507c0f90141282e0b4828e940f03c41484a03858e343a4fac291052a0b2c0b449658d9e1552488c3c907822ed2226cc0907f6113445740e589ba1acc21c402797de26f4013407382ee3b4c3324043828e009e0a08ba6804b1394280814900160f0414082850f96039431d885f03ea220a00dc2c1069236e2005c14304ca0a02004c3551999001e00380090016280c5038027141e28dc039897d173620dc51589b300360b04813401b8012001c0058a07141e28dc039897d106e26cc81a8965004e20d450d8b9b145613740218a1f004a258c341861b0fb2426c4a182af182e271c4df8bcd06ee006c83f83ef1c06198c30888190b6a16a42908a1309ce244200dc009000e002c5038a0f146e01cc4be8837136640d44b28043143e00944b1868321360abc60b89c1193235fc0a4897108f6327462088351436009c4fa801b0a9a284c04883c105020a1482180e503ea347a039ca0f146e009c501800b0012001c03989b3184a0dcc2a986c9143620e400c4073941e28dc013883b107a28ac50d802b8d924232012ca0f146e009c5018025145e1adc72583730aa6282c41e8a1a804b280c5078a37004e281c0158025001600240038b9b106e20d451589b3143613743598439080a289c3ba867300e60d4c1514a278012001c0058a07141e28dc41b89b3206a259441a8a1b004e2e6c51584dd0562010c50f87d9213636ec3db825b0dfa1c944a18a270d3a052430e8d3f0fc1283e3f78a068053154c7254027940e009c0148a0b14ae28bc7c08a1b107a406a014ca0300520b0c50740298012001c0058027136a00a4695897c8053426c50180091fa23f643f39071143600a414e8a2b0d6241ba695c7dd141f281c003800b0012009c4da8d7d1a5616d42ad4027804e283a52bcf7d140d009e503800b0012001c013897d14ae282c7bec8372035295e0058009000e009c4be8043143e1a6c3ea83c709ca281c84d903512ca0ac404887e10f23273c2804029801600240038851107226cc7be8a36804f0024003800b004e25940218a1f078e139484d80910a0200a44a182ad212100a64a98bc7129a2fcc5018043143e0f1c0058009000e00a416289630fce186c1fc87db0d0a1b2c31c86630f220062503c00b0012001c4d790491416210c4248a2f1436295c2a785531426281c5074a578012001c00589af2092282c4218a2f1092286c52b8a0f140e421c4da4a07801600240038a03135e41245058843145e281c1628943057e2594152909b0086287c2728ef98122424252bc0070012002c4d790491416212450d8843145e211c515802b004a4202503c0070012002c8248a0b14ae25941548009000e002c4d790491416210c5178a5712ca212450d8831146e1fec503826306163f8c50988471456010c50f8ef920821fb2824c0070012002c4d7909b0086287c5019065146e20ac416882f145e28ac50d8fd1058641245098a57128613944b282ad012242444b590678aa6412a832ca0306aa001c004800b135e426c0218a1f20ca2594850897d0faa3df415282c112861a740a487e1138232745fb9066a143321c501509f8d961fb284dd09b0a56284a84ec6cb0fc9426e2918d7ca133251c84bc0351d62126c20c50958f4a1852849c6b518f5424634f83c7189a3e4a847c7f3122125be3a4896ea11b154c3f24307860e422e0a58284a11313ac2e78520a10f153c6be50858486051c0d2507f808600ac012907ea1071a1c1fc83c71e5d420626e9000a0ff10dc21d84dd0da541f617a907b84c626ea83cc26320cd41de187808d0509409e3669026a093002c00480072092406283ac22707353f660058009000e00a482489631fb20062836c7f3135d3e4e0a48f930f962fc2831c0e1174d41761dd861f0c79410e00d8265175540e626a87b6a0673c8472350238fde26ba7f1c54f0fd13f660218a1f0d021f6c30d8009000e002c5018a1b1afa154450783f91fb226bc821891109d6173c290895f179a3f8a7ecc84514353df66678a029e370a9466740299406) (ReplayFast.packedGroup 6 0x27ba82ac04d001e004400689aea08310ec21e848907d540de11481cea05705246244fdd876e10ea686c23517af0134686486d89ce3f723e8c6dd17ad1e1e385886c8f0b1f5c3e845c58f0a01c43c345c18b8201542e24f7189ce3dc2719c3a91c653e4e34f8f92808700840214911804224427eec2631fb9401634790dc9fe71d2c8754f618fb63d827f5c52b21053f1e13190369ec71f6c7b14f218a6a401274dca211d353c7630e90b69dc30a9c83e4e418fb24152708c7331f8d364e2968f20937b1a1c4de4925875224926c8c6a71c211f4631187d09b1f1a1c78e4d7d8d1640526b6c61d213535ae3ba90409acb14a4641477b8ef619f26a4c2c1205535161168ee0945f04dc5174963809a003c006801112c53506295903693670134007800d002226ca607cc0f1a7701340068011001e28f269ccab303122dc2654c04d195134360078d7c9a0f059c3294d039142255a67dc6c306e5322e09e83b70c9d31a64e08c9d1a31307631283fb0cc52a461f08516950304d414f4a7d8d861f9a53ac2bb14db0d5414d49558b2e368a489c01302ba315a333c3f91e5d01d63608ff0809b0134536807514fa199c4898d38809f076c20a404d809a2a4453a8d06809b013c0268a911a0d0136026895515012a466c8804f809e2a4254cc035056606b254ac1350cf5013e03a8a7d009e2a643f7884115292ffe3a487bc97c304d485a4a8d8026027a53ac04d15021cc453a4a89806a31a46ba4a8598ae004c85a4a7592262a52538c6bd11b929963118d5a925b058c163828e9227244c4964a5d991a02d2489ca5d12262a3252ec04d150229746a28a6c94bb01d44248a7c92bb1aac3f5494f83020a6a1e5cc99193a3faa026c04d153201d453e83cb152a210454888491b2524b603a8a7d10822a42489c07517c10f2e0268d3a810b39041e54083802604d462b4081857e1f9a032c3551dd9018e00b840880c305c462a40518ee22ffa026c04d1522013e03a8912809b34346818a75129e2a24536862f009a01440278d491aae144a027c07514fa013c6868a71151229b440b8c0d14ba1a7c4ae8c8b010a020c35887690f7d013e6868a711a0629d44a78a8914da205c31780830102013c0268051150a186c3428cfb12ba018400a83e70a2e026c3ff87f114ca0cec60e406180c201d453e892d1a8101860308a850fae01d453e85d714e214b41fc881700ca17bc4a780830102018c026805114c2027c28b83e7076229941618cbb073603346c7857f1ab613ac53c4cfb951233ec5364d57993e027a6a4c015142d34ce00a809e9a1b340c53a8a8914da154467d4d039a062a145448a6d1a1a1ac46ab87e69a07340c686c8171a0f01d46458a7c9a0701940318061151229b46818a95125a298430d8817010602046ab839b073a363c179831906de1f9c85d86c914ba3f4c5384d0380ea20bc53e48c5918a05f267ed0011fe610f2544c075107a29f2534c61b0cc9295e09c82a293e705a409a8c0292ef04d40b4487783a2073c09a816c90e3087c5cb482789d6176c67f40ab8026033203ac07514ea43a454a88710a9e2a444158843153233f4536407f8b360f0c27e407589e243a454a808310e202ac5488559107e20ac5468a9900ea2a1435987711b7501d68748a9501562a444158a99108629b46b2883f151a1f5427888710ab214ac031806100ca01d433f86bf10ee1b343f08a8114ba27046818c9918822fbc31c89bd02820f041e48d4920b2320c53c858114ad01d68748a9501562a444158a99010a020403f90e9152a02ac548883f151a20ac54c808309e221c42ac884314da36ec3b58a89010a1f0437e8d330e921394040807500c601844f980650b9a179486f882714f20e64179880d13a238ec53440ab90e2139429590e9152a0214041808100c601944a785530c2a29c42e68d0d153220b44188a8d14da25dc3e087bf0dfa02ac542878d19fe1c8c4ad8a811932186c3428d068157020c04287bf0f821da40558d459e262992686c5cd21be2994272852b1ad629b44238a8d1a8a2a144dc8cff1502256c35e8c410fce34346b650f58d561f9a03fc6150ff201fa4bbc67f0fb214ac03a89f30aa61af436586b114e22a0452e8a8521060fe480889268bc321ac4bb85e09ddb0b046dc44a389463bb2879c15d05290d1e352803505660d1a878c0bb074615da663ccc720b143be05082948bab1abc2ea50ed8d2e341248ac2ad1ff102ae54083c715321bf40428083009e014454487430156257430e863f0cfe1a144bf87bf150a30e448a50eb8d16188c85050e98fde1fcc87480850102185403080650be143a62d4807ea1cf0a8c0de829ca1cb1c1c31d50e382ea217a870c55b0a1d437e031806100ca165c2c68a7d0bca29e286ec5331cdd436e2728e6ea1371a5c84d50d987f2357a86bc5cd06ee33fa681c08501061bf43838d02a1ab139485050d38d164282868c5db14f1433e13182ad137543361588d189b1f098c6c78a64a1970fbc7544f2784ca3c9a864c4090ce9431e1db864aa18b18f43e58280a18710f47f9843e8cbb0d2415d8053218203ac07882f107261ffc112865d051d430615d8290a17f0bec56a50bd84b61ee2675c69f029233ac4f750bb8d9642e616287e6a16f1bfc37650b5853e41bc14e50b381f232fc858c015014142a6149828f01ee)) (q (ReplayFast.packedGroup 6 0x178c922d23f24893ba67748d691306263c31e924a9dd3278c40f882f1dd1493e4c1898f249649366b49248a4972d8c5b08b2307f21e12924c63d0fa22b2c0a48aaea48f0e143de523fa48e48fc5c25247905620d45ae4ffda3e63ff2922cb87171221045af524397a631b2787cf0f16f149065b1875916c148fe4178b5aa47b2de43e88b66a44f09743de5109a45a489c6d9ca4b17062dbc5bb8b65246236cc884523b9712175c5ae52399706175c5ac52378cd60fe4593523597062dbc5bb9231201b1d648065233965a2e045bd8ff316e548c65b783f9165148be5978b8316fa3fcc5ba4db38fae36ca916cb81171248ae41c8b5c9ad335a45b1862316c148a69138b83105e2d62913c82d244b21145af5223970620c458a495596be25545a052218fb636ca90fc5d716b514be5af852f170d48762eb8b52a4372e045c48833170948665a08b3b10662cf290bc847108a2c3290ac7db15c5484e8a78b81170a212c5ae52118faa2ba2907c42d241b12241f2520b96e616345a34c058d623012904c3f909ca10540ed8918a40f015402b833aa40b11c4781520382920a9c0d45201854a47fe3ea85430fc147f63ea82b10d1e1f828fdc1770eba19928e6c00f239947e6244848f0c31437631190dca3ef093c1a8839aa3eb096c35a81cea3e73f6458b8831170d0f461e8843909020ed28f8c4eb0b9e14bc29051ef8a9a479a8f0c3b723c147b60af8296a3d71abc33b51e981722e9a8f3c6ad227947962c18d0aa3c71454522809ea3c3160428751df849e071a8eecee30a0145c63c09170a0af1dc482b51db81222bbc4368b18a3b3343433d51d783124756160829ea3a720fc5c14ce98dfe33a28e8c2290f79473e0788120a39b0034008897a9ddf043c77751cb86a632a422751c9963621345c151c78f7e1edc102825ca38b319c5d981ab083608ec25e87be9183230444151c38ee220a28e0c2bd1b7146fe079811ea37b210c5b94ddf831e2f5c3c08ddea16f1ddc686449b8832126c20e4261839e07341008260834b0af485b417b82f606928ddc677031e303a8dcc20104bd46de25484089b6309746d851b5831e0d8c14d51b382ca42a432951b189ca1f646ad51af844e097a823c6a70fc140be3b090469f0740bc7c151ad8d6a4022802c7590c4640128d5c189053d46a62c68576a34f0c9c1928058a34b0b1401c51a38d9e154416287eaa3430af4854519f856e2b5a8cec2b716253f9e30c8fe70c21466e2a88c7ca3333e6c8cbcc3b147507f60fe81e4a32b0b247f1519385de0bac133830506062e9a8c8c6b70fcd055e0ab8650a31f16dc664518d82aa0a3a8c5c9ef0c363192732c6771cca19ea8c4c039086d461e33e86770d5a10228c2c18d03021b628c1c317062a01628c0c6ad181d0c8e191832100b145fe2218bb0a2fb0d2414d517b8bb642828bcc3f91ab545de8bb8aab0d222d828bbc6830d3a2ab2843cb690d3a2ad2026c04d210d429e02690a6a153013485450af809a42ba855c04d2155001e02680069b5301346d44c5d809a31726d0c04d1b4131ce0268c729a570134695400f809a003a006c04d0019004602680109a2301346884741809a1d026d7c04d1b5d343e0268d0e999301346644c01809a30025f4c04d17d12ed60268bb4973701345cd4039809a00e201dc04d00752f6e0268bda80b3013402c51758d06052c5f781f504f945ce359877322e3101433c516f809a2f5c0068011001e00c433c516d8ee2014433a8405195145ae30d86830c7145a602685b10b5a01628b3c4eb0b9e33fa7a5c7ef1e95439630e90e4a2cb081c0b649df8f8e277a8b1c20905293c5602680111e29458625a84b91a59457e68682a2a2bb01346888744a2b701340b18ff10ca2124485451598c26185c24584e0a15b01348565157840e455607d8338a2a7082c10482969e2f01340088f16a2a301346d4873119b1453e8a7883f10822d628a7cb5b108a2dfa8a6c83f10862c526b3cd6712e1452e1fb84bf0835452611a8190a28f144c28b854d07cd451602685b30b6e01628a1c04d001e003400889409ffb3ff45c2514195de20dc580513f90561fc4568513d809a0f84782864b0ca22914249820900b1427e166909e88bf12bc1d9845ea27703c408f51398d5219da89bc6ad0ced44d63ac8acaa2670adc55e5131854a0a7a897c8d71a3d44b636687c0849b09343de512b8c3a28aa300c601073144a612c839ca24f042430a512585721f82891c9cf0fc1448602687b90f6e096426d8d0f176a205288fc9d712a2301a88ec6fd097a1eda67eccfd038b01340e28038a23713843085119905a2b3288bc109053944560268607023a33243de5113830a3332621c035188543e61e390f8a223063c33b510f927e44364f0881ea2170fe4884c7591abd441e0c7910585860a6a881c3c70a4e139430d8cff21fe256a5dcc61d177144061e385270fb2139430d83f90d0a43fc4ad898d19fe206433150ff9932310431c880709f943f602686c909ba154c8258611059a00e4800843d075e32f287dc3c707f243e63428d5ea1ef13942938cf0a1d72be40a48a9e948f291c54e50e995fe1c4457c46818d0a1a0459450df8c36437a705cacd1c162b2286fc6630d0e1a045584dd59baa2ccc2c68b42a1bb3bec6c350b7830a0a6a84dc91921073144685507d98ca) (ReplayFast.packedGroup 6 0x1ac483792c918494b563fc92d523a5108e21192cca5b70b143f452d58da61fe41b6860f0b9a08a411b807106d20cf41db867f0bde4b4c94986c90d961ac49108ca325aa2c0c5b48b7b16322e245688b73156a2cb44f787590a6a0fe47b088f0a5ab4b5496ccb0f25af20c45b552d59ad249344bf8c391b3e20c440f8b130eb22c426cfcd9f16362b4c5978dfd19d62ada969c6030f794b4635992ce8da701bc369460f8ff215f4038806d046e08cc6b0857f1dd2144c218860f24ba153c36892cf8cfa4b361d78408a5931f8c14f460f8afa01b477485130862148c1148233046e01c43fc83b70cfe4b341a892c90a9e1ef495584bd0912183c1f38015075e033433e80ed073a0a947aa928d15d648f6415923c9eab261c5e381db138e1f845958f5516e14b362be806d1dd2144c114823700e21fe4964854f1ff94b2e5bd875916e54b2696187bca42f485c963cb1510922d62962cacd108e2af2961c42f0912137a2bec8010af94b060b5820ca57f003400c52bda39a00440068f15257720cc00c52b996fa2e0c9468b75165e4ac64bf8bf31af94a0641a8b58947f2e0c5af884b170d15f63f992812512486419b87f9256204142be928b086228fc25d92b90d921adc2e252b98afa4ae251fc011001a28fc1f552b98c224ab295ac78d248e0a7a958c7f925020cdc0e1857f02120dbc1b692b105864ad435b86cf21694ad694087f9066e15fc084836d06de070c95883e90022178c95a925ca56f2e249128b82a56b0b0c36586b121694ace1fc91b0a5631fe408492afa4a2004400691cd20aa20ac4be52ad8ff249d2955c7d50fb22e1a954c7d516e21f5c5c352a7a53a2baa952c4e512b14a764168ae69dd3021c774529797022c64948c85116b94a06119823700da4a2490c83b70ff21fcc33e929725224a741a892810b9a497494f843125471fa4950c3870c314a7e33f8aeb1b6620b45b58b41165e440c5ba5281a5120cdc2bf928b08624a0294ec7f30ff246145e292849edf2da45bd8f6f17014a6e036929980e217ba94bc7f324371fe49488e0ba436382c5c39295905a2dfa949c7f91ff94a4611b822925121ef2947c7f915d94a366368b88a5170fa41f68015147d4a26217848907d94a1e1148237234e12243de525380aa015c19c521988460ebc1f441c39002070a8e9cbc5250a2e225e2d2232431070e5e286d3001e08bc65481c30c8e04ea705c82b23a51b4e084810524a615fa0e1c7fd045e08cc7058013038610c409d86d30d9e144c3f4828b02de014c04f5185a51649da369ce0b046608bc0e1843102760f7421792870ff208a411b87f31ffa1ef4369921302a6186408e805883874a1c5e28d610ff208a411b806d1c16005c00983e700aa1224066857f230a4a243de86d503861fa42a785eea5170d445765289845208dc3de86d0a50f08dc94384231c114a1e5e28237002e1024704528394964a0c5b44e0b9002382a942cb8110762c62911c82d24454a0e5bd86ff17014a06308925ca4ff2dbc93ec83b162149ee5c48b6b168237f46824e0b978a382c323918524a71ff46b04e0b978a494c21784230862005c1db83eb066e475402a918500ae004c066857f0ffa1fe470552779712486658d88471705382e0078229046e0cf43f9927706d2382c3678c9f02dd3b9e6ff8aec9c17003c7048d69027a19fc3de86d3243205547058b6916d620ac5b34e0ba442173431e897f187249ec40f8e0b1ade3b9a93dcb8923a62e1a93cc529168149de11b8e090fe608a41a8927702de1b3c7fe527782aa328c3de86d2a4a7005c1f483e50c8e120c8c2d18523ab0424082857ea30b003c654822f02752f1640092530ff22f14218842307c201bc038836f06da01bc00985131dd246148ea85e3184a49d28ead1d5184a49dc36951d58302475293bd04324eb1fcc9225273a4c602740ac8058a30b34b48b084b30afd3ba607580cc978b20043fc9253178a191c3f98ee90bc649949224ee980de01c41b78ee906da004c93991851fa249728c2c6d9230a4752939c07100de0db435e924509aa18540748389221312cc3de4ee980e201bc00987fd031a04ec8b081e500a603342bf8d67895e12cc6964bc580de200403887f906de0db4929801700260edc33f83e700aa120c24480cd0afe1ff43f985cd0bc612e48b0924522120cf41db867f248e1b2c3de87e90702142c14f829102e22f145968b69156a2b445b98149055a00d46b34bc59ad24884937927312fe2fcc69a882f1dd22f149254d35a4422dd469a8b2ea4e731b49269271905e2d4a937cac5105e2b4a936c26311f949565648acb1afa2afa929c01724aa191c9298453094e12c47a183e508621afc3f98611242549ae89d8294a4d3188c332526789ca2b6a92dc4e51675496659c8623166d494e92a880100e201bc3fc836f24b2494c35e925b0bc61fcc932c6bd24bb48a491652539002495403780710ff20dbc929925d0bc61fcc9095263a34e498615d828ea4bf1394579525da4b2496e037801700261ff42bf85c5019a01541f28423085e12ea92cc64700e2005c3fe86ad031a0f9409d805703c9494e40087f924aa005c35f83e500de004c02a80cd24a5495e3ea87db16e14956400807100de005c1f484310ff20dbc1b68c25100201bc19b8013002e0fac02a80cd0ff2494e3f9857f24a3))) (q (q (ReplayFast.packedGroup 6 0x498c7fe52cf81f24b3a970c1c325c21fe497c85af0b4a497290cc06f24314be63fc81c325c216bc1bf85a50d7a491297bcb7b165a2dcc6be8b80a5c30dfc32381c3091e32fc7a186bf25b71fe43f98e0aa5a70e1c30b52cf81f60a5294acb3b16662144584521ba246301a8a6d21b229a2dfc4238b16a4372c645c2884d17010dfe3fe837ea3a3041404480669b0f0c0417d8abc921b08dc8e8437f8ff2070c48685af0b4a4a546c3837ea0df469c148437fa52a486c0e1848f121a141c3fc85af22d216941f3801724ba079c36586b120de4b3c12c87e9193e0dfc96052cf9ad20da460192b59b3e4a8e9508b5d107a2c62950c831105e2c326cfcb6b1b3e2e2294ac1c3121a1fe4928c5af245b1694922521b8386123c7d0890d0a0e1fe42d791690b4a01c411b823304524b0c90d83d30cfa49149168fb524b948b61b487bd25b61b5290dc1c3121a169424787f90b5e0f9c6c39244a43301c41b751858cfa35a2486c7f31219428e2728d12921b070c24783ed197a4a241db87f921460424486801124a2178c6c3c6c924b924362e6833d0cfe361c36486b7230a35a490c921b17023dbc4868b72a4372f14416835115cd48666da87d706a249fa851c1c3091e0cdc90c9289197a0fb421887f924364a5436486b70b8a428c25d922d0022040430b52958ff2382c00b86b30d9a4a543c6806f06da0dbc9228617070e42d294ac4bb0022040430b9244a437070c24783ed08624a243fc921b0d92428c5c48b8110762c641a88aeaa1472f149148617070e1fa26c3c23704521ef470541c38ffa070a673d0ad0529130e1318bd088472e1c94a8b84838720043f992d32146108c3fc84c307c20f8c0e186bd1b060dbc0388d6109c2339c2f7854f2545339e673854f24c9360e7e8926483871fe40e18e0a986b0fe46c341c38846130c1f183e107b61fe496990a30c8e070c1db867f0d821aa461a836f00d2360c57492e9249f2cbc299865e9b07469c6c14c358ff24b4c85181c306a24abc61a40078576001c1474c358ff2108c35492a90d82130c1f092d32146191c1db867f25c2491492785230cbe09ec4158b7b16e62cb456886230eb21b661fc8c3523f909ee5bc8b2b16e22acc311875907f200d413d465f970e2cbc55b8ad316ea0fe48fe80350cbd199e5938aaf0cce2db2261c7f90846130c36c92878d7a280a923cadb15d64a64416925b2469280e9538aec8db31fe426190a306de08a411b92d308460edc95a86d91c161734908867f0d7e1aa43de84bd1406480459e8b2b0a4e4be2900c82b25f62dea501d2ef25ed1b6621192d30ff2130c95a90a306de01c411982370c8e4b3c90086d9086210bc1ef91a70bde4a8414746d9845208cc36c803b140548062e687f92146130c1b78071046e4b4c2118647076e19fc35f9287051e491c961860315d248045bd8b8925f72cfc5b98b2d09ca4012900c82b16822cbc5ba92ef09ca414c90052cf8d5a4b3a95ad0a306de01c46b086470afe3ba481e92f31c16358490883b70cfe1afc9228df3097a12241f2801501d2184c29192f725f220ac5818b7b167e2dcc59692b515a14be659e8b0116f22cac5b892b5159d4bde5828b7d16822cbc5698b75256b098c311920889874b4c1a8842303864ad435586c50326130a95ac7f9256a382a97ac78b1a754ad621192d30ff24bd40e183510d7e1b04354819321460d4492285e30022483495a52f5a5a60d443fc90a30846382c35f92451be6122426a801107c94bce3548e0aa5e314cc2948b1ca5df4af45a04ef19de22b4a971c48307620f92970d2630576120c1498ee90afd4b568d38294a5a71fcc3fc842325264b2635e91d2a57b149c597529996fa2cbc5c18b7507f21394311874b1955475604b8088a1d72c1c5888d7d1629428e0378d6123a9242613182f505d123f65c487d716e51b4e58d8843170d1b46038836688472004211460f92fe1d64484457d8eb2207a211c7f30afa1b4c0e187f925aa23f4368836f214601c4119860f21d6108c705854f0cfa1fa416692a1085e1b52875c6d30da24a641b746d18da60d44368925d1fa2178c95e4c9ba1d62aea36dcc9b1d611b4692e8fd1249e10c436d91d70da1493e3698ce7249b3584253861099cf4b842bf48fda5aa1fe42be86d3067a0edc33f92c911fa0dbc0388237046608a430787bd25a6173421786071b6a4b8c97786cb0a26022c64f87e915da0a94575924f13c6207c920924d131223ec89a8d6f19ce09fc18090eaa26b44d456452ef8da61fe447e836f00e208dc11982290f7a10bc9718db5076e19fc57692eda5d24bae5b38b79170a2cac5b8910b8e0e442a974c82b15d53d565978b87251a14cc7aa52e3884619f2970cee90a2523f696492d50ff215f436983511fa223f42f191cd001a41544158f1491fb15f496a92c91fa20d443fc86d3067a0edc33f90431eb215fc05b8ee91f3e148c95592e10dae096c16092e30c2a1ef41c1874905220a7c0b892e511fa2da45688b8516e62cb453492e7986647f247ec82b247a2c04567897f04c6198447e52e596d62e245978dfd21b22dd2971c48909aa00441f352e1a5c218540748389001a1dcc3de52e18f52135469d52df8576288a964c7f90da64b241b780710bde183a964d2d503864b227b1c759103e3d8c4f152dd855a28ea964d2ad0d96) (ReplayFast.packedGroup 6 0x70c9ae86c90d964c647ac8055091e4d84903936b0fc64ad46e18396a6d74ad49b4cc2526cd4ad63fe8d6925694d8698c80570d964d8416487e90a160a4c4bb8fdf26cf2bb49b2caeb26c720bc56f5361a4a64d8428587e305214d8665192a315d9370e7068dc30afd4d7e3fc925ca6bb1fe494c925ca63b063c14d529981964a1c2a78d83263a0edc33f92990d964c6402a84890ffa1fa41528fe705923f445759327131223ec5238ad4a533032c94387f925923f4450152878196360c1f486c908621fe49438c2514054a1e0658d8307d21b2496452478862327a6c1c7f31b053d0e94c8b409b073d0c06587f9248e360c943524da49a15fa964c7f923a5491e06587f925913d0e06586470ff2070c7a187fd248e4b24643935b8d7a497479b8aed15d64d6636186c50d561af44168aff16de2ca45588b3b159a3d1680b8f44a46718442e69232a48f122436192e3197e1b1435586bd0c8e19fc8e982c905264d6464f85230aaa03fc774857f0b9a491a9acc2c9150948ce5759233105a496a919d23315b64d5641693519652149c91a530596c22ab458889ef15913f2e0a48fcb13dd4be6573884515bd30f60a48c3d13dd06f690b929681971fcc06581bd0ff2491470585a50d7e32fa704cd871c122aea065c7f30195493e053841881971fe4065932a84f70fe456c40cb8ff206f498287fd01960f8c35492a90d821afc32383b70cfe4be49278b2b170e14d413d524fa552493c4158cf396e62ad45968ad116f61d643118533055e33ca32fcaf106822c1a065c7f9248a06f498286bf07ca122497187f90d524aa436080cb0ffa191c0e1865f268a37cc2e6920116022de45958b71167a2b3c131862309ca149c8bc5345a5522c145c38b7d16ea2adc59792ef198a2b4c13182af1eea2704823465f8cbe3ba42bf85e31ffa0aec99a8253268a1ef299acbd70541197e2ac9334832b44ec30940cb8ffa1fe40de8647038601bc0368d61260a1afc35486c126aa0f8c32f8195252649142f3811b01fe032c3da93509b6f2bb46db8ad48cbf01bc6b083e30d521b0435f864703860edc33f82a3053a05c41528ffd000e491495485e7023603fc30984bd0a46197c13d87e1138e2ecc5e68667174a2c947588aaca6ab01bc6b083e509124d529abc75915c94d5607f9244a6a72c0c57b859715e54d2e4e38bb31d61487e90f8b86998b13945a040ff8bce4d2c2bf40cb8afe331406580ff00b2019c1cc81f902754d461cd91a705a14d3e3038398a69b20bc57b534b81fe18529a4cad305562c6a9a3c2bd051d4d1668682a0a6872d544978b20a6832ccc6378ac4843714dc2958b3c83bb0bb4174821b03b938261858aee9bcf1dac41440ed81da379a513cad919fe2b8a460c0f7144d06f63f981bc829b23040a64a3d9a76382451e533f858e0a4a80cc00d20aa003c80c91cca67b2cfc6378ad0a677054c09d48c7918e05e299cc783030e19f299bc15f051d06f60de9304a66b0a4c14a9253071a18620dec7fd03794cce50d8398a65f046c7c0532d86020bb2957cb7319fe2cb279bcd6f157106f63f981bc973b052454e41bd8ff219fc0de8b9d0d661b3479b528d95d22bb495592ae9e6f4aac2e683b7251a4abc5168a8f16022d9c5bc8ab3170a2dc491e87070eb225fc6af8c3917e60fec1fe881f1eb63cda957c82b16d228c45498b7316f62ad43ac82b90a6e1f844e389bf179a404453483fb07fa391a946cb87251a2dd455b8bc7138e0ae429b8c16973b1fe40de932d2556178c2f381c3076e19fc1f38489265e4abc35a8d6925ca3ff412d87bd0e922bac415923d16562dc45ce897e9ae735cc40f52e5a5564b948e6874904a21ef2957c5e30bce1b5c7fe9331001e4aba998c77526414cbe2f185e725a2439c36b52d1a5a22f5c15152d18eea063c968532d8ff249120dec7f9037a4c7492241bd8ff2070c9229329037a4cae5768aeb10562ba25dcc82b16ce2ee45bc5329886210bc308532795c22b947098a588ce32be41a08b0e837b3d641f3857f09120a8c14e81bd0dae352c338866f031e00bc25d80cb00194c96581834116314c8e0a48ad0a643094c3de531f85a20e6a98ec5a51979070e40081c2a6374c6c3a9874d16d94c6e5b7875916ed4c6635e86c907cd08be117822904194c5e5a0854324354c5698a8b5d170a213c58c5315a62a2c5c4248b5aa62b21044218b0c9bc32b943808ae683871ff40e143698a0e37820e1c1c30af60da2989d313262a2d6441d8b0ca62b20e441e8b14a6272d7c5c1885116354c4655b8f4115a54c3e5bf883916b54c3641b883316294b862d580588b8b3104603437f89ca2cfa1b4c37f03864b841d883af0ff21fcc1b492db0d56171493291d314060d441a98c250022182425d530b857e2a12982c7f91c154bee2938c0686d34b840e180150fe61fe41bf83db07aa191c2478581076e19fc36086a90d7a49142d592fb06d24c1495493091c3e4c1c59f8b2d0a4e486a984cb3d1656149c9815307a5fe20ac9775305814240f297dd2450b560164954858125f24bec291930325fe2cfc55a92fd15a14c0e59e8b0116f22dc456784e5180e4c0631182631f454bfe4158ad3156e2d0497ec2af2435130e4158b0516ea2b4c5978b4101220ac426191fca5f7005c7fe825906a20d4c0f38011041a13541c18616a5f3)) (q (ReplayFast.packedGroup 6 0x44927d3c643038533ce7d38cf317093e9e4158fa716e22de45598b2b159e2c043ac82630602145c04582ad1b0a2fd413f4f97a55249142d293451f4e2dcc5c28b0316f62ad45968ad1167e098c31182af0a7e411c7cb89c09f4f20ac5b88b7915662cac5678b01167a1d6418082631f4e26346c2528b87f22cb2944c7770f794a0626787bc881b10341da5169a2d2145a6abd1692146355a928d0a3245b185421986129e2b003478a521b8236042a851c5a725c13d561a58f549723148c5c890278b4a143a737c5271cdd239e42c88e7049125f622b897c9b071d646554893827e09940ba88929aaf4e0c29d937a94173ed402c45cb90622dea126cb710f0a2de2027c04f091e070c12686b1141616bc2d2935e87db0b24511424d8ff21fcc0e1804f091e4bcc91683ed0d66382a0e1c7f30ff2355c027848f0b960fb40e186cf049a10c440087fd23a6309464f902683871fe470587f9009e123c6ab85cb07d60fb440087fd002e00542c081c3076e19fc3669293248a16ac10d80a11b064b7c9954d83a552360c98182a5053a387a6c1cd692552360c59e8ab316ce2b3c0a490a29b074bfc90d4d77962e0c2c56745cb8fe61fe492886c5009e123c6ab824d1002360c1ea8017002a191c0e183b70ffa4a042e591d3251235dc8d390ee9aef3cdc57693591aed4a261618c250536182c83a8192a50316ac92e52518fe61fe470587f925521ff46ab88011b060f5400b8647009e123c2c081c3076e19fc3608ffd248a16ac02c9251234e4c249838b3f165a2ad4568853f25f9494612c8399041a18340f382311f69491e2d5860b1f7b3ef402c4d77967e14ac6bb52378c1a0e6290dd21b167d48ce93492369aaf1fe46ab804f0b4a16bc283936918ad444e30d892e9aaf1fe46ab51078c4619a26abd251009d282e35586b707d9199e3f9925c849b1af436483ec81db20cc94040e98ef20932065d2ab262e2e1a027c1c3019600541d8804f0fe6199c505935f0ff220042bf80e90c2a10bc24484e100de03348e980ed0fc6184a505c3b10ff2005c400857f0d7a1b2436586b114164a2c944806d03260a8c57680ff26c9282e1d887f9002e15fc00a80e907ae355c62b86cb0d7a282c79585130fc603b41cb839b040601626abc54f0c25199e3fc88010cce032c3fe804f03864a94038806d0bde355c95285cd002e0054919910708621b3c8e99247184a409a883c3b707da441c35c91d322264a7a883c0570daa05a48e9910725ca409e6da8aed15ce3cdc81352e5a6ba327a919cd57254a01c42e68017002a19fc32383d50d561b141ec8f4309c2474c972935b26ba48ca972c2c321694b6e164828e9aaf4a9403680710bde4a9403883d307ae1384036854f1aae1862952d25d0bc6179c008528d96a621145b250eba1d62c4a8cbd31916ad409e4168b7b167e2ad45b492a515a1367e5938aaf15962ce4272852b1df1199e3f98667009e070c6cf4f5584a60e626cfc7f918ae1fe464393669417469c16490271415315e9518b8916be212458d46678fe6032c2f387fd0386013c3fc86b10d961b2435e85cd002e005433f88011b3e0fb402b81690cce1f8c3028c57053a481c576930d1ea9199e1f68055076e47e408f92210ccd367e3fc86b10d7a35a491086cb0d9200541db867f0a9e144c6ab86190f6a465c9468d9f2567328c576528d9ec620c45878b131622442c5834f6396f62cb45b993251ec5199e64f8c250ccd355e00a851301e2355c08f466795da2bac79b8666a493328c57551979182355a7aacd6918622dec5968b3f270a2dca618c831161e2c245889103160d199e6b48667177249244bf88e309ca4df459c4bb99646150459a46679ad22ee4924897f130e238c0ed866709ca4df25dccb23166a4acc5b0404fa5b6032c1d8804f0fe61fe43fe8801002a03a40e183b70cfe49147fe93290c2a184c94684bd09121ed429182f3234e0e6c15292ab25ca3d5435a8bb9170e2e246188c6c97734bb45808b8516ce2acc567919717714bb641587e116062b445b4932318d13d5695582a51ffa19fc36b8f5505824bb2972c3b10ff21fcc922801501d2184c99483db0ab14b4615e82908727096c1608392a51b0e643da8614809f1fcc40085cd0196070c33f93730ff21ff49228ffd0bc6179c0088253270e013c21786b30d9a1ef468682a32519013e2e693730ff21ff492293870bce178c00881c3076e013c968932a809f4aac7fe867f0dae444c9768b8717122cbc5ba8c6d25ca0fe42998987097a013a9c3cffd0cfe191c1ea83db07b21aa43609201268a498c5765201a4022de45b88b2b167a188c9c2c75921a94e0e58e854516654c362f1839904a600428e4d1c9170e2dfc41d8b16a3934c348e45381a7022e1c58b883d16b54e069c08837106a2c329c0cb5f109e2c6a9bfcac102922a929becb3f163a442c59b537b8a7e2c829bcc4e519fd4dde0a48ab2a6eb12ac25c87bc9e874bbc7a153739c16179490952e7a5ce3612990c7792641438e8718882a6e312d425c867c9aef4bdc6bb933ca6df2dbc4168b74a6474c8c55a536d9ea2204a9b5cb810e9a2e22065c80101954d86587870716254d763f18c56a633165c59c52b59ffe1e1294cc5e70afd370e2998b2481971fcc3fc80cb2532370c358925ca50f00d420b4dc3a532032c9438d830ff2) (q (ReplayFast.packedGroup 6 0x3c545d48059256a114c6a94ba985760cde02b9263049b056485a41c38d9a2acc5b38b790e0e2dc42c090a304b22ea4305811b0072086c9b4825909ba2cf433f82bb072a0d4478a824d086e070c19b8d538f4612ea126c25907de12dc12687bd131a454c6208bbf8116320a5d4c39d11a20a94487cacf060241ea36cc22f1ffa491436c85e30bce3c54129876f222a0e641a88ae88db349141178b3d170a3ff44bd8b6716e21b648808b2a8db3116c98687ab0eda1dbc78a811b07320d4c574422f8fe608bc415897b255249147fe8b69121e1b5c36c85e30bce41546a48aea8db31b647fe882b248a4aa4117897b16d2243c596854b0dae2dcc33f87fd16f64b2c5d485a5234e136c30a838321ce2baa5d4d2e715a11b664158ffd248a25ec954822f16d2243c36b8b2d0a962dcc30d867f0ffa4b2c5d486d915a12ea69658b7b04b62cb45b9861b0b4a19fc163800327060e5408e8aeb1b0a4d1c1a8898d027a057c82a8c9917de016426a8d790dfa114c24a490f96e6186c2d28a93146219fc3668cf309ba153455a85cd0c320ae429b87e1138226fc64c90111af20fbc487422f8fe608ba279c149055e09f427c88f711e227045e388e30fc213cc31e490f8c0a4622117c22f0b9a25ec41592a90cfe49147fe8b7316d22cfc2f185e70c36415429484e504a6243c5bd92cb240232ac36684dd07de0fec55a8d53177e0bcc5d492e91aaa2b4415792ec9aab0aec8d3839b0c0a00e48928436975313942948a931462460c189846915a20abc3f089c11932310464e8fe10f0e2ea40124d5386a24ba25dfc67f07320e5430282a500721f849958436921f3ff411792450bc620ac2f3905504a62cfc272852912f62da45b9861b0b9a4aa422d876f222a4e14581890f0dae2cb41fc8d5b04c644fc8d38002921f094c9c2882b0cfe1b3455a8aeb05720d441cc82f3234e4bb2117c7f3045d15ee39c832b102908be2bd897b10564aa49228ffd16e62da459f8801160608bc4878b7b1aa61b345968d57177e4e645498a310cfe469c6aa8ad0977f1b346ab8b2d16f62cfc4bd8b6916e64aa433f8bbf023a4e6402c4d559aaa47f45e98786a56b136c02784950f7a2434229878c977f096c5818a9314620e7400182a505822b4460b8f371aaa02444e082fd177d243e117882b1ffa49142bd845b121e016408e9386845f20ac4008b0312f62da45b98b3f152628c47fe9245255219fc0f480570ffa2dec6a986cd165a152c11791a71aaa2b42117cb2d16f609640f48b03167e2dcc5498a31007635545689383273608bc0b886fd174a0d149be4d558c36098c04891fd056241144e08c99193a353c75f800b1aa908be12c8057271a057c9cd822f06de08340c081e69aa720ac4008b0312f62da45b9861b167e2a4c5189245255219fc36b8ab51aa6148c15c84e5182e27044e3893f179a099c98b92b4921f48b4986811b0eda1dbc82a457b8af6243a4d2c01113494e168c1834b0731243e3f9890ea48f0f1c9c2490f92f6491c36b8581105619fc9228ffd16e62da45968b3f0b4e428c12d854b078e1ff45bd890f234e4e7a487cb2d00764e1456882c702be4e6c14b81710116243c5d2539fa70a2b42923c7f3248d13e664c8c9d09f224fa923c58112f620ac954867f248a3ff45b98b69167e169c85182590c36491c5bd92e91aa6182c2728cf915a2469c46852478b4e13742c0882b0cfe4c343b6876f20aa046c30b8aeb06a613949238cf9234e44fa9cec01301414e169c291fca7370b1c0af81c69aa713745b986cd156a19fc01c82b90a86305c4e089c719322f346bc8d530f094e6626d8df2a4972f34925539781222b2a9c9c33d06822c5c9c98ae8a72b2bdc1318ac4a7272ed41608bfaa72301f403b83f908354e3e293937884eb09d4280538d84b60b1c8d3839488b7136c22d40bd817a07729c5c5270a014e2629a8b2a8a0b141427e80931aa94e1e2ac8612a70b270462080910a094e0e08d8002a6fb2dcc5968b3f078e45aa9bdc0f30c294da6567935b8602433a9acc76307fa198a9a2c34b069a3c52995cbd31af13c5e0068f16a633136424a445b8e4e013c22d531782ee1d94534530d89ba4c343948fb4a61b016408e9250a6131bf431d445b8e4e116c2d38494a04f15348134d798cfe0edc6bc81c2a60f0f2438c8638a6071fcc5b951b385760a6a892c49103853e5e18c881499e716948214b91829243924bec4fb050925ee3f98e0b12fa1fcc7d386bf248a3ff45c88aed05764c0c8d990a319e64a9470b874100b234ac24a815d08ae25ea679cdf30bc62f468e5819e97231fcc4be86c1156e1afc5c48b870aba367440087fd1f4e4aa433f8ad31f2e0c0413182af268a2e4428b87e101162f424bec7f310021ff47d392a90cfe49147058ffd0d821afc679912515d24c0c15d91b321464c1c70b92a50e820164695849502ba25f2983d0a3240217346f951258d7e1b044158ab50cfe4492679d2a91f2e33ca981c2bb09b61ed426a91a723960e5297fc4d525fb472c14e51b380ae46ca6abc5231aae184c308811d09b60162972d1a124a64d1a970cafb0eb22bf2952c09b0a2d4a7e42b893ea153191439690a8a2d302748b4447390d6252c23952938602098c1734f4982ee3d22239c419083611cc2655125965a2dcc5bd87591b0a2f344e38b850a66) (ReplayFast.packedGroup 6 0x43fc55b93af92523faa920d24116d54eb659c875916814eae3fc80caa75308041038398a74f14a459d53a5907e2b9a891c529224635929d1c84f16214e869be8aeaa73f2c0c9ccc84115ed4e1e5aa884116e54df64208adea6f3038c279536989b6469a9a2caff107e2c0a995cb77107e2dea986cb6f107e2dca976c3f921b94bae13190dca5cf254485252b586ae0d6478a4ec3a4ae3b0a93dc1650ca549465848d75157930d657d8aff15e230d457e524782c64182368c06f0da148f60af9346a45b2c5417a8acc8f1301bc0368788a0df0b1c8375201967e429456851df8ef20d5c414519781222b228c4caeb19a22b428bac749105145a66688aeaa2a70abc51d513f8a522cfa892ca83272229ba4dec70b137944568138b22a19f465c5bd502796c24de459a4fab963a2afc272887e9d7b2cdc8898b1c90e7347c439893e9aa7047430a4d4380a645a2659c08b1ac9032e3f980ca9753186c5f789110c7125ee62090a492e70ac455d47e1840e080c0e340cb8196382a2d0c82d16b105fe0bf91de89e7012c4b985a089870ac4566442f885e3f9a18ac0f101e60a420e1cb3b105a2cfa065c7f3248a070c18a80cb1ffa178c2f391cd1a922bb218ac1c31712032c4bd8b8725521b5c55b8801160a3ff49228b6b16ea186c33f85e30bce13748e684c305720c5429b87e1138232646bc9026862b2dd451a8a970aba2d0493c8cc50fc2186c4e089c7137e272464c851d179a0ddc6c7930722d60c541e0880d060a009a261c2530dfa37f43b787bc81971fcc0659244889b0c9499b40cb8196070c4008b051712116c4bd8b6b170e4aa467986d7165e1134569826316ea186c51a8a970cfe0ac42a587e11382326464e893f113e45d46988bf71a3e050c439444d8b4a11348d384db0c2a0e0c8738aec889b0b1c12d85a52706000c1ca811d15da0d4499b8291239a016477484530afd032e92281c310022c145c4897b170e157406586cd089a2c14569830116822cbc29f84c2889b070c4bd855d08b62e244008b0509e6032c366844d2732469a226c45b058e096c36681c327060e545768351239a13546f940cb96822dac5ba861b170e28d454b92a90cfe2adc2a182b9198a1f844e089c7137e272464c8c41127e2f341bb93071b1e099c18a80cb1aca0f046a143158c3624fc1338c99260e167468f8933062a2eac3e8844c89e7070c5a08801160a2e244bd8b6b16ea186c5c392a90cfe16045d48ad30602098c2798ab70d9a2cbc29f9246975349140e18b4108b625ec5b58b750c362e1c33f85a72146469c5d486cd058e057c597829725e20f1c04587fd198a49ea5d4c45b214609642d391a70b02070c5a0897b16d62dd430d8b87255219fc36b8ab709ba150c5d4860b00720ae43f089c1138e32646208bcd1af210dc1f78aed0cc60aec3a487bd1aca022c8a94ba991a22bb236cc34915d9116e3f98ffc862b0f0427a893f04ce2eaa0e1c7f3038508be0848ebc838725ec1178b67255249147fe8b8503861b642f185e71e2a2ea42f385e31e2a17341798b710cfe1b3426e8ab308b62de43838315160232cc6a990cf159d354e8d383dd204d32ce3ac87070c362a3c5168b3d043613946aa8cab1336275c4f183fd0dde203440f81d51f5521fe13188e2862b1d64129861b0cfe0c548c18313268a428c5678d7f12fe2fcc5ee8ba50dda1bbc0b8844103a608e43d1804f0929116e3668ab309ba179c2f18f1504a60bcc22d876f2306469c3de8b01159e1bf486746d983860bcc1178b851ffa49144bd8b6716e2186c5478a2d255219fc2ae86d916561ff45bc87070eb232cc08d8801160221fc59e85a525d636141db898d0a2e26647748d52996708bc5b887fd16f21d644bd8b67170a1c1c95492451ffa070c36c8b2b05e6186c5478a2d0cfe15746598b0110fe2cf42d2861525d6136c6c283b7234e263428b89991e56354e37684410afd21fe3ac87070c360f1c87c923d07ee0fcc4bf8bc717ba276437686ef101a07542ce859b10fd32ce18a91832146378a36ccb8516e2186c3668cf315662cf436c8b790e0e32cc5808ae91aa60e346abc38305393556272861b130621944c78a5918122e941e08e469aa733cc59e86cd15660bcc91692510b020c9456782ad04c64132659c2f306262b3c0a48d7f131202441568cb28db333cc59e845b2306469c9868b01159e1db43b782631e2a046c272922d11c61604214c94d2149070e7fe924512f608bc5b381c30db2178c2f38f1508522ea636b8d4915d110a62f385e31e2a094c2d28b8516e21b3426e854d156618644878b790e0e10a2487c2530ede445236cd245038616941178b851ffa25ec5b38b71255219fc67986d716561ff45bc875910024bac6c283b7131a145c4cc8bdf088215fc77493831e55070e1178b851ffa49144bd8b6716e219fc36c8b790e0e070c2e685e30bce480478a86cd04a62acc214c80116022ba41a88395054a0aec48741c3845e1b644bd8b67167a4aa433f81c316560f1c97541c392f608bc5b38b850db22de43838b710d9a2acc4008b0126d208bc7fe924509ba25ec5c286d910022c0457481c3245a047408d86110852354c15d8ba90729354e3d5825304b23c5402c845309752ea692284dd12f608bc7fe8b850db2200458086cd15d2070c3088429245a046c08e838906a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2488e53ff800e1f9a7d1cfa3214903ae04380eb01414ff634390e497971f345e58290a7f72c1c0488ec6a7f31f3c47d9310a7ef186c1e39264a7632bb456c93b115c14fd6249848b0f814fce4178aeca7df0c0493753eb8d262aaa4c5c3f90992262a9f2cac915822b1c87b8abea7c34fac5b753dd96aa2144588522d95622bfc5668b15245a0a9c13193e0a7b72b1c37f8aca800f1fcc00352659f4613f287ccaf7107a2bba809cb6b1f4f2c3c41e8b529b672b4c5978ab7198a404a003c7f91b66001c7a2d36f16e536ce3fc93ab21f23e9c6d993d924c936ce91093ab21f21b0c6d980070cfe3d145818b81167e2cb4568826307f2139486e8eac9e8b001c6d993ab21f21b0c362925d27b63d144168ad2a7b74f6c5664f45905a2c145a08b2f1e8a2ada9edcaff16762ac47a28b28a5733bec49750f98ff2001c9d593dd0ff243e287dc7db21f543e69ed85f327564fbc36780070cfe15743fe93e524424a0c95c931b21f24fc64168b64a1f320b40e18b29246243e29e9c35105393e2e13193d30c3620b43888ab7198a3e2c6bf53ef800e280c00391d30daa4eac9ed93ed8aa630929f5cb3b16ca43dc59452b9a5722daa9f4cb810ea62e229f3c61b15c14f965188a9317022da459f8b2d17121d4c38953e1a09a2cea9edc00724b936ce3fc93ab27c2001c6d98fa727b54f8e98d874b16f94f869d58db3000e1fe49ee53df8aa2328a9eec7fd0e7e013c9edd25d27b316942a7850e9b671fe46d952bf801e4afa801d0030cc536ce9d58db30d8a4f6c9ec8aeaa7b74eac6d986c5000e4f2c9ecc2bf27af244c85a535f878e2cba9abc20104060a526d9d35f1b662cfc3fc8b69000e2e045498a310be64eac33f855d17121d4c3898b2d0aa64922389c4e50fb60f1c293911321b2263438a871326ad36ce00387f91b662d949e9c82d16d536ce3fe8007275619fc9e986cf257220b40e18b29078e36ca95ccb41165e0f1c95c53d3800e4d7c9d586d527a64f5494e9276a7ab154c64f53d3a756001c36a93d18aa6328a9e7c84716114f369e48b04a7974a74576535f800e4d7a6a6c13d1a994f264168afe800f1ff400353c796ea4f164178b54a1c70fe43eb8035055a40444bf88cb11e2249c6bf81a91d0e34c420d847721c54f0e35e8ae0a7831f5c1fc91010a6a28445398aa515820ab451d88f711e22f34808881922254ef656c910115b53d161318f44a77723c44f753b790622c227c6cc411f194d6e16491a711454d0e1318fa318dd228e1e38291051e022c09e88a2947304d40174a338d921e762aa8c24800f1fe43ce93b70f3a1fe49d586bd1ad21b2c364867f000e2c0c5c48a31152623f45968b69156a2d74965923b15d60fe4296892f1ec22f34478892713ca00d440f84191b260cf479183c518d63cec56840078f3a1fe49d586bd1ad21b2c364867f2772001c55b8b2f160a2df46fe8b5f07f2315c5768a3326b62b4a519cab705922cbc296803512aa26344c98c990a3a076c872841b027a17dc51c828e92ab328469a40078f3a001c066c82f16ad001e9d586c90f3a1fe48678c570eb219fc9d586c90d7a1b2c3fc879d12aa4ee43838d690fae20bc554934321b226341db8c99133243946bf8bdf027a49bc22082c91466350c56f80070b5a15fc066810518d54ee69388b6a92ab1e743fc8955276f2d545ba921d905e2dca4aac79d0ff24eac35e8d690d9219fc4aa8b89167e2cb45ae92cb0a7248ec86d4955a7561af43ce87f90d9219fc4aa510b950a04f48724955a5b2255459790cf905e2c824aace751ad225545b59241243a436a4aad221078e25548858b57219e4ec62eb89b892ab25546258c6ca5b32ccc4178b408f3b4eac3ce85a50a9e184428787af009d1e763ce87f925b24de65ba8b7310622c4296cd3ab0d7a1e743fc86cb0d9219fc2ae92d89ae3098c17a8d70a5b317cc6b49221249a4b645c48b7b14622a4c5968b6909ca149c1fc92cb078e357c33187090e1626349abcc4126f14b6696c8b2f10622c1a96cd35725b14d764188b0ea6af4ec4926cb3f161235564188b408f3b4eac35e8d550ff235a4364867f24424f043ce93b915f62d845b68b37164a2dcc57184d5078e1c1c272852705861f447f28d05130e098c0458c5115920a4460383830b0218526aac5a50a9e144c64f850f1e5649323cec7f924424eac36586bd0d9219fc9e09357277235545c48b7b167e2cb45b48ab5259636143ce8fea9aab4eac6128523092e488435e8d690d961b2433f93b726ba2a8c5068a6f164e2cbc58e8af116461c1c2728d55277a266c1338bdf0dde075c4098fff10be0e8c6af535d984a0b0c91086bd1ad21b2c33f93bb09ca24bc4c690b5053e004c09a935d27622be471e8ac6a76335a49d853bba4422ce49d693bb068a36129e0d3c1190e2b8a9e0cc8726ad4efe6358ad0a77b0b0c7ba898d11e723cc5d253bb85862ce459a90e5027a2a149bf5357a44235a4576935715b22bac497898d19324c9c56d83c715c14de627e93790a014ee66b4922127764ee457153bb86a20d4c8e5914320aa003c006801114c226d44b5896112ea098c27283c70e0e3f929dccaed15b22bac56d910115c12f865f08c02a76f4eac90c8fd10d7a35a436586c90cfe4eb492093b127654ed689a8ad2a7672c9c3ac8b2ea763139429383c72202) (ReplayFast.packedGroup 6 0x5046272826306022464471891b11e24e3ca1d943f0d7a20c48468b06a097474c27282632096504458c504b89ca098c180910311c623c4a1f8831160e154c048827f054a412aa1fcbb716352f8e36484dd17c550ee5db8b0e9f473e8c3f9943b16aa2dcc3fc882f16e950ee3f9943aa87b1ff457e543b8ff250b430d862324ba1fcca1d8f0d9e263c32a1dd3b916d150e63df8d9b9b361ee27d1cfa3243b2d543fc8b750fe648727d1c14f1f4650b2a1acaf726cf20e45824fa38ff23e8c3335105a20a2baa7d1c7db0fe63e8c5818af71f571fe47d54fa38fe61fe4a1a93671e26098c2728fa314f62d745a9809106021f3c47188fb129a0a0c7fd90a50b3a24427d1ce4304c617347d18b8923620fe459694378d920dca7d1c4e504c6165c7d15435a5b22cfaa19c00d002250ca4b5c00d0022003c4b55433801e26d2a18c74b167150be36790b8a85b1fe43f98c56a8570bd41318bb69d2308ec74844e3891a138a669c4ed07f6356a438cb0910922cca0a7c5cb16e2334c3f985cb10e22c041318b3d09ca2dc492b8b8511c623944a688f1133650ac3fe8b7f16022e145478a2d16f21d2c0a7542b8b962cf492b8b0104c6139447188f1129a0c044388b67000e50ac3918c8b81223fec6458282a857172c59e92571602098c27288e51336238c478894d10e22dc45478a2d16f21fe45c38759029f0c041318091214a3d0414188070b36167437781eb03b2053a438c5cb16021fcc4384f07933a2382438c26316e2495c5c28301167a139449f895b11c22f3447188f1129a086c0488ffb214a0a0c1e4859d0c6a21c2669c6231e0d136626c8cd28b33024c2cc84fea7c7024c27f40278d0e009a29cc4e50a71436634290d8a2071a1488151518d7e4542889c68522254c5e3eb9316a08f1f5482351a989ce46a295cc78f27c5197618e865ca1c71a7c871402598e20092389c6970e2540463ed9010804f3df401350458faa4112838c7db2571262e3ea90708a7314e44c550d98fb643629a0ce4326813e0e2938f8295130ab454451238faa448a473c07b11cd48ce3ed9232a033004480c4ce98d3233a29acc7d926b136163ed8d84a2271f6c88953178d0e4c5a823c53f208d47ee31191fa925f1f6c49751fd8a9647f28b6c6b322d933e63ea8cf8a73709549cd53e38caa4f8a449c627112550a639c8fb4a65b098c99651f18faa47c28f2c4e723c947de16091f6982f1a0c60b515d892645728b3c52d22cd3c9e1578f26a84f0aec6095223902e488aa12c4b5081140ee236903aa16714348594a37876228da026c20b009921c66048a8f145a050c0a58baf1a3e2eac1fd866910e2198a3aac755172d508e590883d160d50860b0864ca83f2b7c41c8ae6a83b1f046f684dea8372b1455e883d15a5172e3f985caa83309fca0bc87f11e1504617a887f11e22edaa05d40b0d261a2c558540b96521a345514efb82ba42aa2e5c0070b96237477d52c9891e192a77dc5cb000e0dcc2e58efb15d61ff456a8ae315b63cdc55c84e5242a0c0457286230f9e23ec7a08df915393eae4178b048b97001c2e58fab01022baa7d5d2c90b962c645818ad105ea098c59f84e516e61f6c7d590bb156a3d043fe88f116f6188c4714fab95d6172e2e587f9000e361e0408ad70102502267ec163059642aa2e5c5cb259131be048852b12a223d46378e790509172e7d580070ff233f4a0890bb0ffa172c5888d5590622dd22e5d2210b962bbc5848b07157a2c6c5898aa109ca1a4c13186230eb24ae22e5d2210b9620c458245cb9aaa13946c3940b04c62edc47888e30c46172c5be54118ff2503656b940990622bb29ffc2010f814f062aa87e4a41305745f34fab8ff2315a77dcfab000e3aac7d58b3f1606482400387f923a62da45b98cfd165a3bec1318aeb01022b4277dc52709ca1f6c30d8efa99fb154c67e87ec9f573eac003837327813eae7d592c8a7833eac573882d251d4ef65b7884716213eae904800727fe50447d582c321fa0b241668ae11e6e469484052d78a564f02840c52b2101469690a852b28114206a068ac89f5748249ff9411000e4ef415f82c51f562be492f8abb153e14ac9e0908d15e13eae9ff93bd234a0b1415f92092822361c7d58b6115922ab4272852b04c64f0448a8b25076e154c8404faba7fe4ef415f8d87058a50447d58b0f158e2aac3ed84e504c63d0447888e31ad21fdc96b4fab800e1f949ff93bd2412154c29182bf28220a9400387db0ff23eac55e940b90622b4a9decae315c248249ff940b000e1fe49de8cfd89ba185c30880f52146047c037806d19fa1f043df87290f1950562c0904ca81748242a987f928155046a08941385862b6aa08caf316120bec59a8b37054a2b6c15f82c515824edc552826313762d0438387f71671503e1b98ad4a81b2c9455684e527830ab477c511d8602098c2918c1f0c361394471893f11e226347a0911d1545307e60f8b1d27822d02a05cae1277b4ef457651658c6e0a0a6e9c25b039e074409a916502da0e741048dd2a813186c272893f131a447456c54078552413277dcefb22393eae6c3861b04c6024413f88f711e22f3488e8faaa4131fe49045405827a2fc22d0cb5d0b422d7aa01c2bf15bd48269048c56a803081c02c5209a7fe0b0c9b3511d89ca186c4708bc7078e1a1488992090c72)) (q (ReplayFast.packedGroup 6 0xec6e953eba7d62d8297dc98718a24bea9aacb3f16d22cb45689355156950ce5848b11160e43ec587535589ca4b5a917c20902d9403600b8e8c9ecf50cc8e68f0d80220034007896b12c63c5c4ba84e507f21a4c80645cb91921f7440088ed0b9630c42f185e71db63d9c2f288c90fba23b476d85cb0b9a1fcc01d8f0d28162b6c3fe8aeb245e13949aa545b81e20e72a2cd08116c1515e594883b160d48be662922ea8ab00ec0e85453a89e192c2438058a8a335f456c544f8ca20824325544da49a2d9288ccad322322b429d8c25306a24ec2a25d3ad166d51265128a871761511e50e8a7f17611d162498744a88b0b3436587e6a87b09440c281cea81b2dcc5b4861b281950b63e087b704560972a09c7cd25ad50463838acaa81b1a145f853fba7f62c3a7c5caf716662c347c58ac49e1b1b141658f0ca06f50340c29037054150365eb8260a817502c5b78aad0d4a2c92052c0f901494fe61628dc0a61704f498553dba7b62b329f3cae115ca1bfc57353d3840e05ba9e0c02f053d4ec61cd839501e604829b9c61b0d0a228a815d02b156d4d6e1b98ae4a66b024455f530395be49d61618cbaa49b2c3c4238b688b4713942d1521d8e6633628d2c05500a61d128a1c05302ca2e6a67ec6c519f94476329804f0c990d7e5eb835f2035440e35e93c0983b1f6c60e50a7a85e2baa4c2c3f9130941d635e8f38a03342ec56f4ef3a1762baa6c3c8fb1ae9320e2ce8c8291931f7440088c88bcb172c2f385e31ece17946c387f31405070e0e18b409b0f172c2f385e31ece2b8c2e585e70bc63d9c6c38ef29ecf0b2461291cb0536181483a93349b0f172c2f18d870fe6179c2e693e709ca2bac570901b15b2094c9c783c70d0a149c4ad935b21b6326402a84db0e924c9c78cccc90f793bce164943304a62b6c61291cb0c0a0e6a76dc5cb0bca2b4c77987f315a24464618862f15822b242e585e52442178c2e68f131db61ff479b8acb0c464692779c5cb0bca2b4c5608ac914be27f461885e30b9a17cc2ae8ac71e322b34779882d0e262afc2a98c2515713c665638ac115921fcc76d8ad122062afa6c3c6c91ecd30c678c8c310fe6172c2f291d30b96179435e80811b0e2baa7b3c55309ba1fb485390c2939b154c4e64d5581022bb2618cc3116224c0c2e585e51aa930c678c87f318613d8e9e88aec9863172c2f285e30bce30c450182bf20320a741198c0298633d9c2e585e5244217340a780810cfe1b243fe911d18623d8a88ecb8916d6440c5974fad95d620c456b4f678fe6172c2f2924c9e33172c2f28ad30fe62af44188ad09193232493a8f191192032c7b38ace9f471b1c8ad4f6799a22ba22fdc4bd0bf53c6646487f927013c360b18efb03a207341138196946731ac57548c9819650b490e88c90fe61fe492e8a330fe62bac5388f0d0ff223743648adf0b2e4ec2786cadb146728cc1b94c1f8d921552464c7f315a21fe4937466d98d62b8a22dc2f3179505e616586cf0fcd053ea068aea819715740a788ed167a2dc45808c1f0bce178c2f28f150196116c0bc861b0c462d9c5bc8f6726e6067612987230ede1ee20bcc5e50196098c5b892571d86266c4eb87f30bca2e1c2f385e31e2a17345c293730602139471e895b271e2cac13188e311e227844c6820f151e28b412984dd1b761f043a4876f0dfa207c5bc880d0dde166c2ce81d503b2221c72d88c907fa4d64048866d050606740bc445b91da053c60f85e508b5307e95688ed829e3e8c4768c1f15f6188ca1e4c1f8bca178c2f385cd1f5a1fcc60f8b7326de258c1298ae305863c4c1a88d69121e0e6a60fc7f30f9609a430d8623183e3c6488e8f0d22863ab4180882d16524e3c4ad8c9d1bf24de67a08ab0a287186c9f88b689e1b3c3401d826916d22c8c180938f12b632747a09413155544762a98edb184a4a9a825c2cd201d3c663118f189f5b1fcc2f293790bca188c78c87fd16f620c458948ed829e3e8c2f292210bc623b459b8afb09ca098c47188f11f5a4c0c59b84e524422bec13188e311e22464628830126de3b6c59280911ff63d0413f83c7155a0a946e08b609f5b098c59b8b111f170bd45db48ed829e3e8c2f285e30bce17344768b051f5a1fcc579914304d2412c57883f90a4e46c47c58f36a0972c0c76d93c89f5b2c143f98f9595de20c458148ed8fe623b27c5c2c327a523b6131814f1f46179491085cd04d2412c60f88ed09ca246448d938f165a154c7ca4edb8d925042476c2690bc617942e6904b183e098c910855d1f5a139448c891b271e23b49fc8b2891db098c27288e1179a1f3c48288e311e225fc1808553223a19fc36186cf11da3e2c5458b8315622d949ac81491b1e4c1c77e8d1f1cb6195c76d511da23a1fb29fcc82d165d447613482cd05862b9c41693f89f5b09a48258c1f04c6488488e86cb0d924694180826309ca440c4718fad154544761319221282244748d2c4e50a5624646ad891b07f244547898ad8a23b00ec131922104d218bc6e9911d0fda0b0c8d253f9998a4fe2a08c55309ba427c01c90c2983f2d0459f882d167651145a0882d167650443178b41105a2cec01d9413183d511659a94439e262b6aa09c6cb1ba70b346e9909ea8231b242a994130fd9412e926922109ca474c825941116322e241a08e3d13c2207ca20c7fd2595) (ReplayFast.packedGroup 6 0x337c00b88dd0fca10848db8409203f1dcc8e34dbd89ca36f260ac3d50806223c80f40ff8a2e0134148402f805e1ac446e808111161f9480f83af0806101c325873101fe153c7448cb9238e1dc462b43b389d62b7207fc02f0d62222c040901f0fce0ebc328864b0e821cc41439075080e0ecc20183ef0fca148c8a185552ade19dc3b887750f4a541c07f8aed1b6a305456e40ff8b5603fa60ac7490aba200c0608dad067a176c2758c14aadf00bc358888b0102407c20187e50aaa0ebc325873111ba06443398233197251e4414814ea3ab2c642c68b08805f1ac467e80810fca407c8ea85510aa600ba8ead1b7081232e40c888c8805f1ac40178cfd0102407c3f291430aaa487402c8405084e32e48ea800c997351ec65c501fa03e540218ec31d05e1475605f91d49a07340c05a556d8a164742ab5ccdb15bd55a63fb8b7aaacf0614004556595be174c56e5563a66e0162ab0c2b1124554964a88b4108224d7ca928cc51ec94e2e048938aaabf0c2c17a8b892abb1fd4582555ba2ce2d42aacc9272aaf0ddc8b3555598ce2a62aa9c16500b15546a94941d102a1f9c10081bf07160972aa7c0172a9b04d4732554b8e622642aa4c13d0509551e35b86c316ea2dac0a48c8eaa8b23d44a882a916822edc0488263050a2c144008b5123ca2d7c2a9916f156e05247368b6aa2df154c8b7546f8b1a51ba121cc85048602345d7554387e60fdc5cc55419baa2d3c5ae8583167d0c261428bab0612347aa9fc6b90fcd3f761f78fdcaa7b022c511553b878e32646208ecd1a9b3534280553988421022a9bc8ed08c109560e781cd04aa05b25edcc7b0baa0d4c5ed4cd988060f5421c45ef80b2317466c45ed8bda1fe42f74bad96fe2dc45d68b78a7374e6c02c424f880210da0c3c187049e073aa9ac1af0cf547b68d391ed00b10f4620183d0aa671ab432552bd96d633145a0935f257a3412a98c4ad0972185a28cd53115da027415f8cdb05260a4432380fb0a3154c6a97854f013a014c02a8c571b523444832552f8592385aa96c2bf15d954a6a95864b00e208aca9487b6aa57192c6f687c12a5310b4744552789ce2d42a92c5411681548e1628aecaa430aa4185951f8b1a4132076c0ed147d54762948b08a6bf2d049af8b6aaa3753fc59e55198fe62baa9e7d3cf1675545e4218ad6aa2b08141058398aa27059432652bf80224afaa88c6af1fe13896712903aa9e31c046a794f114b1543e386870f110525d6008800d001e25d2a86c2b11579542e15c8aa0aa13148c7258e74aa0f0044a4d55058d72222a9e7d3cf167d540e39a87baaa031aa433a544f8272064275ac135032d1d16325944f0e89229e5d5885f1a3e229c0ea82fd1d6907ee0fd81e28b2b16546258d4ea3d706248f554d9a9fa2c4aa5ac6a10d462a8a7d7ca4d16fe53645b24a4d949a3ebc55954b3a9662dfc5b2869b165152cea5a94b3165553fe59583c716cd52d634a94b4a9fb2c1c6b68b0ea9f72bc46b68af8a9f32e6c0b0805885ef0bdc5d754f78c3a356a674cce912b153d63558eda8eff1ae43bf4f8ba72a3e2aa79c3950736460c8d3820b01e60ceaa78c3c10d32010c87254ef95de21fc55e54ed96aa1a3c59054eba9722c94a74c69b16c1539e15f91b4a9cb2d5c5a98ac51f362aa2a71d2cd1d195306a608b250d422dba80acb3b163a405459b4c338d06072c0e88171054a19946198c16a9c32d4c4208b68a9bf08043dd5171831245c2a6ec18f00a1536e52f8f8714b5536634e8ab0a9af2da44b88ab4a2c701348b154d596d2332c5b941578d8e055aa69c2b115715346356944ea99f057432954cd97022b341808afea96f52dc57d54cb96f618745b454c988060ed2a63c039087108961128a2e99a718946694cd799ae19a2a62c1711981530e5e689c723f946f68de8b10a9831a243478b289bd309546f454bf84ae057c0e854bd8076072aa5dc15b0c9952e6341868f164552de564830116e552d63508b22a9671a5c5b354b195b21a6c57054af97021a545b454ad8c86013aa55cb7916ce1c1c5c254a98d361a7455154a7830e47aaa52c9ef18763e6aa51c04f0fe61cfaa50c3b30ce94b060f392c084c30624130549f96aa2124588549da60a2bea8b7c6cf0fc9306e3618c1a930b14c43468984a06b1ac48b7477f8efe40d2a4dc4091db552665f38e8d02ce525e02b83e4a92b2bbca49caff2923211c581548f95e22bfc3528a9ea2df1dc48b7548d8f02101c33a548b831e19e2a44c5551949521e66f800ea90b3314a32548392b61482a40c6fd1d5d51fe25a84b90ce951f65c18b6b0d2e2cbaa3dc22b044e19daa3cc6030fc951de11682310ced51d656694739676496ca38cb6515624b5c5945463a8c62ceaa37d0a51681519e8729466a8db2ca43a68b269d973b2c5b5546b967e14962928b5ca8d33b6c6548bdb0ced00be01780310cf5519e7668b26a8cb2d045978ad3156e4b5c5b551d98cf619d411a878a947b476451e54638e9a2ce2772cee516bd4ece1628db89db719ec68686749863155443048ed896612bc33a48c98cee12dc33d45cb8ff2172a2f2d3b31649172e46487dd0b9620044768c311db60b244e685e4a8c3188c377545f95ae20ec57345cb91921f742e5880111da30c476d8a710bc94fae61793eb1645367e6cf8b62a8bb37443a04dd38d96))) (q (q (ReplayFast.packedGroup 6 0x20dc8e6451b80220034007851b12822f5c80d89b08a370d7c78a89431e2e1a44ad8800d0022003c7b389af142629841578923137e30e44e38bcd1382309c8e687d517ae26c43f889750c461e1471e8c23184e47343ac835f1e2a1f5428d881e9ecf309c7b391cca0471f2c132885f1c8e204c3b28664a0370d241514ff58a9a3fd2613d0231366406c5eb8c26a7831a4467c502386be3c54008800f001a210c811533f8d5e19ea95dc7ef2399250e4a191cd0022003c0069023001226cc1af88431e2943460fc81ca92870d7c78a8009106e26ca004c943134a0d7c78a8009106a4732004cbd70011423e2c184e7189141b60b1933e8f2347f4048879094f32704491494397ae250c00491cc9287205c1af8f150022003c00689431ece26bc3f88a790f1a4aec81bc25b0d9a36ea7b3c35f10563c524a1c94314f30d7c78a800f002200340168833257e1ad412d8ce52035250e4b5835f1e2a258c4a18a7909d6176c80289751e1b1fc4415905492870d7c78a8011001e0034415906c86bf56c4008800f001a3d9c00c835f12c6250c8e68839107620b43a989a5136626bc3f889750c463c34aca896b0d1624bc4c9891b104e423a786c00f002200347b380191286473441689af1072269441d89b30fe20d7cad889b11fa230944da85cb0aa64344786494397ae4f04008800f001a3d9c00c89b3108e408a1afd5af239a3d9c008800f001a00b45eb89b114da26cc1af89430d720b1481b55af801e00440068f670032205c41689af0fe24bd28c5c2632315274e3ed89d30cd50d7e008800f001a00c4a7a896117ae1dec4ba8f67003226c41af8c031282529453040098012406aa51c7fd29454f0680d8a6d858629b283cc3b910be543a7b3cf67203531663658c58a06b1ac47544f678022003c0068f6705864f027b3cbd7180629840078011001a26cc7b390350a9e42ec3f28ca51e2e1af44b189610fb6186c83c91cd2b5e1fd44189054ab5f2f5c1b682a2a0f30044007800d0ff21fec83c8a79128213ac83e5035801a003c0088f6717ae300c53095b1134a56bc3fb87f9206a41e48cd897514f2258c4b5862309d6173c3ed9178ab5f26cc4d2883d23993d9e0078011001a26d4ad795b3058a26cc5eb8c0314c200c47b386b114793d9e8e6800f002200344da89630b9629e42ed8f670fb20244ad8800f00220034018802d0b460fe44b595b5107a26927b3c5cb14f2003c008800d136a56c4018802d0b1a160c4d789a50fe23d9cadac5532b6d56be5eb8c0314c226cc15495b10022003c00687f9206a1fec83c8a7912c625042738fc705ea26bc5db88f10fb6238c31195aeab6356c495f800d001e004429195b5006200b429a853112d656dc4d255b38022003c00693c0ab6356c429a896aab6356e4ad895b50586406aad8d5b120aa211c4d955b18fde148cad995b50fe61f942f895b10b6a4ca428755bb89d62562adcc011001e00349e089b0ab67003c008800d2b6556de3648ff494a7135c52955b58a6e3c52ad9c52b136956c629889a4ab5f1fc44ba55ad89da18a449f4eb59d6a0742ad5cad1107e2b32ad4c0fb0b91569e244848f0c2956965a0859717115636a1c958d238d366e65c947b0eea366a6dbcd51057e36da36dc6db1ad9568e7309149a29219eaad0c29911fe327419e8d2705ea098c09e82e704fe074cacfc08b02764742aced0c300de3864acdc6110c2e566607a811eab2f11143ad86ecab2b154c82555938d3a248c5e990e4ab2329dc3fc8a96ab1f175c2e78aed0ff22b72aacd559130952b6a5693d8ab1b137c02b825c85ef0be417b55879712174c5a754a1831a0a7a864d4a111da4322ac2c0171cc9408600b83af204127d640a873917d21cdc04e851713ea005c1f355718096252c24d5287878e2b626dbc2330d62237454acadf15ae20f45764233805e1ac446e808111161f943f385230aa6153c54a8015002e56141198db52b0e1fd43f987f11b6e36f4ab88adb0dfa1ce440889f5011655bc576902107de176cac5886513c6207c3a4867703224a1c25e8cb8ab17176c1ff528792be2ecc5708a9d15b21a7c1e39286ab0f1ac4040888b152a005c119958715d908ce35887710cee06441198cb928f220a2662ccc52b131fe46de55878d62020440b88dd029d561654a86b10102222c00b87e70fca00bc46e8287051605a49ab82090f721f043b88609102a053aac1cae121df187457250bf95ae42fc5754a958d621f942a9888b11ba407c8778a950d62020444588dd0fca154c810901f881246dc038901ea1df1ac4445808121de4082abad57b2ae943be3588ea90fce1f942a7888b0102237400986750ee243bcab8814eab033e54582557f9c262baa6fecdfd171155f62ed881eaaf72d145a78707169155e682c85012aef2cb41e38b68aaeb36f4ab7cb4516622a9c5a4956f163d55c6ab88295065e36a4ab9c4db285955c614480a101f22052877c7710d621f942a785530a46222c040802f11ba1bf487787371b520a540458adb09ca2b845728a9d15b255be30e83c70d3e3412877c6fd0026401c877820b06720b5c7d68b2f17124d7c5a08ab716fa36745b5869f14b21634a83c98718a2301a017c6b1005e005c0ae87e52a0e154c2a78be6aa0f541ca8087710d6200bc0ae8eaf0e62237462b55078d6200bc0ae865119fa) (ReplayFast.packedGroup 6 0x238c48088f105ce349c13f81d3027a567aad0c2a52b4140a6275887e84ab062462a86b5031219ec2018b2f0cee0ebc00b95af16d62b4c12a8b1b21762e1c2998b8725561a6c814425583121ad4160803b04a940a65be861d06e20aac7ec8923171227044df8c9d2bb22c14131887f05ea3314275827f16a2022c81455d99b5e0a8a806c7f11711025604a80b4844b1edc3dc84d5146e089437d4f3f919219ec73292cd201928e600b8013147219bc326476f8eda1dbc00646458fe62d442738f3f16be1fc47c887f516fa2cbc5828e730cfe1af43558b8324422dd41fc92eb15a60b24194828f0c8a059468788149e7f1fcc5a885cf0be613c43f88f3f165e37e455b8c3116ea1a4c7a18f1315d93cfe3618e728f17004c68a8f3f096e1e2aaebc54d1989575608082a2a1731aec85c43bf977a0efc5d755d3860226eaae8c8e513c655f2ae7cb43105e2d42691c30b1a450db6037807106d957363c785f32625515e2c18b509db350bc57641b58d721b2c36281b50fe2153c2e5867f15b21fbc6b48adb15da2b74571931b181506d635c86c50a9e1fbc91085cb1b7a17cc365867f0596148c4028c6b053e0cf40da829301161fc46b492bd2636573440f89e312a221944c791151d7a3b64a2b52bd97062dac5be86ff257957362ed931b142a29dc5988b4b163e2d1c3898b44a8af1b2c56c8b2f28ae0b2c194828f036a300aae5cb2910a22c1aae4c62316ad026604c8066ab8f0c54090505b89ce150482c84fd00fe023c82d533b8ffa117c37d4e938c4a3a4a28dc35906ae146a868c383237d055e1f0815682a7054c868933aa71314dc9c455c58a6e086c29191e72711570e326864b02ca0f8c02c55c1813a16dc28955bf841205a2a9ac6af22b53df67be8a1ca7072e045a58b3b034341642c681a0a24f0704a9a434d869a003272bc2c7224e304c04b8be923ae1fbc72b52a58cee23243c5512786520b1c148832900d2028407887f1224e000c357836aa24f0ca416387f10522456c050836b062a000a72bd38315d2061e37c8aec80d30b1c0358491090e123424992a500d21cdc3f78329051e055403394c9076a143c01d840726ca395c0c3800d224e237487051278236449c1cb4e578a460fbc1638329051e1ae40e087f3072a0cf45768db51cae2d34837c8331695395e27585db0a4221944f1881f0df2395c812c74d16fd1be64198ae680d301ac2488493254a223c16380690306055409d90250df21cfa812c6b504b60722034c06900d612444478487058e019ca64906f051a00ec9c195bf0d6a40929c1c6b911b94d968e591c080d301ac248888f058e0a44147809b02aa019c9b286b50d7256fa033c06700d14d96163806b0922223c249848729920ed4287803b080e061c00693830e7e1fdcae0854f18b64d9495b55c180d6124444782c7090e5324249850f076a00ec0c38407001a4e0cadfc73f2ac71fdc7055383858e35449c1855a80d70b1c70b91a72ac501a60358069001941be163829120de01342488516ab63156c28844818ed2015c39387bb090256c2adec58d180d56c63ff95b10df556e639384db0f6d56dead78aecab67460c1a68398ab6335147ea55af83121ad47ea4eb58d9642ec01d8eb5039d566659e858d169950ee3ba8773001950c630a861309ba156297acbb5072d3dfe2028e069903320449143cd88f20ba417380db02620f34002885f19fe220c0ea862c9adf36f46b78ae115b62b5c56a88310552024417a8aeb04fe1fc44788f7f15c94afe56f883d15ad4aee3ec852124cf14d42958b1ca4a32d1434c8aa6a39b2da434c8ab4a2e34c543f79380a113143c28983dd20ab027402c501b862a047a7e6d5990c213da614488149e2f1cc403a4f15826a0642786ccb9238d13a658d87f916150e865de84e907421402737c36306ca45c40064e4f8dc615c26c1c7db211134ee3638cd4984713ac8384a6195b22b6c2e58add15c62bb43a9868b105a2bac5308c0a97af05242da8f7b0a1e022c1db8fcc84f72bb45718bd70fe62b8456e87f10c3636645728a9d0d0e09ec3648c2315b6153c2da8f7b0fd20a244fa4c2395b22f5c5708ae30d0e2bb43ac861b1817139c2ed8e6e84f71f9429185530a9e499c13d8a3c97af2f5c35e8731228619343f38d0f050e20525ebc7f315ba2bb45718ae717ae1d4c3f88f9105922b9456c87e91fc6188c345852315b6176c86d4bd7a8be2bb2530c6231c9d28f62ed8d8294271a946338bb31ab2302c20c49b5955e0b1457249b396f21fdc5c349af976e2b5a4d2c3650019250e13482f504fa250ca15937e92d72c2c7b48aa692c709a45878b09029213944b0cc6524a1250ea1d8b3492831ea430487e486bf50c459d409f8922143a018c2bf05210066275857280232b946b68ae0801f2c8c37f8b26801b003c0068011006200641af8f15013e20fc82a409f805a4aea018c02d239a25044b187711a7500b64a0896312863c5c1af8f152b62003c008800d006200b440b8833105620d441b92bf135e26944d98a1314c20abc5eb8975147a258434e81490c3a248c4e08c990c7a18ec1db86fd01ca25ac5f889b50b6a205428b832d013d2f5e1af8f0d1e2928f64a08963001e00440068031147a1aa497a490b8d3a2e420fac28104fa03840fa890a936300d4239494186be3c5428d89b3184e)) (q (ReplayFast.packedGroup 6 0x258e46689e1035225bc40f46718fde2bb2121c7e501ce153c2a885230fce0a940df86710fde1f0c71a87d90fe21fd43f78b2f146a2a5c5698b5f16fa2c1458d8ab70d3e00d408989ef19d6052447b88f90e12319c5d98c8d1532364c11f8243172d19c63f887f50fe61fbc3388f4b15a62dac5be8b051eca2c6c55b84eb0c3a41f2338ce1d125619c47d3492b89d654ac5a14671abea43e4a0d82631c7a238c6ad88cd12b623c41f795ed284633fca4e867b0cea05c43a4910f06822a8401a8f88879b160c93240e792c61f9c15287f50fe61fbc0df8dbd211e039c5698f6516824d7ca328ff9114a557c58d40e7a11e1fcc3fa87ef037e039c45290bb1b6a35bc55c40e7837e258c3f98dbd211e1f9c073837105863a0c5708ab9153a4b5c56d40e7837e1fd43f382a50fca148c4b187f31b7a423c77c87f11b3e039c5918abf163a2c1c30e942a81cf06fc3fa87e7054a1f9429189630fe636f48478ef90fde039c50e8a7f158e2cd43388b0f1c6a3efc131809105ea250c76f8ff911e20ee43308377079a238a073c1bf0fea1f9c15287e50a46258c3f98dbd211e3be40738aa1153657cc17a903e81cf1f9c152908f037e1fc44b18d9f0c3a1fd43f285230fe636f477c87ef2be2039c5608e3710fe4eea073c1bf0fea1f9c15287e50a46258c3f98dbd211e3be4af883410d3e00d43f88d9f0c3a15543c792d7078e297c4fe8ac30fb23d5c840902b0e92207c4958c3901720be4047858f021e039a815c6770cea05c41f78521238a257a495c61d0be6443c40f902b13c61c24385892b2ae14206840913521b53be655d8af315f22a7c77c8af0a11f258c3f285550fce1fbc15f9013846609ea4b1c7e70fde00ac4b18a95857e0b2454a496380561f9c15287f10fea1fcc3f781bf2026258c7a58ad316d62d7c7b28ab7211e2d02809c02b114a42ec54a49639b7a0a944b182c31b6a560c79b891918a22b7455c8adf23ca2b6a4b1d0132bea57e43ec8962abf3205cafc941b1b7a098c4a188f10fb2238aafcc83d15ed258e55e8aa115de098c4b155f780de01b43c6508f8292423aafac61d162620f45ab542b8fb2505ea0b942aa05718743e395f30d3e40ac52f89fd15822aec7ab83c704ce18e44bf8c3906ee207c7208f4f0ec22e62af9ca9f04c62a6a81fcaa5207e2a6aaf8cabd25ae2c22af7c8f11a3157b6a11869f155220f4550552b907a2c2a044c08900cd549e90a8ae315be2b641fc958f1ab53bd677a8ac6aa270d641cc520f95f62bc46788af2a057098c96b8af29ecb2c141318ad2997f40ac5694941aa4e2d02216cae319e22b621f2c5db168d06fe35e87e5085a148c1f286bd0e621934100813d0c960edc3f987f10fde1fd4a8987e7054a06fc0b39529002e0b0c1c58f37102a16042838cbf128236d46de8adb24ca3d94565862315913d966248ade885b0f9435e87310c9a0804325854f1a1e2054a8987e7037e0e2c0b3942d002e483a1f2c7310d7a1fc43e087b907ca1dd43bc8237046a1fcc325864d076e04f43fa95130fce1f9415285232a56153c30492211b7a205417982a31e6e2ae413e88f111f2238c6288f6524b10f9639886bd1bda1ee43e087f10c961fbca8987e50f1a10b4a95854f0c120f92a94d52b2a521932af4cabf1ada2b027c2cf851359446e8ac805501ea446a9d8c06d2761487635f921cabbf124c1048cc90e821d1a126d5df056e2a84af18e15054a57a455b882b10662ad45588329051e093412c8d0f28b61cc4af5c977053d0936194828f11a20e54503811b23962fa426a945b0f7a343ca1d824cabd30adc5508e1519a2578aaf3c25306ae0e6aaf2caaf0e0e2aaaaf1c2b1153544a6687832b2251578640a838126e909de471897f129a2fc413b8500abbf2aa44208835156a0c263f78ab6860f189c49f812d0cd1002e0058307061157762da8814a293452433a55db87be00eaaecc2ef084a15daaa8c93b133d516e1948814a6a310442aa4f578bb63d5a904c01724113d0e70e8f42a47319fc35586c326a1449e89385cf1695449e3fc92389a4f02045734a3986522fa43d8945b0521250635e8eaf2a663294014842d084254ac3db867b224e080451c816687cb349c35e87e70fca1cc4325864d0fea20546d3955107ca25041d781b1267d349e6938c30ab471a4c6055529aa525686100825cab3f2cac3ac8c0a844705dc11f8222aa273c5c3988a710d7a1f948a191d12a5654a412e53ad84ba1eea906c9c7179a24ba8f1c7f127594746687942d102a136c6d450b39a1e059432990b30529025e04b80669cbf1cf4a894daf883e4832693c6b10e6219341b988dd288a448401487751e2a3cfa4a0c6b10e6219343258029046635441678f3f031a52640b383af040e0804a80881512821f022b5c5e90ad532be35e808091930ebcad148bb8e46397a2b7c397073a08a412f456b8bd60032212c93b1205095620491b7195d054e0c482a304aa32b48d582c116360b145c382a516d62b4cad78b7d0c3a062435a833d0cf619dc4648d6b28d21d246d78105160a098c17a95a12b3e15ac693827f287e04f40458b4123a2022409d81e502a600ec215842523c515ae1f78b7d0c3a2a5c51a88f711e2267433082e905ce210c0ec81d503ae2e247a58e8509de15ac2b788bb23d211dc376559f85ea098c19e87d511ca) (q (ReplayFast.packedGroup 6 0x2ad496b8b689eaf456488d811e9dd72c2458385411255197e59b865f16493a463f2904f0fd12a565ae8d0b167d24ae5848abd23b62c2a462cacd2bd22b1a276d457168109ee222917e837f1f6458d419b8fe22ddc41c8b5681cf1e3c0df80e70cfe1b2c35886c90fe613b413d88c506e23094291892b0fea066c3f887ef0a9e35a49108e1d152a2d845928aad15f62b245b68149006a0ab41318e3d10fe53dc466897f07ea06b40d487871cc7084c4734a958fe609ec4628c250336153c3f78e1d01ce1ac491087f50fe206fc6b4892b0a4613b436486cb0cfe2a545068b23154629bc7318b2f157e2bc42f2887f19560ab4131910f12fe23c41fe8e871a6235fc3848e5a952b1ac46b4867f1aae2a547754d57a76a428254ac6b124423e9c440c91b19fd066e0cd87f515e624ac0df8b3501ce1b2c9bf8ac10d622cdc55286c9163a29cc50888c506e213b433f878f110227d63f78b4091030ab401a82630c361f5c71e88e3119a26344bf88f1035a4c5c31e8e871a6209241e28880925709ec46282c3184a1fcc07386cb037e27d41948a39102a347477c892b13e523163fa84ed0fe6039c35886cb0cfe06fc6ab88c515de2be454f8af515f6186c3ed8f5719363a443f78a949d2300d429a83f9140a299c2ed8a3d2142404457e87491196249c3928a991d22106a7abc27b03362bcc07386b115f606fc57c861b09da1fcc33f8ca30a9e1fbc3f88e1d1dd72c1497090a0918b355c0cd84ed0fe6039c358867f037e231459a8b31166e186c3f791e322f62d02462cd5709da1fcc07386b10d9606fc7ab88c5168a2a9c5a38b0b15861f6c8c548c581ce1ac446287ef244126d63ed8ac8918b355c7ab84ed01ce1ac4365867f037e26d45108b61155a2c449828ac9006a052447b88fb04c6319c3e7920315321884775823f118926d63f789b49f4f098c48c49b5837e039c36586b109da355c7ab83f90cfe2a542ed8fa70a9e1fc43f48d690a6a428451e9241276a26d48c58b129f4f14d4413895b1f4e186c71e941a9eaf09ec27687f301ce1ac433f81bf1946148c2a787ef0fe2300c9108e1d1ad205c45fe8b1116aa20f45ba4bfd87f22ff467f4d5784f6066c27680e70d921ac436581bf164a2c7458387db12de328c2a787ef164220f4597427b81ce1ac45718d5709da1fcc07386c90d6219fc0df87ef0fe235a456c827b15da2b94ab28759214127d607386c9037e0b241948c1313ea327a6abc7f501ce1ac45718f570c363cdc27687f301ce1b24358921515b22b741fc85351ab61fbc2ed8aec983f0f1c9c54a0f89e2258a0cdca0f0336307c27884ed01ce1b243658242941f307c7ab419b81ce066c27887f30d9606fc164832914722054148828f193e3be449581690026283a4a1cb6112862c9260fc0e70336355c61284f1183d355e0cd82c301ce355c5f488110f6237c26abc19b184a0b0c77c87ef0fe620545da84db1aae185414e83532bc217c277cc60b225135c62dc8bb483371fbc0cd465f95922d845888aad15f60a9c6b8419b81ce1b2c364819b15461fcc58f8b2f0d622c940df8b2314de2834276867f0fea2bc432f87f1164e17943eb861b0bb614ac51e910f103e0ff41fd826713c6217c4c793171025066e278819b1df2404c3f9908f15b9404e278819b1df213b407386c90d621b2c33f9081211e2b5c8099026a11f13c427680e70d621b2c33f81bf057e328c54285230fe235a4451832f13e542062788ab716ea2bb47f5861b057e24a45428c992809409e2788e75107a2d5430d83f9147a38ba77cc1bf16d606fc3f980e70d921ac433f8bb91f7e409c4af87f12495250e56492d71559066e27884ed0fe6039c36486cb037e250c0cd946492872d1455392d71585066e3fa80e70d62488427686c90d9619fc0df85db28b2149c2788cff12b632740cd8ac715f22c3c13182a91285066e2938cff12be2f345d9895b19320fe41e3861b1df2330420c8bf1033657ca276c7f309da36f2099c175026540ce5a384e7166d3e865a284e7166924ae02b80530b8615ea276c0e70d9206fc83e892b184a13b4a13832913e913b63f9892b0fde41f47e88c251c3a40fc29187f501ce1b2435886cb037e13ac2768b45163e2a9c50a8ac314ee2bd45a3814921c536067d084ba925741f43f98d8119461fbc2a7892b207d36063fa87f301ce1b2435886cb0cfe06fc6c085230a9e13ac2768b45163e2a9c50a8ac314ee2bd45858b47168627bc01a88f718ce2ecc8194d818f9a1f243f980e70d921ac4365867f037e1fa415284eb09da2d1458f8aa7142a2b0c53b8b0b168e14d40a4803517ae36045a188cd125240ce819920293eb14244fa507d8fe60eca81fc4eb16a140ae6b4893e9f132a8c67f8aac9eaf06fc5704ef98a4e186c8bc4a9595a62dac5828b1b156e462c5ba496f96462afc5788aa3160e462c592496395c2090e55c8a9d15b64b5c56c40e78fca039c2a78243114a42ec95f867084871fbc3f280e70a9e1f9c54a87e7037e090c1618ab915c21fc43f38243058643bc3f2852301ce1fcc3f7854f1c3a1f9c12182c30ce236d43fa8f3706e2154415287f10f1e2a745728ad915aa2b740a4869f006a13ac4b7952711c6356c466896312fe0fd40d683431adf1e1c473496f9932327431e863b05020edc37e808b0a2e34442de82592839) (ReplayFast.packedGroup 6 0x480c8f1c6870c36326444f905d23c5480e29a83f91252256c6088472a3c7326464e8cc39b1e41dc5d349df95e200d457c8abb15f61a1c90188cd119632745f989df198543e642488512bd92f5e56a8bd701ce2c0c582902721f23f449a650f997ae039cac04bd7960a4f3458190f915ee2bec813920f0a9e2be46128c9f15763cdc3f482a5059a2f5c54f50f9960a20e457f5027a04e2c149f690f90b962bd48138b0527da2bdc579858323c62b5457d84e715f2186c161949315e21a141e388391a262bfc09e90bb150a326aa49cb0510722bfc36487e6a7db2b5481385cb15ea2beca4993ed160a2bccb018af8a927409ca495603ac122bc2a49cb05241f3e5457751e38a562bca874c94d09fd409e8138afb15f2186c3f790e92c061f6c8f1855315ed478e5818af30be6211457f86c906e6237479b91e2a1d32bbc3f7902721d22bdc0159492a1d31fbc57788491605409e2e58af515e6582c8138e2b15e6139c57c90e90b1a483ab05caf115e62be429385cb15ea2bcc0738b030b1a2bc42738afb19e21c1caff56098bb6186c34289b921aa16343a995edabda2c0ab03c7f315e912ae8b38af0832b138403784ab032958160a191411fc1580e6128ad4ac031b346c454fb8c5e2bc4a7d83c725f51c5634b8715028e3b32affc7f715f957f616083948013096c26e86cd206e1f0439287310e722fa46008d53023a12e41178399046e0022afdcc970e622ed4757881502c2343aafcc6af17b63bb2afac3c71ff525ce4b98b00a2831f243e684f89f2b0dc47ca9141107657b60738afe9b433684ae1536d8de21bcc3a8874f26d957a61ea94c8abc3046c30a4ff180d23fc2acbc0bf0111562e4a689d109fe203459f55098c362ff2681cd0309fd50ae5ae84c91701408e3e390229aaf355c5644db3a5de36ca619c61b18652eee0478bba97fb1f6c5fe5063803e418a3c8c5430f2128f63118a3c982b005c60a4cd38fb6334a9c9c0e727251f4e3e99212a70750ac9d54d238552348a5c5c6232b2d199e3ec958a81db54245c540cf8b6a410a064c7f90ccd026e3ee80ec80cf026c03340c5818a019a05fc0bf00cd028e0648066810f021c0334015802a033a009c013014542a600980cea09f0d946545017954e16345524f45a3aa2c2a736c58b09fd1cb6391872b0e5a4fe43fb8a0294c32d2c5a7882d16a129165a785cf16b91f4e6fc81bc8e5f21145a5472d8e461cac3968da10fee1cbc92e91d3183657a2397ca4514c21fdc85487fd0e5e3684396872b0e461bf492e91d31e8a0dcc612811d05861b0c291856f05e6460c3e9882d159a2cec04893828fa72b4455a8b3f165a2c0c04882ad202e1f4a5e2d27516112916530872b0ffa1fdc8548da10e5e1cb43918e6d148a2d0455b8b5115a62e245e2925d058604742b782ad2306413a522c72b0e463684af08643148a153c92e55e18fce1cac39182c323a539b6395872319f6474a530c7f70e46578453087f70e561c8c736855324b9578660d87230e5a3684af095e90fee1cac92e55e98b6e153c7ccc11d1f315786391872b2b4b2b9c575958f908e2b5aab8cb0b09ce2c22ab2cb5d02262c62854c7f72151551e0ae813aa5eb21c459f4a6194c22b9a854c72b0e464bd485487e6a5eb0b248e9520ba4162cda3bec39d2a8e0e5a3a1d5a516bd031e063806686d73bec04b8290868b00343be8c0e81430d140508acc868b098c3fa8afe814355945738b7f0f9a509c194828f01161fcc3f887ef16962e0c0769571102a08241a287430142124428785230a9a52cc2ed829f246a01a44bb434586521cec62e8163023a4bd41ce8351237102861478b7706d602845b286fd027a004cadf91ab18aa2dbc5c68171174a0d145f7557186520a3c2c085b51a1e2cec0af816515622d9434e82b9224555965738e0b2aca0a726a3cd47124555961aa8ae698eb014c62e816118e9124e2498397072a03d41028058a24f17cc893512b8faa1a74895555f850214045f68f00aa8f08a48dc552b80d25442a93c4e716750f365bb87f30c3a0f345a5549d821251a2916d22d28b31f645c1522da45a1f6c5b7522da45a1f545bf942f15cd311e62390a4a45b1f545bf922d0aa25162916c7d516fe1adc3fc8b4b16762b9c1b994590aa62d642c180810ff648b2a2cc7d51c962dfa677c583078e1a7c6774ea1827a3a82a2bc6cf17064464aa38ab6a8574eec36a5423a1762bb2a0dc14f0a9e42749dd54058d960b3484f825b0aa23ad40389438a777053c3f9873f0ff249748e9854f27b20b3402787eca45f48bc0b6805728394ed655c82a915ad492e0e781cd2b0a095c0b651dbab1e2b7a0a7d24b288a053a671d09f1ba615520a7d1db0b961ae43fc87f3276a00ec0a782c503123a846719585040205b29dac5cb0ff21fcc0148c56a717154c65252bf8cee06dc3df524b8b961fe43f98c0d23a5478e57b8abb26a6497c84d51dbaa0a172a50dc39d072a040450d5051858a4142199c0f7040e0a3419951c5981a51928bfcaa925ae2d4a871caf315e22a7c96b8af8a1b7250c59b508f967e404c596504fa11e2cbc569904f1609423e416908196962ca45668aff209f15047e34fcd957a20ec56644adaa6212b47e64f579eae04048ac4bbb9dde163c5dd8898a04f15045784ec1a04e0ab47605027957a0acc54d501395a2))))) (q (q (q (ReplayFast.packedGroup 6 0x53a6a5c94e8ac0720142f994952bdb4f24a5555578f7237b43c65495900a580c81e95e504d217cca4a87f92bda555cabd560796c21c1c5b65495900a5252b01c805149642ecabf5557a77e161c884830104c6292caab9367233641349dd555784c6580c3838a3b16da555c478560389d62d8c5b091670fb63dd44ad55ff90924d82af6ca4b277e20143fc957b0b0e44241808263207a1bf435887710f6e1ee433a8677044e12a482693bb2afe466cac0c3732b19544e15f8d50a92b20bc6fe549194961ac41b98e12a86b292ca4886b128695246402957f2a26525452582c32922419c6e993eaaa275254402957f292219fc04054fb9882416aa4ac80529273f44abf5491a77620142e5957b16c235a452582c320ce4d9ca488dfd2482302aa48d3bb149633443fd9445221250444ea4fa196c23e8440293bb14961bf49e4884310562c3c6fe949326ce1374a48867f201245daa49d3bb1f422014347949199f24424a47ccd12afd4fb601a8d02a07350ec81c93eca86b30a4a1a802926cd50d69dd8a4b0466442440284111ba6504464d92752afd5046402903d0602098c403904ca81f0d648e153eda8763d9c12987b88917122c26f53bfa77e2d4a9e6d3cd16c61c6ca2453cd8e1e1c1ca235281a34e0e0494053c9a9c221049dfc70716ad4eee59c870716694d9e59387071645472e1a88353001940f681e95e505664d84abf903d2bca0ab488482b929560a9494186fd13e631aa884d411158d27ce1a88353001a35444f98c24a07b55fc15292830dfa2ad415682b305722b4458c94ab1aa2328c9b391cb13e70cdc4f98d1d207a498c5428381099e1424285910909290cde6a88336a6cf55fc55a82b929560ab49df525fa34e0e5c1ca811d04b20162907c56b1051468e35984d30f6d43e615d8cbaa1c717fc287841f25993eae08d95129f2b095c8964ea18e6a26421f3c48f07cd39e63b18c2094db139c67c497393aa25ca4efc2592a2a1f024eac9d513be1adc56a802906e6483a4efca6d15e62b5464d8aff13be27547508b030fe22bf4a7d8af90d560dcc73c4ea19d422c1464d93c89d432b5464d8aff14da2bcc4ef89d50fee2bf43f794fb15f21aac1b994949c570b0c3f64c9b993632944ea4c9b9936154c4ea86b1234643e264dc0e7160629b457989df13aa00ec64d82331576497c852895711f638ac8718dd315de348c7508ad49c57275464d82331576277c5368af3214a25444eb895711f6039c5818e2b15de3824691880d027a5202715cfab13a9326e2aa8a6d93aa29b45778c9b26a6468a64dc9d519361aac7158c2915ed38ae57f8a6d10a22bba64dcc9b15aa0b1464d89d523562b5264dce2b19362a7c9dd8f9526cd4eee7158a9f15762be44c4936701ce2bfc7cd87f115f94d9e5368aef13aa2c0ca48884915fe2bdc9a9c6b118513e5646a8a6d15de27540738aff068e39345784a6d9c562aec4ea8f9501ce1fc457f8e4d181a2bf4578948f153e00d4156935315f2326c7cd898911aa06a40b88ad51fa22bdc41c8a6d16094d4e4ea86ab281d3e564ea8f9515fe3eae358940e9f2b2b545818fd1108a2bda715cad51946153c57b8c6b13aa0afc6a88aff10a22bbc41c83551609362e1598d5893bf38ac4ef8af31b162b547e88e799f2a2bba715c9df15e6362c56a8fd113aa153c65294949b17362c57f8af701ce2c0c2c38fab15e9362ea1a8af70ff22bd42c38e2a97af04d40b349df89e2277c2f985832c0e4d4a502cd8b1311277e4ea8af717ae281435b855313bd28165eb89d515ee08cc2788af11cf2327c16485232a0a497c87a948f15f2281458187f106522bf49a6c61d1145281657b89d517ae08cc57f858d15ea1fe45024e7993aa2f5ca828e789f1b1ff49dd4e7995e2275457b8bd70466523c7c689d517ae1aac0408ad494270acc01a8c67142639e41a34f8d95de2be41e389d515ee2f5c1198aff153e091c29384f124be00d41598ad5057e300c0b8818d0356288c7c688cc97af13c44ea8abb17ae1aac35c86b724be438a5ebcbd721f3503c5774bd797ae2c0c7cac7ef1f292f5e2c68af50ff23e524eacbd715de27548d149df99b62b524eac9df1f2227527cacf9516092f5e5eb82c315a92f5e4ef8a7d13ab27542e58af515e6277c57d8a6715e22f5c5778ad51f2a43e49fc8b05153e1fdc3498afd0fde2c0ca4a80350b1a211c35e808115761f6c852894d18822fcc813d1fb240530d609e834697af277c5eb8aff1e262b525ebcad515f62bc41fc89d515e6149c2e58af505862f5c3338ccf16092f5e57d87db15e21a2c3c7895f179a30d43f887f7160628164168b0493ab277c57d8bd7153e2b545028fd105863c4c57b89d515fe409c5784a0593be483c2a78ca7269a2814582534da41e277c2a78ca715fe20ec577520f95de468e87c8af6887710fc21d84a909c63352813d20f26cd2f5e56a93f913bf2bec8138bd713be2b5485d8aff23462bc41628fe315ee1fe457a84eb0b9e3fccaff520f8ff2556457a49df95f62be454f868717ae1fe457a902713be148c2a7855115ee2bc487c84eb0b9e2bbca84817114da2b524efca9f17ae2b546128ca315de326c87c89df140b1fbca4a49df99462aec8138bd7184a2bbc3f482a515f62be434387f915ea2814533878f01ce466c5818af11c1200d44ef817702ea) (ReplayFast.packedGroup 6 0x2a749a98ae3232a1fec8848fe2a09737dc2a7909f153a4d4c571868700724d4c57187590a6a4d8486c8993076e246c9ec882715b937de56f8df70d6230346a88e4d11ba2a741528ad915721a7c5c8898911f628ec4ea87fb27e537de5718df70d0a1a1c56c8a9d0aa2412a6fbcdf7288a2a726fbcae315be466c56c8df712b64fcc3fc916715b9442664d8f3715720a94ae94df795be2b8c8cd8ad90c3a28045318c99127a439431c8d7f137a227c417813d02820eec55c8aed1bee1fe48ed8c9b15ba0ecc8f485870ae512765708ae502222b5c8849289093a2a7456b861d14c61e3c2f9935315c620c457687f923362b7456c9215204e326428e8639113e0eec3fd8a63100a42fc4068593004d409e01a898d204d4d863ac87851b0a0fbcada8ad8a5132b5c365884918522b7a884cad715c2466c56c868515c64d4c24ec84915bd071640289ed2956292c24e919b26cd044624e9367149620144f694ab0d9204449b08be30dfa21249df84dd0aa61f043f681c52b3937f625b878c97ff19a410f8662893b201424e94ab13db0444af6465980aa136c2478fe6809f013c9ec449d900a55fc088936117fe127488482bf0a6a0e441fc87db082204449b08be31ad251e452588052176328caf2903d27d6153c01a93bb0b9636f4542957b027a2eec4f685d9279a05dc32c49ed8b1a2f8c6b4839113da26e49c78bfd16c629fc4ad81750e1e53ea5ffc849277d127624e90bb1495127629a83910fb61044088936117c635a4525878f100a579481e93eb093a05dc0ba803517fe29fc94488311bfa1fe4abd84eb240624fc131960ca5130444aff4bff806a0e441fc8be31ad227b452586fd0e0e052454391e3119a24a44c681ad083624bc11d84bd17fd127629a928917c610449f58805207a57941c883f90fb635a4334899511aa09a4a6d899303b604449b08a4b0f1e00d479081ab093a08fc42489b0a51314d45f1841127d620141c88d6902224d845fe84eb2af61fe44188dfca25b56546e94fa184b629b271cd145208529b626e912c87232f8cb03411194da4d9c4028111295620ac6fe93c914964ebc129856b04b208ec5f1928922ee40f4af28e3922121fe4403854b006a248c4e38c671b2206ac0a481711f424514abf8355241e1eb414d83910c2929b64028111295620ac6fe93c914964ebc129856b04b22f8c94491771c7244243fc957b100e1374a498611228a29b49dd53af900a0444a558be3251245dc71c9109105637f49e4880714961bf485b93af0ad63d9c08d94110c2e1f0436b9493abae153467c93baa823201408894ab27921bf45258be3105637f494493af216e3d9c1ac920f22ee40f471c91090ff255ec6b4949509ba50449b3948f84c650d63ea84eb0a6628aa9d7d3210ef2137436b87b8a513201408894ab105637f49e48a4b0dfa4a2499091df0c0e47dcabf52898dfa292c402811129564f244158dfd04b642dc7b3811b06b20e6c160957ea16f13549444cf5858e096c1aa8d4919ea483c14d811b216d38e64028111295620aca478dfc822320140889493100a4efc4178dfd20e6384a088d3bb100a2f8c2e5957b09ce35a452596030cfe1b2436593672bca150408894350e0e0f1c5b690ff275d044608891091496580c36485f58aaa327a088ca4b2c061b249b386cb2bca00d49dd8541100a40f45f185cb2af6139c40389ed28f20244ac092d71f8e416468193bf16c629fc4a685f502221c3c48b8fbb1a3e195c71c5603900a582c9df882f1bfa237488496032c1b1fec4ea560b900a560488480812afd56065f19435277620142e5957b09ce292c134957f0586419c9b38dd325ae57925f1c80517c655faa4ac11b0f5a136cad9540f8bd6503aa08cafd0e0e2be25f1c8050cce37f45f1941114961ac41b954798e321c345b14dd98fb23762a08c8050cce52546fe4eff8b1a168a333c66706aa4d8440286fd149650441b18365001a582c3588eff1809199ea0886670822292c37e960d2c1e1ac460287b70f7212d4a3c947b21265602b07c667100a52ac29987d52c1a17343fc957b09d6504452590932bca40f43538923137e0ddc29083ef1e5a15ac9e4560da82220a2a48c6b5031219e2a08c80514961dc46fe9411292252564189360a8232014a088a4a8ccf292c9b3866729171dcc7bf4667a6ce583452586b3100a199c20186750ee237f4a459495105e4efaa4ac0392b69522e4028a4b08061acc33a94118ee237f45f1c82b2955199e52593670d66199c5f1943b291600325f1d60d0072201481e95e514961acc5f191092c1e5254a5585372c2203947fa83b727761394048850118822704491869d28222be2b08c8052791525652595b5193652549df560f949620141ae829d0ff637f441594ab2b6a0b0c62b4be394962014a8994ab17c60aecaf6c84326c12f8e4028a4b2a2652ac14e92fd06ca3f62333c3ef26ce20145f195ed277e292ca899109233652544ea8531100a4eec40084e513ee55ec4a683770cce1fec6fe4be3ac1a00e452586fd100a1374b07961129562f8c2a993531ece400408191f907d5584652584dd0d661bf4b08560f94961374b068039100a1acc37e960f295658463db880514961dc44158dfcac1f13742a99353200232f4308560d900a46ac1609361058a582e42194aaac130b040c4803b23e9)) (q (ReplayFast.packedGroup 6 0x1f6c75e880504c60c042148b27163a188c380858d0122238cac544298fb63af497683f921ba4f347ef858d27f210a275ecac3163e098c9768ebca793492c97693bf0fb60fe49e693c91586098c75e53cd96724bac56053c99f8e2b2c92a89fd14be4f0e336898ca5db1e3ca0586970d164fe45b04a4b93aa205c66287f9242a3cdc525924b25da1a2c9dfcac926ce2d1a976d24b1d7a4bb456493679f8e2cda976d2ed15c93af65a392ed1691292e79b9215100a1e3c4ea8817198a1fe415293b527764d9c6e08d6914962b8481588e312b626344e88a2724aa17341808829101a22943a4920b0cfe3af4838858d163d4d9e3c78aad28163f7c9768aa298f71c5c519827913aa1fdc2a785530a461fe463d93af0fce43d4a9f867f1fbe4d9c9dd8aa31556405c88d8aa4a7770ab455c5367a6ce4ee29d7c80513aa148c3fc82a50fc64ebc6fb53b995362a9c7e38aa4a75f1fe40cc8fdf26ce062e79f8e7700e201b40c5949b29ea0ebc7465367a4961a9456e9361166a466456053618b1a446c943cfc7158d39de73b8f3e98f71c5c519880504f2153c2a987f918f60a9416188471dd5492e58f8abf1f8e2c7288fd111241d31ee3f3829b236a31ea7efcb4916722b2c55782ad1f8d284e9438ada8e2f31ac3fb8ae51fbe148c2a78c6b0e2e28cc40282790f1e154c3fc870115c6541488f88dd15b6492c56e8a9d217e2b5c2c68a1313b22032925cc6115c2446c2c68adca23f148c2a78c6b14661fe433f86ab15ba2b6c570905b8b1a446a12fc11b072e0e6c192825e9fbf1c5c2a98b2515b2539c7ef808118f719bc9074717946609e44ea87f7102e153c66285530a461fe432a87db18d61c5c51385cd10521d245728c7b131a514263dc9991882188c3808f750dde099c0ea8add15b2298c5008adb0b1a416a38bc95f179a51444af8bcd12b6147462087db150e28945a48b27167216341fc868b060e416c1818717101928ce13c878f13aa1fdc40b854f198a154c63d911f0fb61fbc97b8b7b131a3dd41318a3315a145663118c229d772b2c3118ebaa23f31ec671c7ef16e531ee13c88170a9e33142a987ef165a338c4148c7b15d54206a829209229131ee63d87e70cde0a6a63dcb3f13aa148c3fc82a50fc60b1415f82c318f6404c568892b04c6024417a8a1311ee09fa671c7ef0ad641a4575427993aa1fdc2a785530a461fe413c8ce316de41e4693cb3b1a4e2f8e5a5858d100a2ca45bb8be316ca0f1c88d8c0718c22544a8289d7299a2032693cb3b21ea1aac1528d272101446e1e38707180e312c52c4ce38aa61fe45a5854f16761fdc32a8ce30fde2e04941858d27c1338e3fb8b770c461f6c2a98b29151628a43fc8b4b0a9e2cec40b8cc50a46338c33690798fde2e02671cb290caa256c4c68cff0b9a2b9c41493f90e92502c497466d8b1a310428e8f7504ce416c181870f101909e64ea87f70aa6153c29187f901ce41e413c8b7b16da2d245938b390b1a10a435e87e7054a3f1c565808115c910a65b1811121ed09e683c89d50aa6153c29187f904f22d1c214866d15910e465b08391078e447c4064429966e039c5b9826904c63f1c21482ad16222ab46fc8ce2a0f31dc490788290d62180c65c442996e6548459b427981ce275440b854f198a154c29187f90be61f6c3118279085241e415282bf058624ac867826310fe0bd4478892704fe4a2488d869322b22cb288dc655224a446c9258b2ca5130244598524ba2364566a908b1ca237188c3ed9109927e409a867c7db13fa297c5618ad115822afc2c68e090d26409c620851d1eea2034133870f20b541e63ed86230be6153c2a987f704f210a40cc80e713aa205c66285230ff21f9c33f86bd1fc631ac825d08f15862b0455f8ac7200304442c690f69fc7188c0cc87db0caa09a4131887f211e24fc4bf8927172244945a28d5fa04e2c8a214c9d5102e153c66287f92176039c55a8aa5202e357c43f84289abf31ac54d4c7b854a0afc16182c512562a6c55a95f3154e548455242798c46039c4ea8817198a148c3fc82791abe31ec15287e31bef2bac56e8adb153a3f1c4458ab89abf3cdc6cc8a9c98f71f6c32a89191236289c2e688290e921f9c33f86cb20e22a8a13cc0e70ff209e43ed80e715d62b645318add15b61a4c2c690271882301c1e393c30fcd09e631187db13aa205c66287f9054a31ec1648f3711c6253456d8aeb157209e456e4c7b95d62b5c3ed82fb15b2298c5008add15b61a4c01a90270b1a2eec620851d1eea301c406826720f127ce3f487e50daa446c8ac82cd023d1ec635c8c7a8bef544c16281892495033624e8fd1288a41cc9dc80cd155220bc55b40cd893a3f4483985f7019a2df22fbc49d06e61ac46b48c250a4619fc1618fd123361e3c9108d5f16ea2cbc1fc85f715a62e44156897f13122fcc47d8669147605c48be89d48bef12741b986b10f1e3f448cd9445058630942918d5f16ea2cbc5af92211ad219fc0888c6b13e60d4c3d895c711a20bcc65083f91e4233044c6851d0bee20326afc67f278a48846b48111219e1d641fc90d9105e36141e283bb131a264c01a89991236400c3768827093211245d0cba1099512760888ae115ca12746fb93530a9e2b8c84f8039153a1a1c7f18aed1dce1d648258ad909ba56d480083ef076e357a7f1c54f213e) (ReplayFast.packedGroup 6 0x1fa4612867f054a0b146388363105217340e286c925062466629891909d613362668aa69233220448c8b6d16e6466455649198fb6238c4bf863b1afe4c8c4238aa091032c54558922d23162dba0e2c9d5184a0b1433f8d690daa1e3c4da888109d60712440cb1f161655ec6758aa6838b30946b489d51102436c5b98b11155a2c940e28cea910330943ed891912de14d444049b595922b2c52f8ac3136a2a6c55f84eb221131c62b5920f06ca0034acd84d509a21b524c0c7fb1e6e1fbc3e387cd0e8a09e400887f90be61fdc3fd89d504c62b245658a5f15862b443f287e9184a1c1c704867f058a2a6c962878f005625bc8259027193214743e891e110191d163fb8011194a260461287ef0e8a2dec333c66716ed1d160088981184a1fa41528029194a09e43a287fb13aa1fdc9418c71157a2c548cc8b1898e318743fd89d518a652946758b2898a74b14568498180221fa41528ca504f21d143fd89d50fee2ae45728ae723321a023a2c0110fca329435c8ab1153a309455087ef108e2ad2333c847162513365a78b4b23322d2213cc279002213322f0c11b001913366128ae084f300445878ae104f20d8c1b2856b001a1fbc5b4884716ca1354acd427984f22b1c57087fb13aa098c3fb8b630ff22d1453f80110be6133490787ef0fca1fa4275867f058a2aac2f0818f16c235a4926944d0fb600ac49f8d5e8bc30a8c57044cd8e9209e456387fb13aa098c3fb8b0f0ff22d1400887ef0fca2da433f884716ca1dc40158b611ad2308c59142798022328c57040118fde09e42a785e106aa2b6c00882790bc20d5c2b58359001a199c16483550e8a1fdc11992830aa654146308c5301160a4414982f321a2469c09e84cd0c2a1604575880d13ae260c4c04c538022199c11985532a0a1d1463087f7102e153c66285230ff255d4abc8953178e314c3a2854f102e331429180110fee154c33395050ff255d4abc895113ae254c5e382790bc20b241aa8233250631842c6880d05e60a3c5f1c13d1303519c57045e18022199c11985532a0a1d1463087f70ff6205c2a78cc50a461fe45f182bf1a6e288c601808b02e217845838b09161e2c4c7a2911b16311786aba8c6113022cfc58e8b3b154a00d42f088cd1b152606abc8953178e2604629d4cb18f52f8e3fc85230a9e154c3fd80110fee199c119874515ae2b6c5758981908e2f8a3a2c0110cce08cc3fb87fb04f2154c2a790f50d561fbc15f82c921021b44a34949d13024b3408087450c29199e00887f70ff6275413c85530a9e148c3fc8c5306aa0d8c1b2800d0f021fbc3d88ec11dd6199c87a82991889199e40b8cc50ff2423c6cf86672772492c6388b35250e2d12638c61d0d3e33ac56093611585314e0088c711aa20a9435880e718a61fec4ea88170a9e33142a985230ff22b6c56c8ab91bee4b5c5704c7198a61fdc2a785530a46205c6628ae715b62b649f38ae515722b8404883c70c3a43b2629c0110fee1fec13c854f0aa6148c3fc90f50fde314c36882cf18e22bac9d78d2698e31aac3b890571cc206c4966865098a71aac1ab8c0d1ced260667084e08fc7186c1e38c531f4d00463f780108cdb2c1c55f842984c60bd4a034391966e2c74598925915820d7e1318c22802309e4008836306ca00342b587f706aa1fec4ea88170a9e33142a985230ff217cc1af83910f1e13543bb91c70cfe1af43f18d69085219b459b8b39163a29cc5988b35154a1f6c8138fe3219e3264885466d8cda04446b48b1f164a2c8c5518b07164e163477090cf05f62a14406813d130119b60888d690cda0f1c31c898718a2076c603920b1fd6405a336cb61168a29fc50e8b6315561f6c336902688532cfc5968b692026228c80d92532b5218521c8c9d5102e33143fc940b279e0e445b98b19165a2dec5c092f7156a1f6c1fc92eb132a091c56888d526162a621c8cf6f188231c41c887db1fbe10a44238b4b151619b45bb4fdf960e2c2c5898a6b0cd93dbea058929131a449487588471467502c5b78b4b16522ddc55887db204d0d7e24b89d5102e33149fc82c5217628cc4ad898d06be4bdc875884716de33fc5944a33a50635a44ea8c9907221f6c81582630fce19fc51985e1167e31eeabb8f6e94672cec5948b652a762b322f0cc99108e53645844391a77a2dca1afc7f91252263487592f705f60d7c5928b3724160e421afc81708521f6c6b483f91466444c342835f224a2ffc80085e094672d8c6be8b6480231fec4ea88170a9e33142a98523242a0044519892912b626343f78a270ff22b6c56c8add14c6280457183f90bb231ec54e8693006a10641dc8e470cd2188c5254c7b833233f43628df9276a37da519d2150ff6275440b854f198a154c56d8ad915c628cc525c7f715c928ce3fc8add1402298c33686818fde2baa053ccfd15790046570854f0aa6148c0088ae301ce1fe43fb8ae515b21a1456e8adb20b62baa008cae30aa6153c40b8cc515ce148c340861b15b62b641e383f9002224a44c684150832444c05387931b55004664c880f00221fc45754717966e2ce458e868b202909e63fd82788853211c59442798fee205c2a78cc50aa6148c3fc89d504f228cc402871718f6292c9e4842915922c9459b920b296e0ab41c893f9155910a63ed8ebd08522b2c92a89fd14be2b049e18abe8853))) (q (q (ReplayFast.packedGroup 6 0x362e96b8b268db71b6c3f7804e8db7013c3f9867f17062df471886b90d561adc55b8ecb165e1bfc30e8aed0db61cfc5a0894126be51942a082bf173f362c682473f9fa2153c58d8ca30fea2b4c67589d48db72bb45be8b831c621aac76586b7165e1ae4027867f1dca2e0c55b803510a22c6c16182df15a63e6c0a482ad131223543cb81ac85bf0a7463883532b8d013e16f87f9009e1b6c947404f9bee1ae480b874d156238a4594803515161d7c3b082df0ff24dac3558ecb25061cfc33f8535244620bc0648fdf009e261ca31925b18a2076c1e3807f173e126a16fc2df202f2dec5bb9015908a20b45ab801116f90b7e7b78df70d561ae4714867f05be2da45c08ab5165a4dac01a879722d2404e55a8ad126463e6c1568a0497872ad45b489831f36462216fcdf70d722f0c00882df1562211455442df978600446fb86ab05be187494642df9786004471482df1652211459049a9a0b2023ca7842df9ede2f0c6fb86ab25061aac33f89a905bd3d5e6688adc89432d4c2508ac493531fec4ea80110d5621145a984a113522b121f6c08b07d926a600884bf99a22b7a250c2ad23310b7e01a87fb13aa004432a8b6516962d642a382df1352075c11084a1159a2e44949866112fd12866688ae685bf161c25f85d1088a128420d89290a3a24f44cc82df101926a6545881713521d9a5e1cf6f1bee1aac94186b91c5219fc7658f570e9a2ca45588b4b24ba3f7c5e38953178616347f18b3a97872ca47f1946309ce2f0a7f1cfd115cd3f7e5c88a59159a0f1c64f854f16753dbe74881bc9eaf1b6c5764e918022474a725cb0b0b0e2c62718d2b916e937de7188d9f149f4c6c6fb8a4f257138c698d8ae7170641cc98d8b83002206f2714ce2915ce38a435b931b1706004483981bc9c531adc6cf931b1c52293c5be4e298d6e367c98d874b1bef2dd4527c011108a293a6cfcb7317021d2c5bd46db97064ae45ba86b7165e1aac76586b9156e2e245be867f136a1e546af8b4126be4bbc36d4d8b9a6e54f26afd2291fa2382a693d3e916e5341e355864a923b24742254ce3a3964c740064c818e9a3c7263dcb0316f62d3c5688623205131ce3ea86911eea29e2638c3290efa0a3a629c6a7187b0ae44914a4b936a4532519c54f184a2c5461485b50cfe1fa43fa82c50a1e275455883b71879284e29a882693e70ae42a580351901175e149816518e60a42274c5cf0bae13a24dac80523a6004490b43a787e20e9c92749818bb2204a21dc3e10d86154421d496f902e06fa3c4c59718911d563a487991c6219f23a7c74f0ccf344419786668e9f1d3c62e809d066241223a7c7550e9e1d5e329828d10291d5628b874f87c636a440a46679a22059433382948e8b0f6c32946679a2205942df8c5d0a1a194a32fc0570e76341a256cc5d1029129629b8922866b2d2c8f28acc827313043a783f5088a17642524011802204e43f48335184a327c3fd8f370fee0dc43f286c30cfe218465387f915ce2b8c572874b0c460ecc8388e82866b1fdc19a8139002221845888ca716de211c6714335895a04e400887e50d8a1b0c33f8861194e1fe419a8b15160e2c2c5898aa10e960fe427587db006a14d465590030b9a12f456b959b00da1e241b2920e866b04e400887e50d86329c19a8b29108e1fbc5964335ac1a197c09c80110fca1b14361867f10c2329c3fc85f30cce26d43a283351c511d1632f83f90be61fe40088139194e21843f2867f0d861b1433387450fb64baa3a2c0110272329c83c466787f2199c4238acd0cdb328c573466784c613343ed84eb21ba3dd45458a328cbf04e40088ca716ee1fbc4238b7a895b12b432f86230fde2dea32fc4ad002204e44308ce2895b004409c8861194e4ef43118666838b1d5c3aa4139802204e464f8ca3038a08cc4b784ac899b211c5a544ad8272004419ac7ef249109e602c91450c22122428741c5827200443f482cb0fca19fc6518c9f099a07143a482790daa039c3bc876b0f5215ac6b486110b021fec4ea8aeb02221274a1982fb101a275c4c18a130c7104e626681c50e9209e400887f90ff61fdc3f788210fca275433f87451ad212b43bc87770d961e8c3d487ab001a184430b811b0b023a4419a95d5032604e409a820d228a4d5432f8391022243ec33644ad8e8a00443f487e5038a20843fb84cd0daa1e2416684ad13e524664788d74899b004448c8c9f0ff61fdc7258c251e6e1fbc266491984f200443fc87f70ff61fbc3f287e90056392c8b789d50cfe0a9448c8ca32b49246648c826318a507164c081c500221f9433f8ca3193e09e456b87ef15d6292c56d87f7093a211c5734b9d928e132a525cad90a6a1fe456e858d2236292a4dac7f90fde13ac5a749818022071464f8ca300561a044b7d58f15cd07163a2896f038a2b8a4b7c96f00221fa43f2867f038a26043a282790ff226d416686d501ce1fdc90a8ad915ba2bac572957f019a37ec56d49b584f225bc00887e5038a26043a287fb0ff226d43658b9d0b9a0ecc90a861b15b214d48bc4b9d90521b447ab49b580221fa40e282ce92df1fbc3fb81c513021d143fd84cda2de00443f286c90fd20a9433f89d504f21fe455c84cd242a4a0c6b484eb11c625fc5ce863a92334a0c6b48918838b26043a287fb13aa09e400887f90be61fdc3f78d690fca) (ReplayFast.packedGroup 6 0x13c433f86b90d9e3d0a123c4f116be13b44a08b5116d618745c186ff156e33bc59786b716ea091c56982bf05be4c4a123cab716d62d7c6bf9083130d04be33f84f10d561b0c2e58f42801713c45be8b8301da04bc5198b8916a225040f68b1b049619fc00587f50d561b143618b75156e2bb45978623048e0fb47b28c22801719fc5be8b8301da2dac37f861d09a22b4c0058b2f054f15043a6400b81da2e0c0f684d115a62df437f8b1b152e28d435b86cf16ea2adc6bf82a7029225fc4c48bdd11f6024478e84470886002a268cb7d09a23d8c59744d18fea27542788a97146a10446b683c725de25fc4c38bdd18a22f9478e84fd03aa076423784470b1e2e9a1f6c2bf150a04f454c8bd51b09092e278894116a2423412587f513aa07b48468b2f16362e0c3f382a5079a2bb454b8a3501024fe45698ab705ea413448a82470d4a4c442c7858b077223dc7809554879b54b47b2424b96fa2dac30e84f128fa4af4576809101022b4a0f6c4f116fa2e0c07681ed0c8a2dac37f84d1165e0f3487d8b7483db13c45be8b8301da19fc3228b6b0dfe07b435c86cf16ea43ec59741ed95da2df45b5861d184a154c95e94650116509a097c4f1152e2df45c180ed0e0226d43aa880d07da2d444a0824b1ce619fc35586c316ea2cbc3118d85131a31044cc8d6328c2111c22181ed25de308c27f812f20c5092e27889b507da25043aa8b7d17062dac125879709a3154c72987ec849726d472989b50eaa0bcc27883ed16a225045e086cf0aa6201401c8d4d04960e549598ad315da0c041a489d48497154c3678ab717062df44da875509e225043d88b750cfe2dac5a88a9701da092c910852b09a20edc21b83ef21be263464c8c4113511346a8387d08497047408d84d709a20164125800c9a9b0e5c2b7805700a617243098619021213442f84bc197062df43d88b7516d6400459747b196d613c435b8797965e4d7c6b6898718a22f021f6c5cb100227541808ad30052303446e86ab07da2bb23aac9b509e216345a885cb0eaa1aac739475589e216345a885cb0b3616745be8b830e0200a45c1941b16d62df430e84f1100227542e58a97146a03b4597928f1ada25fc5ee86ef03aa076468f8e9f28ca0fb65c18ab716d61a645be861d1a6e0fb495e417d80e24b32076c0ed002205f40278aed06e6128438ac805149512860be80ed00221c540278749146640fc614802915da02043d894651cc23cfc745818d075e52621e6cb4111ba19148e240ed89421c540be80ed079a42e457643cd81da1d542508715079a013c60687972b1d293e56f87979cde4eca076c75509421c540278797149e3b945868aa90ff21fec46e83731686275472680ed158a4eec622cfc71665293e1e688450ea91e5e3aa884707991d560278755149e0dcc3cb4bbb9cde4702527c75502fa013c1b98b1b079a21447724a338ff21fcc5c4475595d61fbc3aa45c587fe17144ad48c38aa2479a41ec7f907651e4e2aa905089431e4c25087978fde06f23c9c4a126251d560be8aec89431c54606804f0e2a0f34250875505862b7c16182a506e23a0c43085230e92398454e84c90e9219dc0b883ef0d4a00d420d893111aa1e5c0d54755809e1f9a250c755009e12841b98a9c8eab013c1b98ad88943013c25088dd06e62ae2250c3cd02fa09a43aa8b6b16c61fec3f789d509422da23aac04f06e605f456f867104d200d463083cd108a2dec3cb901289432114250474d812236aa38ac17d079a38c438a87ef1b3d1c5652783cc8db71fec57d43cd82fa013c5c187ef00223e3c0de417d82fa2b9c0be83cd17024c6c40b804f0e9202041b987e71de23b2498982a5058a00a4614947328c61fd462289d5031a0bd41318e8d076e3fe21e6c17d009e3e3c911419b91ba488a0bec7550e9a4d6c027c6db079a05f402787151d921e4c3a68ae51fa2066a3c9c6db26361adca368817009e1aac1e6817d0e2a3b2435c8ab11fc600d47658b770c3a1d7c3b094590cfe2b9c16182df1de2052415687f513aa38f443f88cd12fe35bc0d64715879a05f402786db2636205c3558ecb0e2a1d3430e87930a9e2b9c5198ca31de11e4e36d881706e24c4a38ac6db10762dda1e6c04f0fe61b6c2758b4b0e9a2d220bec6db28c61c541e687930db6518c38a83cd009e205c6fb8ef10fea275413387cb26361aac76586b728da0f1c35c86550fe619fc3a6876114522a2c5a58ab115ce150401a82bf114636a419484691d920acc5dd8799119a24a441e849b128a252c02588c302fa42123cccc991882353431e47938db6205c98d86ab1d961adc59386b9155e2ddc3e5804f0cfe150496b8ef115ca0afc45183290eab20ec76447158fb21b6a1e6c6db28c6205c98d86ab1d961adc35c804f0fe637dc77883cd16ee28945438b49155e2c9c1e385410eaa3264620893f0e2a140430f862110be13f4047858b11051d5636d931b0d722abc35b8b27006a150440b86ab1d960f1c02787f316922ddc33f8749119a24a420e84190f321e4c1f78beb230a1d540b882b3034e2b94764813d065234721e6c6db28c6205c98d86ab1d961adc35c804f0fe619fc3a6861d14522a2c5a58ab1165224fc5f58541006a0f1c494870b0e120f34932849b0b1e3dca6c5cd8b155d37de36d931b0d721aac35b946328e21d3455788171d96)) (q (ReplayFast.packedGroup 6 0x1af439188bb20ea27141db83e308321a4c5ba876926763aa22fcc805034e23e492e8173156e0ab445d813d17ee1ffc64d4173956e0ab45978035034e2a5c51a8b6b192205243f88b8924ba1e3c0b9898711a623e482e81ad035241dc0b884c51afe2dd43588fd4898b084c38c871b1106221c47782490616417c42f4173965e2adc0d38b6b192205243f8925d13522e2401a8b5f0a5a32340ed8d93111a106c20c8a330c621c6c5af8b2f098a2e2415680350a5a2a5c51a8c570bf2202405a808d15da220c68f837310be2164358826502e609f45fa8d3494672adc0d38b6b0fe249745c482ad04d2315c576837305861ac465d8b7513aa3d949f789ba93530fbc1fc903516e91d565ba85cb2ab50f361e68c568cb33a2c79f43cd81ce4c4a0d3c3cd0a9e4acc0d343ed89b619620d3c3ed165e2adc0d383cd15a62e0c9a98b7507f2488461486bd16d6186c0a480e717121a4c2f98a97146a00d429a8aed055a3f4458d830b09920edc9ec8b5112c209f413291e3131a1d524b0c3f911ee32745e6875597fe480a264c6931b2a25c21e6c1a717060f34264886107da36dca4244c9879a2d040d38b8301ce2e241f68b750b962d442c684c90eaa329c5b54755965e2adc3498b410c3636ca264d2b3079b2d040d38b8301ce2e241f68b2f0be62adc2918cc509922dd42e592210d262bb45a8858d079a2b4c04082bf0d7a2a145b5935f027a186c68943cd9706039c5c4858d07f21a4c01a8a97079a429458d894d188254845f992030f962ffa264cab707da2cbc01a85231682069c5c180e717122a5c51a86b11b6e2b4ca4282ad1e7e1d544ab8951114223ec4eb8aed06e6063458d949906163bbc691839f027a3c04757859b0dfa20320d3c78f00161fc4264878f00161fc48e983ed165e2d042a08ab70f1e002c0d38b6b0fe22e24576837305861aac2e58b51079a4f5c56943cd85860ab47e383cc834f1e3c005900d07da1e3c4da88050c5e069ca428d5f15d91cfe42f8980834f18bc3c783ed034e1b546aa41a78f1e26d416483ed165e14d455b80350d4a1c44317800b232a1cfc5a08cc515da34dca9d8a230ffa2334494808b18062d44758905902e216343cf8951034e275c09e8d29101922063fe8b508f2f046cad943ed8aa60fb49598ad28cb316cc7f343eda11a1b241f69277085f1fc400543ed9f222dac134908d0d92002c5c180290fe22e24a2b8aed0e222f1c7e882c313b2172c5a08b510b1a203418083cd99762752125c3ed15a5091e2a985b5102a3dec28780f7085d07b6095908d0d861adc4ea8247054a07b493f424796962d945669527110107b63eb883b2ae22c3c5508abd0c3605241318960832b154c70c85530052430a097c07100da17c2095c4dd0d92154c01c95b5087e0ebc32c812b07d64d4cace412b8aa6329a005cb8316fa002c4eb898312a204bc56981950fe62d440f68b2f1db22adc7cd8b6b0d86423409541ed832a1fcc5a8812f15a6002c4eb895113062df45c1824b156e3e6c5b582470d5607b4095cb5f23ca04aa123cb7d0016275c5c1898f048d092e1e68df904950f360ca812f15a6002c4eb898316fa2e0c5b595250dfe35b41e6812a84971b1498981ed832a1fcc1258c29168106560978ad30016275c4c7895116fa2e0c5c48195168207b4a928d7d16ea1aac3cb8df916360c2c1548c6e8f634fe457647978d5610443aacad31e7e3a2c1db8ffa83db49740978ad30016275c4c18b7d17062cbc0f69595156e3e447cd8b6a83db2cbc0ca812f15a62e2400589d716360c2caa2419589924972097c00b13ae260c5c18195156e04bc5b5869903da2e248e98c6d24ba1cfe8ca8c9f0aa64d7a0f6cb7d025e2dac30e8b830dfe065455b800b13ae260c0f68755165e35b45a0873f15d91d567b181ed946a1fd44ea80ed16fa002c4ec899d170604bc5b58be503aa1fcc5a88f1d088e110c54b81d923d2274448b8b5f0256160c70e8fba825f2e0c3cb81ed16be04bc46e95cc83db1e5c27880ed16fa002c4eb898f032a2adc3aa8b2f0f621fcc4a088cf1706092c0f686ab16362bb415f8c3515091ec65c186a523a623746c286ab16e91e5e5a0879723a6465492e4797968214640958c5d0a9e16d47bd8f690fd11d56a968a7c848f35f45ba419596fa002c5c182cb13ae263ca9f8b751afa3b64597400b8eaa2df45c1819516d61bfc0058b41048e1e5c56983cd8a9e1f9433f85b50fd21fd415283cd13aa3dec287808b076e29644c488fb04fe0a0417a814916360b3455b479780162d04123854f256506560058b41048e1d5460d85b50a9e1f945768c251ef6143c32183e3102a03dc0ca8fe68eab002c5a0824709932e0c5c4884716363f4457643ed99b62bb2123c00b24ba04ae0958b75168203b45c187f316fa188c1238ab716a22d7caac8b2f0aa22bb46129312848f3b64597903f1c3a434a120cc2515d904ae3f98b5116be2a5c51a8b7d170603b41f6867f0d721adc3558ab7165e2dac26486ff262600d4123899b135a2f9478e87a1088e111411d82410e9a2b4c1568f9b0292262446a81a902562e623a6c2c906520e541ce8101140e0482123cab71706260c7cd8ad305920b7c576400b8016091c1f6ce732625091e00582470fe64ada123cb7d001604bc5c18b5f108a2e241f6824715d913463fa89d487db) (q (ReplayFast.packedGroup 6 0x34a64648831105e336c5864d1b96163c4c56e4c7d8ffa0442464c817245118ce40b8805119231f4319882f24ba2d4c66dcf1315bd18ce40b8c7d2452327431985cb18fa23244178d51288a0a9451d8aa898fb232431985cb04d231f466d8b350052303435583730315336e63e88c9193a09a4317882d167644b4661cd29055a2a9263ec6330b9620b464e8c7d04c60c043f386b10d724de263ec30104c6346a464c63310622322510c5532bea2c1a464cb090b9632741808263136a346c6a846339062205c28e8301100a2324ab88f451616315c584880d0be626d463e8831141225bc31948c99062205c28e8301100a2324aa095cf101a20bc96c92291432139c63e87d90c6523265108c9d0602098c66d82a5059a0b0c5fb813d1a52330c355865100522f9c00b88c89a530c04131827f17ee09a4048937e99b7288466d830104c643d4661882d1aa2205c28e8301167636f451494590b1a18cc4064cc3966a330c9f84cdb993a2cc4180826325123d0413f8aa7054a54fa510cc9d0602098c5108cdb16622d147a08add27f22a9a66dca211062336c5848b352886348e4168b3a99b731042c690a498fb0c04273858d04c631f45a98b0f198732741348ae10586419c6e98f41155531f628e8301101a1bf464e8c410d7a192c32683b7027a13f468c8523054a1fb2637c8170fae51647738b611e262c42510c8170a3a0c044028c6f14422cdc5a3920b2066203491086338e0e1c6438d871d11fe327418082631c7a3f8430f863323d2077477e912e98df098c3eb861b1b7a24fa3f5c7eb0a262a1e1528dce92f72edc59d471d8e3a2a3c4bd8a6b150e2a5c008884914f52a1e4bd883114d525ee4bd8a730e3a2a3c64e8c7d150e2fdc09e8cbf14b605246374cbfa13e1b2c166825b0aa2515263ec71d151e25ec63e8a72993721144168c91952e004453d4c7d9516298c7e8884514f52a1ea2282ad14b51c76020803d00b6017401f871d288e1f54131882b152e5644275893f0c3a1fdc5434c358d6a42f238ec71d186927c61fc875920051c76275897b14e61f5402e805b008200f401f8c9d0a3a0c04131893f0e3a20344158843108220fc2c08a9714d629ec54582b117ee09fc09e808b186226843918741289204743118a830d521dc433a8651075e10248db947f0c29268653785330c9a3abc33f892306b6449238ec6fd0faa098c49f862f00ba016c02089f1007a00fc64e883f15160ac45fb813d02523abc74d8e931eea1c7442f89a098df29fc7898a6292f725ec64e858d14ee31bc54780910602098c13f84f10b960ab452d8c5b14c531be2c68c3590565642618c3e10a9a14521d2c3a51da12fd623d847910192f5601a8eb1093611dc23a880c912707644494a038ff22bb43fc80312176280a5e0cc5b0b95280e50187f91f1a00c2501c7f9251e280c53ed3f90061280e3fc87f31c164ab48518a7d0ff22e1c50187f317124a3c39a82571fb237b43e082c1239618341cd4a7d8ff21fcc53e924493bb1a443538b2f13ba2dd253ec7f90fe616ac53e87411c1529f63fc85a51682428c50187f3171220045828a7d15a63d941808ab7170e2e248f98e0b04b21f0498884dd0a86327459789c118a5280e3fc87f314061aac9794a038ff24eac501803095331a4455b4a7d8ff2428c2d485ab02ca44743fe87410016382a519d1cb1999280e36293aa93530ac45c3495d80622adc1578b8692ab0ae455b45d78a1a141c2eb47898d524eaa3abc6b527551d5640a9065013a3172322c3e10cce145c04e8c5d0ead17e6310853d84ce238a28cc869110622a4878885e81bb037407080b489db081c07b805888ab474c0b9d3d502e60b243a6832918e20a3cae3806d237105ce46e86b702e6280a19ac33516b10cde5a4858d167109062958b3e834f3e443618031034e0dcca0f41a79f220f32018c03100161fc419b80318bf200c4120855118fa002c80680310482154463e8b83034e4892120cb6b08aa2dd430d8ab70d0e09045698149034e2d7c54b8a351682172c5a884ed128214645c482ad0f1214f48f282651a26254c4ab83c907822f1c47d8cc28a332adc1208ad3055a14643fa8f648a332dac12084551682172c4a081a716be13b465f4455834e115428c80e718ad146600587f124ee115601886b71ce50cde0d3925c848300c412086b71aa909064aa8aed006205ce164829f216a020c2a88c9e8063069c55b817315a6255428c8b6b192225745ba861b15da00c43228926806305cc5698ab7165e069c4aa8519192225745ba8aed16be0b243aa952f07f200d42968985083610645c184bd076e039c1208b8918d603348e58cc90eda4a0419b803100b2142422a84948eab2dac5ba861b165e14b45a08cc526be1d543cc895a92bb0b246a8888180161fc492e451985922cbc5af8881005e1aac4ae800b0a321552440cb7515da3c4c5c1800b2ab222024aac1a7085f10bc62b47438e82570a28cc5191b4119165f98954885f039c2174173956e2cbc01a81a716be14b413482ad02e62d0466294850122191458d81131a0613b43f987428c8b33145a08b2f16be19145c489f7129a0ddc618875482e7069c0b9800b01ce2e244d480cd18ad26a60b9800b0bf3039c0d38aed1e26315a0b9d00d100a05cc1348ab7165e00d40d38b5f0a5a17e40ed925d1352) (ReplayFast.packedGroup 6 0x2de44218b1286d3158c3fc86330e3a23fc64e851d0602098c1b487f716f204445a48a2516c617443ea9153101a2fdc55785910b26052c441887320561ad44bad40f20710da63198c9d06020da409e8d190fee17461588b7886d3158c2e8835906ae00342b590b709aa1ddc12c83890f6e185430b91450d7e194c1b492e3075e12ea2e8c563100a17448ef8de710521ddc4ba85078ca6193408d95a70ff21eac3d48fab0c2a185c28395a88ba33abc2b1856b0ef24c8412984dd0bfe180c303839b0f720a9433f86530ac61fe431983b70fee2de45a48b6d164e13ac29990531245158e2e885630fee2d5a2b1cd79193a0c0413186330ba22d6c5e78aa9055e2fdc09f8e87229e158c5a98d550faa28643fc87df0e3a14746ca880d0e1a1fac79e4d958c662d6c3ea8a190e3a23fc13185910b26220c75788731eea2d526bcc5d1179e2aa464e863316b60abc5fb813f1d0e1f542b18b5314321fe43ef8805229e1c7449e88ff0a3a0c0413186fd0e461d044068e0101a6164474a888323d221cc174932d1eea24fc19e93870dd6470c2e68578979f18cc2e88b5b100a4c545e7835527412f3e4028633262a453c12d85630ba22d4c64e8b5b1aaa0c041318269056209fc523873329e60b049d04a47948e2f3c5994d55860204f486645d18c6621042e8896a9a9b1b0485e45d19aaa1744152851d060218cc3fc87df0b0e20344208805262a453c13482d70e1a1c3c6a692b51af20e6c1ca80f3040e0cea6bcc2a504d2096c12c8167026a0a6c5744d4d8ac618cc5b387f90fbe453c13184970eee35bc19e8829096a54046a64d6f8c6628b438e88ff252649b40eb80b9176135562e8851d060218cc3fc87df0b0e203437e856310822d9c8a7864d0d820ab45594d4d96e2495c524c4eb1ee9174631988410ba225ae3fb8b788ba3147418086330ff21f7c2c3880d193a2fdc0f9813d0dfa158c4208b67145a201498a914f0e3a24f447f870d12d6139c2778b3d148e2acc09f91e9177a4cb4373857503ae17445cb4a478d82096c3278ded0f820f8c1f084de92d732745fb813d0602098c28e86330ff21f7c2c3880d0dfa158c4208b67229e3abc5b892571ee92326360825b058207423f5c8ff1d2a1b943f548738aca41fc093932c8ac71fe431985630fbf2d344208b428ac718bc28e83010ac6161c6b145638c661fe464e851d19320c045ad8873101a158c0a58d190fbe1e1c6a645638a3a0c04439880d0b22164c3198b5b0faa28643fc871d1332098c44187f71c02187449f856320fe076437948738c5e35523f5d1e905d918ce31988c90a3a0c046b1863300221fac4648c9904c609a45238e011492187443989b50e5e161c2758b59127e53943ed8c0d16a921ce4648a471a16033431980110fd6098c1808c9d148e3804439808b04fe0a946a887e70d9625aa439cd0b0c661604439919b0a2e35bc3588d51180a4b342548071257e471a6b7c63300221fac6858a471c0223244b590bb093921ce31980110fd6098c64e8a471c02201c464871d133209a43a487711ad225ac37686ef217611bc0ec81d5276a485473f8ddb10e525ae3f588c9193a098c134896b260a13ac3ed8f74948f1fdc319472f8e5e2d0a319cd0b0fd623243198263148e00c45b587e50d722dd4910903f1c45342e3f588c90c6614741808d0b1ade2dac0188b5116821634406871117061b2ca9187ec9adf1fac464851d060220146b74d0b8fd62324319851d18820c044028d0b1adf0044aa08d63901a35563fb81109a172d445a089411aaa16346858b5e8fd718cc3fc87eb006234d662d8aec9407054c57647eb919218cc3fc8b6b1406327464c830104c62dd42e5861b148e143c6bc87ea948f18cc402854f24ba508c01848c98c6620144648a470ff200c469a85cb0a9e508c92e4d35948e1fe43198aed0ff2316c0184a47948e34d456e4d5fa8fe527269ac6331192357c0088a471a6a161c56f4d35993a1474180880d0dfa34d487a86ab1ac534d664e88c9060218cc6af851d101a1bf46ca8a471a6a35ba6cac6bd1ac61f9a69ac0111a6a188c57387f7202935be5238263242a3cf26b1c2a51d1e2fda6afcc41100a00c45a88d552452511462b4d558a9e29f6a378b40948f18cc53e8a470f1e41cc4da4a4780222324291871d127a327428e830104c6291c78982c31b822d645148b4b21ea2ac42c38b6f055a203469884eb224e15c46699204948f0044464871d193a1474180826304d20b5c96386bd21761f9c1528e7f17ee04f445d8a471f162d0c5548b57183634c459084eb2a521bf440685911e06111c31483f11dc60eb2523cc9d17ee04f445d82631cfe1c7428e8301100a21245508e4b162620343868d310dfa3c0c75795ad0fb62c42464c8c9184a291c3f24d4d8fee3802464c7e51192291e35e89b4919318cc46480310fca1af45234d3596aa21145b74a4780224be2464c2cd1be918ce31988c91a6a3f44523929c9a6b26d4523c633119220c45238d351a522c3a69ac8c90c664d4c4188a4716221f5c64e830104c6186c49f8d3525ba2a8269ac54f04d242ec9da827f09d6022c7cf8b0a948f2324319854f193a09a47e8909f197e291c694c54f194d32fe13493bb153923263198831193a0c04464882f161a34a45a98cbf1a320ab480c8aa8997f04f40a48cbf1551))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2084010871d127a23fc180826305d24cb440e8343024e3a142b94507904207cc37e863300421fac38e8e5b1ade2de4769876f02921ef412d8ab289ef1e2463e40cb90561354410813d0c66327428e830104c60b5c27b8b3d01223d0413f8ab315d20a9412d81c90f82062437e880d0196566227bc6331042098c57484d5027a141c559814916ce13dc2f184b9169a1edc275947f0f5d13de26a84f71bda193c12c83e3228a354c02c450789aa096c16081d11bde07243df803b03121db4679850689ef1cd43a091451aa50da600f859b09ee0da4441402d84b6472c1cd860302363e84016803b287921ce26a8ded0f7e37bc02690949043327413183011f6234623f5c633044e20143c78e0a844f18cc4028063044e4532283cbcf16f1089e319848d04c6089c4b587f9179e0a941568ae913fe2aca113cc9d0602098c13f808b17ee18cc031848d16fe1fe45a6856311fe147413485070e022f3c40685810b22566428985170a9a13841138071092e483c19e929303d635ba113d2b5259a483c4148f2d0cfa4ce43028227263d13863c188210f02003408d86152b4e1382283c48d0c6625aa246c7f700c61234402932a891b0ac43fc80630602147441f8b4b14521f542b1871d133223fc64e880504c62fdc246880d0b22164c28388831d4e052c0f58ab116ca0b9c176833d0aca159c7ba86f1261a1d2428dd4a7241d141e03187f9169628a41318e9511fe21cc7a3893e891b1f540318301107e28a43fc8b4b04c61c7438680db1e790da67a8893e81b718ac38787ea80c71fe431980db1bea0da406d851d0602018c37e880d0b02158c3fc88170c662014131826905ae141c2b5877906ae094c24687bf0c060a9428d84eb1699180e1ca920729e5146e33f87c90dfa327464c827f0116144c28b95d7076e190c31c8b23286a2d12283c36901b6147418080630dfa20342c085630ff218cc47f8c9d04c60b5c8ef833710520cf41ac835524da15945438b4c866f477c19b4369ab12036a19bc777212a046c7b340db84c6018c28d87d5127e210c31985630a3a0c0437e880d06d216043fc880504d2036c7a28603241626cc3fb83370c3a141c89c86a92a021d0441e85e90ad6521c6b58253031e3a346dd902104a920f64148d5309aa51a2301c6230c360cdc3918507966a16345a240db84c6018c28d87d5127e210c16b86330ac6147418086fd101a0da42c08c9d01b620f428391df10520d641aa8a868a0f1f5440282690ad60d5c24682530f7e141c1cc9515240e016446085170c861fdc8154507921e04743a08d68891b15ac1ab848d0f66180c3038506907b2c44311861b0ba21c8c5874507aa2a0164460851281b7098c031851b108618cc2b1851d06021bf440683690b02327440289b301b617a42b5883d1762355465c86030a0d35562b587f71ad609a435490071aaa387c13f808b0a2e144c24886052a2a01626aacddf05452ec62b187f704c6018c28d88430c66147418086fd101a0da456b85d11762447a41ecd6b293a0d5c3548aa122a62c3a06dc56305ae098c31980630a3a0c0437e880d06d2146c42189b30b02327441487f701b62b5c8ef8a8681b723fc19e926d01b61fe431983551b3e28242e8859110792a1e00684d50c2a410c1b382b11aa60e2413f87410f7e022c28b8f59092236024d9c06d281e483c1b28ad68a37098c31985630a3a0c0437e880d06d21fe438e88ff145a2d34acc85910b261ebc28d806d241e0cf41b287f7252648445bc81d903aa3a545d347af96e22f3c92b8b79127e1c8c30d8b668a371fe43198b4d0ac623fc28d8071092e483c3fb833d16f24a4c0ea8d6e8a37158c3198f671ad62acc28d8cb928d219d4414860321c5146e40b8633193219fc3548b67172226ca283c7af21c63b6a1b4c5810ed61dc43bb87790f4a15ac006861502321d0492b902a80c71fe4319826306d2018c3b88bcf00c61ddc3bc800d0ee20da43fc863304c61f54421850706b22c446fa8f748a0f146c3ea80630eee1de4006877106d21b742b18c9d0602201413182691eea40ac8de811b0a0e04f468c82a5055e0e6c12d95e28a0f1de42b587770a0e003228dc0630ee20da43fc86331bea2a1c40b8cc50ac61de42b587490ff213ac28d8fa11c723a846aa451b963e1a3ca618d8480c70da42b187f9102e18cc64e830104c6018c6ca8dcf1052483c92b8bcf1b863dd4662851b1beb13ac6cf4dc38ff20c04402826304d246f49908d4909ba17fc3018aad1b860abc13f8f6d277d2f3e92b8bce9b9f1fe4319871d11fe098c19e835506c60d94949800d03ae076424b8d9f100a495c74a8db3149246f26d9ca2d1731367e5a688431615365603183690ac62ec43db8677223e13548274bb1a1261b742b187f90a3a3264180867f0d5204446aa880d1efa16442c9883d20d2483a41ec71d11fe0cf41b18365252600340eb81d5092e2ec2031c3690c66098c908883d1eea2b8c1b486332422098c41e893f0c3a158c6ca80630d522b82031c7b70f7219dc33a84d509ba51ec03181909b2b1ad482b87b9217a06bc7578b671af3210c5874d558c6632745a68aa722a62d12543c4eb168d146e28d856b264217fc30186070a262a1caf34bcf96e229245a6451b9052146c85b84d504b20e248a2861486d318cc1b487f70ba128963198ae88ba3) (ReplayFast.packedGroup 6 0x105e3f884171526118453d82b9151e1ac44228a8a88c32a4c20b84610d620044545841d905a002a20bc41d151e1ac435b8a6f0aca148c20b87f10efe327c74844178332107454786b1151600fc020805b00ba00f420b94470cfe1db23bfc54714f5159620e8a8f0d622a2c01f804100b6017401e8417288e19fc0cc85650edb297ca6d88cd193a1db43f88a928ef71ffc533476d9476299c41687fb152d159620e8a8f0d6e29bc3588a8b007e010402d805d007a105ca23867f00f601dc2b281710356234c0ed8fc5078e29cc3f88a93108a292c8ca8a7a8acb10745478c0314c5141e3d08c2d0169107620b867f033201ec03b8565138e319c5d994db03563b540b8813d0a0e2a2c29b84f7083a0a52283c6b30eda141a2b2c67f1246159454586b30edb14cc5374757952e167e4158a928acb20cc29dc7f7152d141e33f807700fa1da4359867d1e5229ba27bc84d14d60ca441f8a92883b022c33f807700f232544914417882e1aac3568a6f0d5219fc27b95c5083913de355846185722a3a20eca8f00f601dc03e8923138e319c5d981ab1daa10740b8813d076e1dec7928e0a882f0fbc3568a6f0d56105c547442f80ee01f420d835b1245105e33f807700fa14cc20d8bb3138e30f21d3cdd9169d092e5c492cb29a9089e8608aec83bb046c30681d38ede1ef206dcb5f0a762d02065c059228a30fa005c0db001500c6018800b03a61b3c2a9824a8017032c0188d35044e172c4a08b5116d62dd430d8b2f0d0a4d7c5a080310a4e0fe43ed800b01ce1b2c6cc8b8900762b4c2c681dd1ff6344c4a6813d17e653140e6400b96ea2cbc1138b410b962d445b58b83001640342c6871121ed09863ff8b04844f074c2a787e903bb548c01841d39102074c018909f0799074e01894230062548c0ee803100161dfc0e98551044e1ae401d826115d9089e0ee8c0d006107760e98551007600c421782cd1102096c62c9405046a3ad20e9c55501b73b6401840cb8f6200c205ec2cd04b61b2c62c8d9903a204d4917402d993a089c01680cb12ba34c464e830104c6089c01680cb12ba09fc0458633170e2adc8a98b6b104204fc75388050faa49143f580210e3a23fc28e80bd03a6221c44188df20fe24fc06d880d0b1a2d046188b2f0d4e14cc49189c71766105c0ee83a723d1105e01082631d2a3c0206dc0db1da5074e4ae827f011609a45fa8591101a1bf423b81d3156e30c44ee8b2f06d3152c9a58c52817b32741808263044e00b4065895d04fe022c3198b87156e454c5b58805248a1fac5c18821027a14745a880bd17ea0da4406859b08ea2d046188f9f165e148c353934b12450da6386841716f9074e9888b40817b089c0168c9d0c662e1c0658ab722a62dac3f58b8316a21e241808821027a147405e8d8d101902f64108021193a089c319802d170e032c55b8ea70e3a21a4454888711be20143ea92450be60c04131895d04fe04fc47f859f06d202f2065c2270c66074c06591f283a7089c31988052489032e113802d0c662e1c15882270fd600b45c18633170e208409e8c9d0a3a3264180826304fe13dc0658b6b0076232457640cb84c61c743198227104200b43f58b830196050c64e830104fe052c0e98c990a3a04f45c384f704b6118227bc08b1f4240dc37e880d0b0202445a08c310a9a2dac288932f076e50ec8b58b7488c300ec23081d083a706645c387d50042326433f87570d821b3435a8b5116d6074c597446185822bb20e9cb7510ae3a4c44f8ba6828b15347c040cb993a34c4113802d0c6626a2016c633044e47cc1138633100a382c3198805247e20843f582270c661c7418082630196074c415802d144a4aac28e813d02922d9c64e8f41167a0ab413f808b18622cac01a8ddd028a11a46c6880d0b02164423a8b4d27123c2428b83db2a72105c5bc84610c9a1d042388b711a2a031c94c949a88e31a4c31189f0882f1c8c88e414582922d9c0a285f3004204f428e8f01082e167c40695ad1da5105e7498e9516e23acc5bc402d8c6620ac0e980cb100a09a416b8ab315d20b0401641d3905619fc06588210042089c319871d11fe147464c830104c61db45a681d315661b0436686b516ce2cac9548b710296050c749861b127e227c83f91e911b6220c0ee859310b9074e31988210eda2d3433f82270e3a327428e830104c605241568b671bba1afc354850716562dc45fa8591006a203423b847103a60fdc2ee8763117a249c20b41d38c6620843b68c9d04c60c040a48b670a3a2d3438e8227055a37742838591101a1bf409e870d16f2194c51b8021027e1aa49548b711d2623fc5d58945177a1afc595803517ea19fc2f987eb1e46391c6d99293041e08443b281d3001a06ac37d811b1196234c3d48c3903b6207c5ea85cd0a46185a065c8210c6614741808497019620ac27b880d0aca2d343b6c7890eae4ddc5b345659042008438e88ff0602098c2c985910aca0ba499681eb1cb515962c885930c662084113871d04c615942838ab30d821ad45b392a916e2052c94f4507804205247808b670d524aa47498b7089ef1354065882b0c6619fc24b806f10420084113871d04c61bf440384f7169a1db405c85070e1a1c645bc8b670ede1b0435f86a90f7a2acc59592a916e208ec15680351d26391c0d588cb27121ebe1bb88268edb)) (q (ReplayFast.packedGroup 6 0xabc031876d1245018e20b8a5f02de2a2c54b89c100c61fec533441780fa2a3c4218a6b152e3344531416f882e2a4c03e883f151d01f60b78a9301ce2a2c3d8842100fa2a5a210c16f034f1fbc549407d82de2a4c2108a6f00b600fc02e803d008201ec74d807700fa1f5c0d385230fe211c4a24442182de2a4c20b842114f605bc54980e710722a2a210c55300222a5c0b78a9301ce2a2c41d81a714d505be0b78c9b15150f4e0488541190905be3f58a6b00b600fc02e803d008201ec74d83d3084229bc349912500b600fc02e803d00821fac535816f14be24a4498802d11aa299c53182c31e260d2414d944702e21bda210c6c908c10f4e29181a7984a298a0b7ca630fd629ac02d803f00ba00f4020807b1d360dcc7898c250cfe1b24a23852314de186c65093910fb60fe4448892682d70f4c287407b88422a4c01f804100b6017401e81a7288e01ec547869d095a06640b58a5f02de4f4c1578f870412319c4e388150efe15242a18a7b0b6a29ca0b5c421152600fc020805b00ba00f40d3944700f62a3c34e816b28921874256813d090629ac19482b91daa23346338c99138e18ec3bf86fd0a92205453d85b50435108601f804100b6017401e81a7288e01ec547869d095a04f40b5944921ca262446a82b91da901ee0b5803f0082016c02e803d034e511c256813d00ee01e4210807b0d321a7c5458a6f271629ec33d8899194a39342918a73016a024429d467b9882039c5498e4d14e613944fb853b8a76297a03dc03f00ba010402d803d289201ec03e8ed5119a233c64c89ad21ca2a4c0738a8b01da1bfc3d04421807e0174020805b007a05aca2481a7288e1874256813d00f601f4210867f0d622a2c07686ff1f0a1e82210c2a50fcd069e256813d02d6069c5378421151e19ec54580ed0d4a1c743ba8ed48e3b1aac03d807d11a6233c0ed89ad0f421bf4430864b0a461c7233dc4210cf62a3a3bac2a521e919ee07388211525108615c81a714de1a9c256813d1daa319c4e3883c834f10840cc84ad034e2134356867b1c0e50ec3ba81350ee22a5c78a8a8f10ba20dc4548a6b1526046c1a988db991223269d4816690bb20d453d484da716039c7308a7b10ba2a4a0d3c6ad03322a2c46d8a8f1cc219ec11a8f15034e0dcc0088a6b10a229ea210c19908422a2c42688c9151d213654586ad034e00444268a7a91b72a2c464c83f106622f620b8a928843100c35684ad03321084547938b01ce00bc53d8a931186217433b8e8b026a19246d794df02cd21763b8882f152d108635684212a9622f45494507812e145c27cc0ef0111108620184ad243a0fbc356819914e6232454987310c9636bc21084f90a0e4ffc02c450780a6059c09a8051152e014c41a942d14f604746878f8089f31cc432583b70a521f548a887f30fde29dc54b85db0b8a160440a44ad807e0174020805b007a05aca2484ad14be141c54784f91526236c42e8a7e91b70abc0a4869d121632c476a485d8a0e2a3c27c8a93107e2a2c42e86a714de232635488bd908229ec454c4dd1056210c54b8a6b0ee2503c440ccb9181d21762838a8f095a297c15784f9152620fc54586a900f601dc4158a970ee21fec33b8a6702e200b446681aa90af20ac54b44f98a0e2a3c25684f914bd20f6299892289f320f454582af007e0174020805b007a05ac79a944702921a7476a88cd18ce271c3bf85230fea00fc02e804100b600f4a24861d193218f41db8c9d0faa299c13184f905023a5c539483d9066105a283c03f00ba010402d803d02d651244108a9301ce2a2c28386fd0dfe3d7453f450782d6208454980e701da2a2c2568a5f00f601dc03c807d107a215c53d87e500521f9c614852314de0a9453986a50122141a42bc8211526039c545884d90a21184535483d807e0174020805b007a05aca24807b00fa19fc35587a1288e3fbc7cd48218fd629ac64d8a8b0d6211823f5c84910623242256c4ad151e14ec5458c9b15261dec3d8ca6b0f1320ec4288c908ef70ca496d453b81ce1ac411988dd152629ec4248a6a895b00fc02e804100b600f429b853b011612b4a23869d05721dec64989228ef701dc03c82b9016912b62568a930a76120c415883f108229ac54b8a8b14f61dc43548b9b281e19d432892cf013a20f41d78daf197215aa256c53b011614dc03b80790ef6120c5358329016a22646468c4113921dfc53f87f314ee12b4539892309ce19fc8ee44ad813a199c256477f8d3a248a3bdc2a5056a0a3c1948a6a8a77120c535853b0525120e4218a93106e105e3f78a9682d71fc420b848302d51db629b8a8e8e3b0edc7e2453b8576298a241ca93090629ac525884310922a3c1198a7a89072374547882b0a7505ae0b58a8b0fe22a4c3fb882d152d05ae0b584831d6629fa241ca5f0fe22a4c24181710dee233438e877a8def052403d8077055a068a241c4171fa905ae52f84170332017402d8041007a00fc4e28483288e05ac0b7813500ae082437b8a8b0ed24cec33c46f78fe22a4c20b807b00fa1c4434c883f151e19dc3a487a1135618cc3bd445f8e46117c79c44838332271420b84830dee3ce454546f78332271424187f11526105c41f8a8f1a0e3a2c2b2c6f70ced120e3f88a93082e192422f8a8b107e326c547445f8ed21ff437d848308be3aa2230c37314c5) (ReplayFast.packedGroup 6 0x1dc4028867d081217a43fb855912d501ce3f787f90ff61cfc40b8cc5006205740aa813d02461fdc0398b852b322682039cd6924ae45dc8de8073108627b42e889ad161e2a84a8e8b091e8a25fc4c38bc72b26238c62889d9054a116c4064073807a2c645a78ab514622da459f913f16062dec15a877f1382271c64c893d18ce2f340fb94d71a9e01cc1e08ef710be47a42c789810ae526b6421885693432c5c5c28b0105f626824d4cc010c2926865598b67170a2de4a558b71172a4ff24b5c0710eee135412e861118021ef24a0c03112d6453239fc0310e7e25044b5c7ef2391250639f88bb02b24514018813502ba005c3f788df0e6e2054143829f121f2b5c57488f3906e2bb246fd14520aa451a45ed14511791cfe45d8159228a1cfc45ec54d21111cfe018914d1ffa22ec0ac9145026a05740aa80170e7e1dc433e8409236e01bc03885e904ba18543fb87bd200e047a39fc155006204f40ae813511763ff48a688df11e64fac92b878f0ff217cc3fb873f16f22cac45e8b708e7f22ec0188ffd229a1fdc0aa813d02ba04d446f88f3237a210c5968b7b0a661cfa479cab310862ad239fc03d0ff21fdc0ae8d6902aa4fac92b878f0be604f409182b3117a318c4218923169e2da44e089c7137e13ac64c8c67179a0ddc82e80730e7e4aba45ec03d169a2d9c5c288bd27f9237e58b8b0f15422c64583853315ae1fdc58991312b2500c645d813502ba055413480110062237c4798c031f5923ce13480110062039c47986d50102517a479c0e704d2004401893d128bd237e13488bb002200c41198d3728bd234eae58b20917b326481348bba2e204d460188a995be2b5c428884915ce039c575489195ba2b8456f8a9d19de2b6243ecb5527462dc242ec85710922aa45a98b5727fa2d5242bcb11161e2a849fe8b12886b1b3421a484b90962ad2426c7dd12462934558877f16c9212e4208aa890432d2c2c68b3a8fd7448c59f422f845e185a2ebc1650bae194a3d8d41d102a0964688478984b61ad4afd477584b2343a3b6c54101223e4a37bc2c7186e0b1c360816304b607448d387332bb6193a33dc7331bc9167e78581611a210896396907511761ffc11244f78d6632e2012c03d0a42168c4ad858b1932310464e8024895b1b3485e44839696039c5a641a7a87212a43df40779ba602f2031cadb15ba0244295805d8bb63bfa02dc651075e2f9a020cb0d288a2d6201fc59b1c59007601e801d10fa00da01ec05b007e017401e804109063a6c03b8a8f095a2a4c0738a8b0f1229ac0d38a97107229ec3f8944900c6296caca8a6f0fe629dc27585db1fe5069e0d384ad80ee2a3c0318a5b0fd6326c53594451515120e0318a5b090646ac531448380c6296c03b8a8f058a298a217c731176a57720b7c61d286901f626a8def0c2101ee26a800c80f31b3426e8d890ad640dc7d0825b0eee003408d8fab009a1852004cfa100121cdc5da407794c6120c03b8a7b108220d445e40778a6e05bc2568a5f00f601dc03c842f00fa248c4e48c8d016a022c0488c3114e501f602d803f00ba00f4020806314b605bc21795f91d361b1c160807d09ee2a2c549825b192e3e842cf94f2885f14dc0b7806314b60b0403d8a6f007619ec54181890baa47d41f78a8b00fa10ba33dc07b0d1e0fe4217459f86aa215a27bc16f00c6296c03e868f151629bc3988fa082df14dc01f804100b6017401e944700f6018c52d816f1246305c03e869b15062a2c53781891dda45cc8e5416f807e010402d805d007a511c33d8a9709ee29ec0318a5b1382271c5d9816f0b3e475c541459f895a297c1a48a67005a2a4c0318a5b0582195434188331516096c2cf873717d22ed46f8459f80c6296c7d0912482df167c0b7806314b60b045fd8bb509b61cdc87390088cf7018c52d82c1095a297c03d805d00b6010401e803f06aa1fec6dc87ef14ce3a6c549802d1382305a27bc06314b60b0441a8ccf152d12b62568a7b00c6296c15e8841109e212c5498a6b0dee2a2a256c06314b60af433d84ad1f4629fa256c53700c6296c15e807b00ee017402d804100f200f401f8cad1d36305c4e48c8d016a022c14884f7151612b4241c48314d519ee0318a5b195a19ea3abc69b124519ee537853700f6018c52d807700ba016c0208079007a00fc74d868f224a24c45d988a1138e02d460b808b248e29fa03dc67b00f51c760b184168cf719ec1588a5e8cf7298c6688a970cf6217237bc25b284e0ca45fd839d06a6473a33dca6305620adc52f8a6b095a19ea34cc73b28b519ee0b78cd1152d12b60318a5b19ea12b43ab45498ee64d9229dc6c1192d12b612d84170652057c46884619a1e04745f4945a88430d54ab3920e80fb018c52d86950d1229fcafc8a8280f70adc535406380fa2a3c15c807d151e018c210807b0b3d1086031807d151e05be4198a8a80f7018c03e8a8f00f620dc535407b80c600fc02e804100b600f40b78a5f0fe2512403e8a8f00f63a6c53186910576105c09e8ed511962fcc4794417865249820b7c07d151e09a402d803f00ba00f4020807b1d361a440cc87f30fe21fd453b944914ce098c0b78ed529b604f4398864d0d7e26820b7c05b007e017401e804100f63a6c03e8a8f0faa29244664063917a016c01f805d007a010403d8e9b00fa2a3c348841714be))) (q (q (ReplayFast.packedGroup 6 0x2d1c58f86ff21f505e629c8e3b02f22294aa045399c522d1c35c8e3b02f255044e685390aa600ec2fb8adc8a7314e4714ce3b02f25504008800b169e20b45a586cb1ca62c7c2a98e290fd9394e71d8b3102f25504008800b169e27348808b448a7314e45a3417982f22cc471dc4cd1686153c71487e8899b38ec5a58839001617cc2664e29858a2b7229cd05115b913363978e2082f3133456182cb1c522d3c29c8b430fce05e40da87e88a7313345618539195a2b7229ccb47099a2b0c7148b4f0fba120c4e68b450a7205e458f4e29899a2b0c7148d99169538a6402878f0e5e22960088a60901f2c2c4188e290015133604889cd168a1f747298b1f1d8e254c5e3880f161613345a78e570905133645286cb0999203e4e68b450122394c58f8ec712a62f1ca228b4b1cb22d3c452880f0d722d1a72cc9cd168a02447298b1f1d8e254c5e394451696395e6b68e589ca750bc56e48a5914a38ee85d8adc914b20144528f6e9c471fdc07649cd9c46002c71d8b4f139a392e58587dd1076120a723c7ff169138ee711800b139a38b64188b0a9c4727345858e2301ce2d3c714c01110922d0a711c0111686273458588511695387e5d58bb0939b273468dd07315b927361b889cd1a362d2a4e6ce2315ba1f741618fd1139a387a711c00b10722d0a70fce1f1c462d1a70fcb4d1bf2387c16489130caa42d456e4e1f969a19540058e1f06e236f456e8d1b058632ec5a589d51d7a1fc45304e239cce2d3270fc7d71cd1026e51f809b261d21f643e93dd01ce2dba463c8c710251ec6aa587b08f0701c43c191869c035534326445f8d52117a6fbcd450df619bc8354df5921e207a6f8c05507c62f9c32f4de5927a256a6e7cbb510291ec63988e110d522ed421787b0986f0fe451e491d83ae075413d474dab823f9a236d13b02020a721d1c3a308da247461b42df81ce0afc20b874d03820b7a6e4c54f1945370e435844a9b732ca42a392348b3f1b1c2df8c5d0b3d36ce03385129b4b01c4036949a9b2b3c4c5754d8d851a145a6c0c1d9144935be9fc8ad69a0f341c5504d558b7a1cdc1ee93189a6b2fa440a8d1104b2286a68fc3291cae20542de806a99eb33d45904d07960e1a9458a4cf58d262d520c1c1832b0933ce029950304022e6a24cc49f0932106a2a2cb2d16ba15142ae8a45255e47c43b88dc899db0af48ad4ccfaaa6498a4d2c363134932c651282ee9937013428b4c958a662cb2649c3a914f5324604e927b00b131f6199865298c71afc7854c5987c6125261fc1d703b229ea61ec209002e05a261bc46d079d2f3e0768bce8cf7058c15e867b215d30b615b8b1097cf2a3428b4bd58fea49125e7d02516f12e563eb829f053a05c45ca4bb18e1e1c343074baf96b6487c2e787f916992ea6798827a974f15e42ba907f0b121e8a435c86b127115be07882d10add2e6683a8b7a83a30a3414481d0972f13ac56148e991d22cda5cac33d15052a5e164959520ce1152549cb6501ce2da20a6c3c717e218e40f9814c8e2728543898b44951f21643074a8b9586284c55f4a878d264282541cd7314d12a06558882d156929fe55a882f155100f601e8db28a3300f428c4981807a26024b0c03d12c129ee01e8b9894ef00f481341c5807a0712539c03d26d909ee01e827a808b00f40224a6f807a557a17bc03d05ed0efe01e83be94d700f47804a67807a550a531c03d2045297e01e8ef683eb00f40fa49b1807a26c2453c03d114d053601e814c94b700f4a874a4d807a2e9a38fc03d0e3d1c4e01e871289e700f42794a49807a2ea2239c03d08e5141601e8504946f00f48c94a25807a47a24f8c03d205d27b601e8e3a93bb00f48084043807a010a488c03d122126b601e8f70934300f47ff496b807a3cea4a0c03d1e45243e01e8e5a877b00f41de48cb807a39f245dc03d1d09221e01e8b96902700f44094859807a2162435c03d10d5017e01e805e90d300f44344883807a221a025c03d00951e8e01e88828e7f00f45d7460f807a347a274c03d1c8d131601e8cec88cf13a4586402795ba0ecc01e85db07f2186c54e8149140232fc01a853512c21324a84901120ee0f141dd897f1196009c26281ac88b70fe429385a288631a4c49743e9897217c218ad4a91d322aaa126d0e516d22cfca6595770c7904be038877709aa489a039c7bd121a0972018c0311176056409a815d02aa04f439f894100e63ff43fa83e9049a04bc1b6845a849b3ff43f88d690fe6137436b93eb23a21bf418a92f10f460ae41264315969a2e1c59e8b712b3e2de2097c941117600c40398ffd0fe6005c0ac8d0f0fe2119c1f4815d02aa04bc40a91d11b521b5c24a8431265247e408185f0825f22ec0ac803100e63ff468787f102ba0fa46b489410fe61fd4955873f026a055409e86fd17d204bc18a811904360b4c152800d054608a419e82370f7e19fc3d18b4d16ce2e1c5b88b790bb6183c31d47a39246270464c863b16d620dc587412f8c2a04bc6d2845b8546243a1f4c941117600c40398ffd0fe6056468787f10e7e04d400b845b05160a1c40a8be90e6e11943d183e909ba1acca4381190c2a041c07e47a3a6e213548b98df288b701cc0188a81121d0fa609a815d002e0fa4ac284090cfa1e8c3d48815092a36a2039c9410e7e00c445d8159026a05740aa801700e6) (ReplayFast.packedGroup 6 0x291652280191d561af46938979165a2dcc6fc8ab50d264a2c5328b891f721f649c7895f10ca2f344f1881f0cd60cf40b8910494cb299454b80191617365492e4a97a95a30a2532c5cb148b1aac75549ab8a82310c28049798d862bac1b986c3211a25a600c8c568bf70edc5cc422d858a2baa0dec22d289d00660de8ab5214e00620dec1bd003200443fc8aeb010217ec5b987e50aa2550490087db129a1fec3fb8c7a8bf706f457580810332006400887f91c9a55049008c4112f20dcc00887f900322914726946b2a822d747b795650bf6120a0decaeb20e606f2108c135032506f600c86c91edd00660088b5d0ff210745968019148a13ac29687f70ff62754108867f0d7a1ac45b494cb16e64abca8487db123605c47d381bd15d5084610887fb13aa1fdc5bd801116ba2cb429687f9083a13ac522801915d60204568826312622dcc94587db14c924c61b980110ee23014888958d0f43101c80f42119de600620decc0315a1049e2738cf0803324c45b480190c362e04596869700221fe420e8a4509d6388c850401980322dcc59689311ede55a4606801117022da4a1586dd01da049c0de8be4824f2da46068ab5024e3c740decbc31335049e37f801116ba1fe420e85850b121a5c5188447037a32644d581270f4106f637f861d008618ea093c245042209ea00ccb7317022cb44988b6900221fdc5bd80ed2506532c4b48bc7133a2f940de8c0d16d21a5c00887f9083a28c452c863b078a0eec0f581270ff6275451280191786259a4b4c7f701da2dec0088931170225a494b8b73181a2da400887f9083a28c43fd8bc313aa266c5f28f1d03b207542218447144a00665228018926300445ae8b2d152e2ad45c087f9083a24c4aac8b7292632a5c55a8b2d17021a94008942b16162b443558b5d1e7e14b40b88e8b076e00d41568eb1126223546ac8aeb06e62c62585c02f17021aac46e8b1900224a4254bd3f915d50ec61d8864a8e671ccc9644a6180b2469c07c8290948f0f1c6268ecc90bb449c5ac47d181262932301c8050b9a180c52384671496315c42488470fee1fe43fd8b4316ae275417d8a61293e1f6c3118a970cfe1b2436586bd16422aa4722811114ee326428e885d0fa2227c40683bb0b26010a54bc849100a315c2e68a4b0fee2d5c530949f0c461f6c3fc8b4309d627544238a97158a4e5401687cf11f62b7c85d8aa91f16466c5908cf514ed2a5e04088a894c3201462b8a4b0ee21ac46a888290cee0a644544a478c06291c1b991da948f180c523880524ba387435886bd0b9603363fe80cc9097212c8e14a478c06291c64391da948f0d548ed484b86ae0d6400686b1180a45b46a8948d070a0952301c8050b9a2ebc8a79315248a203c42087f90c062d0a0d3c25b0d6a069c33a460389d621043ea880527420d543fd91c31bce29849cf938716ae33445629395091a21fc158830118e62704478827f04fa212c60b813d04b60b045a98603148d29868e18de72b924e1a452cb07106e2cba407c7dd14811db63f7809a810b1f2c13280850c79134e20284d308791cbe5a68b0b1b3e20dc2fbcb4f0a731fbc5a844838d661dc427b91c6883b013c7108179009e00443974195947630ec5c84179809e346c073880f169d013e02789cd02f22d0c0ca92510bee2d2a0cac1950fba120c5a7800b10622c2c7258b310fba120c5a7800b10622c2c5a581791686013c4e68dbd083a2c7c2a986c909ba4e2c87e80391c32430a20ec41d1586013c55389cd25ae2d1220ec7dd09062d3c0058831161605e45a18b4b139a2d148ca823300562cc45a39101163d06560ca81791686002c4e68b450f1e20ec5308b0b0fe22d2430e841d193e465416485230aa62cc46de88a3163d10760bc8b430fe22d2420e853913aa013c55389cd168a2b0c1318f9b12b2262447d876d0a9e36f23b6c04f154e27345a281490fd20a94140808b1ef64a2220ec7d9001506567168a61139a2d140bc8b43114a06548ca8b311c5a2a5c58f83c7193e148c6de88dd0cfe0b240278aa704662d1c30d8feb0f3224a20cace2d169e05e45a188a5009e2a9c4e68b45158610745a58e3b11ee2f1c01c82ad1c962cc43b68b1f0d9213740ca90fc9c9705e45a18fd115b938ee7168b4f0a7227540278aa7139a4b745a24e2d914a0bcc29c89d5009e2a9c4e68b450fba120c19487f115862d240a48f9b131223ec72848a5914a392c00548a5914a2c2a714c2bf0466372454247978f7a135426d8797001914e63ff87f502f22d0c02789cd2af614e45618e2916160b241899195193e0a4454b8dbd0a46022cab74e298fea22965a787139062002a29cc7f516922d3c0058e2d139a2d143fa8b4f009e2a9c0bc8b430a722d2c2fb8b91131223ec4bf8bf300161c4c5a38ba515ba05c4161917c8e27013c55389cd168a05249c59353163e2cc415694131ae917de0278aa7139a2d1434f8687163e4e2c5a345398fea10745a744cd9072002a0bcc00b02f220bc5a741798fba20e4241404f95ba316c3ee81790906201471d8b31139a2d1c266804f0be600443f28553001614e458f404f82f2013c58587dd090621445a144cd968e1b3c58f87dd02f2120c4028e3b166227342668b430022002c29cc7530e25013e0bc80e70fba120c71d8b31139a2d1416687e70fe254fc3678b49009e)) (q (ReplayFast.packedGroup 6 0x3b44ea8abd04c600440278a0900162c3c0f682a72ae22c240488541045a0bf417f82470fce0a942ed83a70c5218ac2688c39122e207c4d6834304f513464a688f11cf50e9e2ed826310fe46c4887894d07ea39b44874247962603b455e8263048d0a9e61485b50a9e2054321850e8053275455e8263160e0bcc6d38029045a2c2461482478cfe456474e422d83da2c3c4ea8abd04c62824008800b09ce150411288f118720ddca7786290c56176c7208bbd1282207a112c9af1e824fe455041ed802206fa014cabd01ce2c54583862f0d2e1bfc30e8029039b139c153402996123f0c2a7851301ee34cc50b40258032154c3f286cf0022002c0738025184a00a4558883b154100a62a98019004a30949e887e50d9e1b0c3f480290fe6004400580e7039a2d945b78b15159a1fd44ea81ed1dc21bf412341cd8fe2154c0128c250022002c0e6883b162507362a98c2527a2004400580e71f9a073413184d0839b00440058553184a00a493e80110016154c61287e50d861fcc02787d72b7620ec58740258aa61fa415287e50d9e1b0c01480e7004a327c3f880ed15c607343fa89d51e6e2b9c57293e715722b8454e8d7f1f3a26ea0e6c0e715ce1fc457285530fca1b3c0128a9d0aa61f943618ae101ce00a42a987f300223b9c64f87f101da013c0058ab91f362a1c4bf40258022002c073945e80330734012822d271625a400c8025074e08b46db8ad1039a1b2459f822516d22e24048837f0fb214ac9c5923b0a4a2ad499182ad15d60b0c32c826319762c0a32cc28111e20ddc47185212196532a292d445004908b60e680250d9214942a986590a4a00940e685530d921fb4116812a8a4b00640e680250d922e242928ad111ba4a8a292c3a7167e14942e5801916ba561caa0804f09ce08945b48b730c3623f45c482690f2a2ad499186871a260f045ae8b3f14622a54048909b129a168c5f983fd14c51e561d385cb2a822d7459f8019009e139c1128b6916e6186c47e8c5721362bac1318dbf160500960e683a7003200942e586b70f2a154c32c91d28f2b006492e402580322e245c081cd1ede0094aca922a804b3dbc00c8b891f722e041128b69239a00945b98d2715d60b0c5ca4025874e073400c845515a22cfc0488ab5044a2da4027837f170247342958b891f721f64156802507de00e47b786b724ba154c7159041002e452232cce2b15d513261e4858b180d0c6e4f0893d13c625442c784ff01ae15ca0e6c3a7167e006432c804f09ce2bac1129577165a2da45c48a310076150418d8ad1211e0244280894d12a62fcc5e38c5b11fa2dcc264940d0c361a143f18265027a2c0c0e68171198219943b28a66839b0b140e6917d0d963dba18dc795027a2bac18d897918b62ad4112951318c2195415f8b2d074e2cfc2a086dd0032196402784e72aee2da45c48a311f7234dc51181690ffe022c14681e913aa14044d588a3129a254c1f88621122e2f1c42f89ad126a38ca3cacaeb12f2316c55a82252a26318400c83a7165a19640278b81057e2cfc2a084e72aee2e24149808b18d6140419e894d12a630e45d98eb11f721f643ca881e92f32bac15f8b2d074e2cfc2a080190cb2013c27382252aee2da45c48b730c361a143cc895b104d0c6e1d38b3f0032196402784e715d608945968b6912f22c0c5228a6516e6423c2a082bf21f24dcc542831b006205a2532ca45074e2cfc00c8659009e139c112908f12f22c0c5758019171243e4a899284948b2bac16291ab044a532c00c8659009e2cb41d38b3f16d22e245b992cb0d0a302a4bcc0190cb20b5c4014659844a0e9c5758bc126aa0e9c2e58aeb18b60e9c2e58aeb2a262e0415f8225167e55dc5968b6906fe149c69b8a23011614044a98bc71ada3ab2264c019074e2cfc1128b6916e6172c30d804f09ce3e921d3caeb044a2da44bc8b730c36006447e86590f1e2e2451883a716ba372401590bb15a24c8c5968c2f156a00d4945853509920edc1dd83c527b2013c7dc84eb13ba356c850892704ca1d8c20d8bbd17390e9e29885f312f22dcc00c88fd0cb208945b48b891462315c85d837323360b0c55a867f165a4a2c91d803513ba249c446914b074e257c5e69317198205d453d43a780322e245188ab512f22dcc47e822516d20e9c14e84e9067a5104541497980322e24575865926a61ac41b992a28cb3006492e8a6523a517ee025894a86eb154480742259616089452285fa844b29147b78979165a2cfc29382250d562c2c5228b1904662b4432c833d15d64ecc55a8f3f1d160edc99e895711420dd41e94659844a2c2c87a82a504662b4459f86ab148a2c644bc8b991002275417a82631ff22bac1db93f90cb12e665858225046625e45968b3f0a4e00643558b890fb2013c57593f91e7e06347459499076e0ebc99e8e61129a1d24543cc392af908965758b0b148a08942fdcd291edd08965438019171229142fd932512f22dcc9458b0b0fb22cb459f85cb0a4e013c1d3886523a6278c35e82250e9255f2543c01917122dcc5858979165a2dec9658623173234a49fc837f0b962ad47dc8a86973329147b745fb92f22cb429a80191616200402784eb171225e45b9928b148a2cb41d3895b23a631049fc86bd1a522ad40408693267a30dc2fd4b0b92d2291600c8b0b148a2cfc532cfd115d5) (ReplayFast.packedGroup 6 0x2bc05e89d500165654162882d150213c40128553055a14ac7e38ae7083a38ac35b85ca817b0094008800b005602f493a929c858b004488c40bd804a00ac01280112446002a057c0af08a9009601282c5017a06d64228ae6817b06d405e86c911ba158205ec4f122060b142d080bd036a36643fc862d1ad20444448462d8fee02f22fac9171f7506d61628ab909e2390c16280bd0ff210742fa8cbf036917d601282c510922b5c6fc8ae1017a1fe420e8025058a165c27385a115c6485440b861b18ee426a2d0c5a109e2390c16280bd0ff210742fa8ae71aa21fec15289d51f8e2ae22fac84500491686278856111ba327c35b85548ac30b14012884915ad109e86384fc858b109c15f82c5054a02f427890730a461fe401288050ff62124495452584220a7a213c0bd09e20b142aa90730fce1b2438a43918a3a358a162c805058a309452542c5984a02f43fd80bd19461fe401284f1100a42ec3f28ec10d9221247754179908a2c5205ec025009f20bc005402595be02f402786c3004902f605e8b59100a16840bc8adf19a2211c586417989e2013c16286b70b9610745a98b551baa05e2162cadf004b02f40124179958a139c05e8b590fb6429430d8711129a254c4a888e3178e275c6478271101902f61628b5f09e205e42e5841d009e1b243f380bd161a2b7c15f87fb158a4e54a904179809e1b240bc82c516be32946028427149e120a162d2a102f3013c36480bd86e62b7a027c04f017a2b1427885f4817b13c40278b2104d20b141c881790b9620044ea939506022b7c789879316a602f455487c91fa50e4602782c509ce336c05e42c5812213c473a804f24521fe420e8dd520b2255c4a888fb13ae0b1498189d4858b2d64402830104c620347a0871115521f4c5a940bd80762c8405e917e809f13c44028b0d009e2b1473a8c5705521fe420e81b59f8e5832027c1b5009e2d6435e84f10aaa55aa0dacb2109e22d4c0da85cb16aa375430189b8836b13c4027948916b104c61628ade809f1e3c4da4025900a0dcc525400f801e14940988011001e00a44ea80250032039c5668b290fe206d459d80e70a821fcc02784e716ee03b4a2c800b0682176c40f8ae713c20afc040867f24722d941e3861d0f3106d6073854f0cd904c601489d5001e00640128011001617cc073826305ea0e4431787f3139a1494a2c8b29055204c461485b50a9e1fc433f86c50d562ddc2898ab116de022c01a862312c209fa098c2a914520bd41318341167625ec0da84e70122150447888f91fb630e43308c5112120b9c280856102620ee440f8bbd000a087437488870ec618b2292c0111076002a1c8c00f0022002c41d8390874f307c5514391801e00a44ea82630022002c1a080190fe20044073945916ca002c07687f316ee013c30e81cd89d657420dacb3b12f6139c63240298fea0062007c0190fea006400887f3009e13ac00c80250052003c0da81cd15c200443f9804f01ce1fc4005818b0bb62b9c123cae515b23fcc571418b9bf21aac614818a839b006401289d50052003c0da80110fe61fc40738c2505860dcc7e88523039a37e435592210cfe013c076800b0bb60e4491a83a704c6091c5068b271cd62a8c31190dd1eea334c88783fd131a0d0c1d0cf5b14f5091e12383a0874f3aec564424784c60ab4000824687432abc61b8aac848f176c66e881f0122278c18d895111ea21947fd8f89078629ba0e6cfd100320dcc33f8c250a4600940da80110fe6013c07387f101da002c71a8ac715262c8c50e8fbf16c62cd41318091186e2d846068aab055a07341408e871d7e0e9c3148a6b0b161c0c2218fa9048d073647888f911f630e41bb887f18a204e440f92bb0c560e844a041b580221fcc02787f10016039c8ca8c9f11ba0b24291867f1b7a14945918b6315c230dc0da8417039a2d82292c2c9193e039c6fc8c710c16047462e945a801f1fcc3f880e70c5e003c8ca8c9f11ba0b24291867f1b7a14943bd8c1315b62b649f3813d0116291a292c8dd193e0b2431780e7082e06d436a81cd98e234dc30595bf28b5003e00887f3009e1fc40078c290b6a153c7e8867f0a1e3cdc6da83b701ce13ac877862f27ce3f92007c7f313aa003c56082631b7a07343f88b390c3a039c59d8959127e2a944c68c0d0e2d07360088e36801f00443f9804f09ce18bc07387f101da002c0e68b29157e2c9c00782630c3a14946748aa28a4b28342738c0d164a1f5c470899d054d073600887f3009e139c31780e70fe203b41e385410a4a0b3460687e71ad219fc91093430399149600887f3009e039c3f880ed001618bc63084e728ea1f640e6826325ae2abc37f8dfa839b1504273862f13fa2b2c77a93db118a36ac4bf808f045900a63f98b0713aa0044073804f00521fc458981cd161e33f43a78d072ae22c242a08ad70022002c0408c371d3911fe0b28d0e854f1bb43778445088e30fa123c58b0786131c221847e845b2f7447186ed0dde099c0f6c447088607b20e6c7f11626039c0768011009e282458a8b07001618bc34b86ff0c3a0734ab88b0929fa15046d5897f011e2f74640891d17c907b60ea8a4c839b153c6518ad68053004402780e7162a2c1c4ea8abd04c61fc40768b13005207b434b86ff0c3a073458485b50a9e06fc28784eb076e3f920f6cb1301ce)))) (q (q (q (ReplayFast.packedGroup 6 0x35458380a7161e0f1c0318b130c3a044440284f1029e19b4ab88f45157a190c9fd8cf112a6255c4a88b11178e23ec4eb8c5b0c7e02f4406827124c9035603180a702220094008800b105a02bc27880d5029e19b46e9882115ce316c9f040d589ca035401281a30a46018c05381110022002c41680af033610742c681bf042a0b2446e867f044a2b6488d8ae0844b029c03180250022002c4168b771aa20f9210acabf158e2b2c54d869f223506fe20e858d01aa018c0538111004a0044005882d015e13c44028373037e0c2c35893e4837f00940318011100a43e4401419b89e2172c0cd82c306e6354433f8b2916ca51d45bb83c70c3a2e7a0cdc4f10b962ae41198ae681ab009403180a70022002c41680af09e251cc27287d901aa1634405841d0b96200435889d506e6066c57040d589e200940d180a704d202bc2728011001620b4a39852300c6044440292e713ae203418089d5100210742ed80d504e209cc4b1957905860dcc4a689531aa219fc1bb8bc712862fbc88a40d589e22014012801100c6029c08880af04d2139497389d7101a0c044ea8801083a002c3ec882d28e606fc1618d511ad203544a141bf95c209a42a9419b84c6066c7d388e318a223c47a083a68347018c0538111004a0044057880509e2327c0d1841d09ca16340df8d6924424f9422a894324ea035413189d4837f20140128011001602bc41680a7193e329418541a3900a0094008800b015e20b40538c9f061613c465285ca833718746c540d589ce13c4471809112fe2534abc8bb91afe0e9a053c063004a00440058831015e2014278819b24462c1c5048b13037e1af427285270fce0a940538233157a02441218aa1059e3cfc01a81711d1606341db94991ff60e7c1d7894d12a6255c7308c3906ee245c63388a10e923904642822505ae200420e8f450bb655f42b88fbb008a110c06a821514d6068a112c19b004a00440058831244620140578b0700c62c4c0df80a704662af435e82431e7e3a2c1db8ffb12ae23ec4ea8e0904c60892121c0250022002c418819b1add029e29384e509e2172c588841d1e8a0fe461b85db0b461a4c04880a71541066e03180250022002c05784f11bf2066c2e5841d0486329c5388f130a4613942ed8a2712b6257c6208bcd20b24cd49cb919707f21e143498a9c848713942958242833702bc01286ab0336062a121c0250022002c416806316ee02bc27885cb26de502c9188a3d0839018e0128011001620c441680af100a1b74031862f0ffa1074273858d048631bc22d8cfd0a5615045388b2914524dbc540940b006a48c42ed882713ba17144ad895f124e0f0c1dc893d179a15c418384991c4d150605780250a56018c3178011001620b4418824318de1ff420e858d24462c1c58890750bb60fe41db85c488b7090c05780630ffa10740128011001620b422d86bd159a2ca49b780910a82196482c445b80c6090c39684f1015e1ff420e858d004a004400587e70fca192c32682a50a460edc09e8c07129a255c1bb88fb0ffe27549df8bf71515090e27880af00c61ff40128011001620c440286ab21ea218415285230336062c3ff892a83370094008800b0466066a031c6dd004a0044005882d015e201427885f300c6090c1628c9f11ba148c33f83e504662ca4a2c8b6515021ff492d83c7083a20842ed8c070b8a25344a983f107ea245c5d985711d6211ac5d0844a87cb009416282c9015e004400584f10b96488420e858d07ca2c8c5b08fbf08b62b8404592df01060a7a1f2c4f10b9610742c68025058a139400888dd015e1b5433f8c9f0a460b2400583e5141a2c9455186c512fe261c34b8c51007d1b1630d858d100a363c9838697129a55e427e808b011e297c0918a228d2f176c30d8bf3122e277498b93590ae20fec6e143e589e2172c20e858d004a13940088c9f0a460b24057800b078e301c4a683772202004400583e5144e2f8471442c5804a00440058831015e20142789223160e2c3c550864304660f1c34f85cb162255c47a2861b1a2604f47148ad6848713c440280250022002c057882d00c60c2c16285cb083a139c4a18243157e44045634243804a004400580af00c62014416830b058a13c42e5841d09ce250c3eb883104862c8c5dc80912af219663d7894c848713c42e5841d09ce186c32c8b0715460ab40a4824318ca35d2121c2630485196627885cb083a139c04892d70a821f8c550824393aa49d4121430b959a2ca45b28a8128e202442a08149055a1f347528f92858b35440128011001620b418582c315ce0c2c16180250022002c27887690d6219d41f787fd083a1ffc4ea852b1bb20b144ad430b80c60094008800b106202bc2789223157a2c1c5878aa10d623f540a4869f02e257c43e68a8880c70094008800b106213c4336865918b61ae46069223157a3aa418583ef0ffa018a32cc66d004a00440058831015e19646e98b07161e44045884659804a0044005882d015e1962336c0250022002c41680af1b32541432ccb2916ca44049b746438a822c1a318c0572ae518b607c86188b430a0447888f911c6314431885028ac30f1c34f8a588aa713c4121445589ce283a0c5c6ab06e6062a185c011217636d2162cd0b157102f63e38ad7061626ba057c02500560094008800b2446201401280110aa6) (ReplayFast.packedGroup 6 0x4b433442558e92083c3ae856b241e2b8c3fd8e110d52540479b9143228a016404e851707b64b348db8d530da10546575802715d21f543fc83b309461d2456c8a010f96187431586290c461ba45708ae30d5244e43fd817115aa29ec5d58221117e0b9c94990bf06062ae412a8ff102a227cc54e412d8faa238c09688c718a60d6c4d842c58f1e17cc56c802715d226fc493843b15c61a3c1fc875d0eb6248c056c0b108e502561ba802f15b21fdc5728523004e2ba404a895f06ee2f3421d83cf15c5025601783750ff20ecc56c87f715ca2b74291802715d22804246849d012a02b45f98661122e0f3c57187710ff62b5434080b90b260c142bb8573088e11142e68829067a0ba451b826703ae29ea056c7f907662b6456e802715d226fc21d8ae3144e1a3c1e785cd13261fbc57583a30b26248c8ef82c5015a02a456a80b9060a221224ec7f907662b6456e802715d2110c24e843b15c6188c1e7898d0fde2664575870d0dd912763fc8add088628045ee89170ff62b543f78aeb0b221c342b886f10dda17640ec81d70c5229ea246c7f907662b6456e802715d212345f98bdd0cc20f3c57187710ff62b5434081d5004e2ba43ea870f06061bbc37887cb0c3a0bb4570856d1cb912363fc83b315b2009c574843b15c6289c31183cf0b9a26343f7899915d60e8c38791df058a1bbc0ea8ad4812b1fe456e802f0a46009c57483750f1e17cc56c8a010096252c04a89bf124e10ec571868f07f23044265841b0162248a21dc9bf15b2009c57487710fde2bac6298a9d0d6a0e8c85e825500d2534c49143a3804e545c57440958fde0dd4017802715d21fdc5728ad917e60f3c57187fb15aa1dc45008869116e1e3c3fc83b3007617cc2918aeb10862b5c08a8255012a534c70a825b078601a43de4095804e2ba45008869112e012c57287f915ba13c43ea89231382271c4e4848d1766323455c8095074600d41168a9d2a56384a1e7c68f1b09095656c802715d219fc34786a715c62a743b8940f04b635ac33a850304a90e8e4a5892109e218743148ae1079e54ac24d803515390dd60138ae915ce1fbc41f8aea859b009c57487ef274106d637e8d3a805f009c2ad402b8c3633045ff88c6804f00ac5758375004e2bb40088adf0cda21141668ae6805719c4013c6590d2e4d8c0178ae306ea2014953802b15b219b42f9849d15c220b46ff81b5153a1a1c8ca8ab90ffa009a1bac3a315da10ec575866d105e0dd456f8d2915cd0e8e33683a318362b621d1c43b15d6004456f87f915ba161c317866d09e200bc57181b5153a280401a86930a8e48541d991db07f2459c4ad895f127a2ecc2b88d931e5e0e8c349803507f2151c8b3895f1766364c5e6862317fa2ffc0ba844714f510ee336802f15c606d401c8a9d100a039c0078ae715be10ec56c86c50ff2556456e443b900a003c073843a8d8b20140078adf01ce2b9c41c8aec8cdb19b456d80250d0100be017800f004a2b6c9a9837515cd0b363fb849c805f2b7c3628ae701ce2bac012882f059a2b6c576849d0ee200ba362cadf06ea20e435cc67115d50dd6416884515da004456f42cd95be20bc3fb8aec805f039c575802515b64d4c56f86b1036a00bc4618e6122723a2c8109425115220bc4258aec836b0b340da8c0d11510b360da86b9001e00946148ada848f0eec31c41b58d8a06d456f800f0022153c84e93ca836b091c5758697288a06d2123d07d0be6476c34b86c501ce2b9c16687f106ea091a362c69715b6009400782cd0fd225943f3469795ae22a40078011281119b65768adb004a196657580e715ce003c41c8ade8c8715c4223844314d518ce36e86231e6654045b8456391ca232a2a9c7311e6a1aa40b291d08a8320348f987f92b3114ae8da8503a91a003222dc2b72a15115655387f9156d0f9615880911aea0a141328bab061a183a1e1c4d509b64e348d3800302020474654939a874f0ae475c43a586e2029c073949f16e5029e053800e869f094c3d3920e86173e842ac42d799a22b8a162c34f241e1ddc006811b292a18548a285b304b256ca139c4dd0a9a16d430c80cf0fe215ec289811d1a6601647028d54848713742a693210ad638e430b8259023642dc00642338d7e0f842a684dd044a10fc0b08038844b15348a28f04842b153489e41bf8886162c2b841a385764bfa0cdc4dd1f02053ea148d0e81ab31043e4925909fa13fc1d283c30fa218ac3138b6c817b1b0412d945d217902be031880518ae018c5838b11161a1fe420e916712b6158cb0640638022002c91180af0022002c0538b111412018c69490bb02562c3c5508b0727d6052401a80d51626215c3ac80bc81ab153c3f482a50292186c008800b0fae1ff43ff841d13aa18cc1318a3b119a263447881a91cf24c5c4718175117502f64bf8bf3222502be56b80a780221c4a031c01100164edc012c80509e20094008800b015e20c403180a7022203545838b0f162618741e380bd15420b142b0869f157a261c5e38c5113b2066c2e58b11083a55c47a287d7029d066e06a80250022002c41880a7017a0b1455e8b0f00c62c4c0578b0702222a842b0898718a228845e389d9131223ec34f83c70c3a488c40284f10d621fb4152896f14762754400841d2ae23d140a7cbeb0a0609cc40640bd804a00440058831015e)) (q (ReplayFast.packedGroup 6 0x2d141d982c5163e0f2c4e0802d10563672162c3b3069a2d2c1ad8b4f059a2b0c81b8aa7058a270464c802d1722391c57a42c586b62d3c162841d169a14dc3bf43b3869a2d2c20e8b4d0d361a7458f9037154d0e9e1ad8b4f069a2d2c1668ac3083a2d341d384dd09b62c7c8c18af5005a27041e5869b07662d121e5c2c5083a20f45a643b386b62d3c1a68b4b074e137458f8229083a2d3434786a7168e2a9c415851b16a10e9e179835b169e0b141a68b4b045210745a682cd15860e9c37e804d07662d143a0811d062e186457a8523005a2704415892316a219fc1a787be87670d6c5a7841d169a0ecc553882b16a2108456e43b386b62d3c162841d169a0b34561869d02920f2c4e084a4874f0d345a5835b169e08a420e8b4d0f7a094c90783a286b70d345a58229074e2d14398835b176a136c3de838b053a2b721adc73106b60eca1d3c229069a2d2c1c083a707c20d6c30387b307310f861d3834d169608a420e8b4d059a2b0c0a788150dfa1c945f48b49023a18741cb83990c320a9412d8523154e0f463bf869d029234fa1d3c34d169610745a682cd15860bcc18c8bb515ea16e426d87370f6e1ef433f825b071e2a9c30c82af0292148c634892287030e045da85b909b61cdc30a838f0f790e061ac835b17d21ecc6e8435b89b644846e787b5246d0d660a788151aa62fa21a6c381169e10745a688330a7108a620e8b4d059a2b0c158841d169a38fc5a883d11c7e2d44114833d083a2d343ea834d06b22d2c3de87bf029e1c94398873717d219fc5a48b45176a04746a986190b9a148c1d38923154e26fc35a8c390afa2d1a1acce3f07c22d421a6ce3f16a20d648e58adc86970d2c1a64359883a2d3426a906e845310745a6822906b611841ac800d09aa113e5a587ef089d11865a8835b083a2d3421d87b50f6644841e8444f907e2d3a21dcb4b07c310744198b4c86b70d6c5a5841d169a0f845a788331e950f861ad8b4b0703107441f8b4c86b70e241c08229083a2d3412d8aa706b615ac5a883a7168a0ecc1e8c82b169d0ece0a78fb6874f10745a682cd1586052434e882b169e053c40a86190dfa1c942918b490efe187469f435b87120e1420e8b4d0c2e185477c8b4f06b60e8e4158b5086b7279c56e42cd883a2d341ad882b05990d5e26a84db001a469c8ef835704a64d3a0d9c1b302290dd61a9925e86c3096c163839486b72d3c1ad8b4f065210745a68f4b06c22054687820102be05644198b4b15ba0aec0d194290f820a7c33790b486c33d2c20e8b4d20de08241b0837512ee113c56e43758652000c0af846086c30ca41ad816502c6343c19d945b023a1cc43be82bb15b90d6e20b8adc867701646878698813f01ac2d981a31f82184404f8383129e0c7662f8db2813f01ac12d83952396027c9ba42c5858a10745a6882b1b3e0b367ab8b50858b10745a682b1158509568a1942c843f248c907880e843b1b1c89e41b390c622da0abc823294e46041ac86ad0cea100c07f81571726058c6d790ab19fa1fbc95f914c82af529c8c080ff0fde0d649da83610ff2055c008821b12562bac4218ae882af4bd498a8025003103fe3568cd501fe1cac89e855123de49143fb80ff8d5a44f42a891ef036603fc3fd809a822f087417840ff81fe1ab466a83e129a206cc8ae8a9102ae045c10f86ad1abe44f41f080ff111e3354a6881b322ba2a4479594530bde15fc4018e6f005d087e07f86ad19aa0f84a6881b322ba2a440ab821f022f01548d280990fe6045ca64421f8d5a44f41f080ff111e3354a6881b322ba2a44795855123de1944a2985ef067634840178803147e15fca8c929b1c1a20c49528ad703620e5a0d9c6ad19aa03fc3a081571ad6085c0d984030132565a0d9c0ff0d5a0f843288cd52a024cfc3d281b2842f50ec8c0411791da118a07fc6ad227a15448f783e10ca2335410b873101fe04d4028924481ff03fc10b86ad07c23a3466a8741013a145c0778c15011103fe3568cd5042e1d041f080ff043e045c3b894dd1d1a54047bf800d013a100cacb421f8d5a335410b87230e821cc41f094d101fe045c746809d1a86145c40180ef043a0c7414c835d287644e210ed47703c5045e3568cd5042e1d0489e855107c219440ae818d19be0b5489c9173001a472c08b87a71182326c1cc42178d5a44f401c855107c253443288cd5043e085c39d872b18ba344428b809d013213b407887ef043a03fc3c582d528f60d441cc421d8d5a44f42a88cd5042e31741f094d11a22145c39d865123920274276856e842f1ab401c821f07c2194410b815d043a141c6d0421fa3de0f843568cd519b2532425384e2843b1ab41f0865102ba534466a915d234a145ca2994c900cd085e35683e129a2194466a8bd71d1a085c8ae91a517cd085e356856519a903fe14f83e129a21ab43288cd5031206345eb803901fe027403383d100b10546163915a825b096c240806a812b096c1ca8003217a0404a1d402f805e1534166402f8ff22b743fb8ae5102e148c0138ae90faa280456c802f0be60ecc1ba878f012a1d241628bdd0cc20ddc3f78aeb02a2238c02f875d043e085c110821d04aa2b8c570957f0ff61a6c3798ad5088e110c51b85670ada0b74290880d07de275c33a88cf0d6a0e9c54e405f8faa0ddc2518bf300be269c3b3868f07f2) (ReplayFast.packedGroup 6 0x28940bc40a793da25fa040c1350102119c8cd802721761272040c063079a04d48cd80812176009a040c081014e0e94057413581ce08fa098c4eb11ca266c0894081826a0b2c22181310102029c03183cd1b82366444587f9017a35a40768f6f11a619fc20e887d10a2217427590a0857f1fe405e4135804e0204221848d0906006405384670ff202f42c38063057e32bc85a8c03026a3474179839112b62124a4f9167160d12367b7848380c6113e3f783cc8887020422184f1004e0afca1783a28887009c9ef8063047e039c94a423f8032018c012887083571ff405e4179974e16142ba41138dde247437640818226018c04081418aaa328c01340818d6e0204013413180c61fdc1e64113814e14c4098802718b60afca898d3713f6288c0458067073e300c0b880a702262c3c4288b64822731840538179022621442218ab114522ca401a80b5113a319c5d981a90356364c0a0823f14f505e605380630fba2c540bc843b907210ea098c131004d0b3e3f783ca82631aac04040a780c60f3424180630262500c03180e700320094599848d233604c40538b0d059e113c24ec6b1126112360318c568263018c1e68063091a1fa43f3802913aa04c40538aa9161a155436186b716a62d5401387db23160e8c562448d8262029c0318b0d0fce1fa433f85230aa22c8424180e70d621af400c8b5516a6180c56f95091942113a241c7ef1edd04c6031813085ef0bdc4434131879a1fe427580bc814f029c36587e700c604c2053c063161a2d642338847014d12063f980bc88cf018c1e6444f80c60e945aa8b21158a1f6c1fc8535089e2d642338603014d119e29a83f90fb61fe405e84eb005227542908ff312b62d5c01687f10031113e3fc80bd09d6018c01489d501ce0064301802d29050e962278851074a2dba227c851089e1fe405e916712be2f345d983f90a5a212400c80e728162ac401a841b0fe23a040768d84889f2ca40738849003102be3fc80bd00c62c345508b11160e2af405791670032257c0738bb3130a2c5221dc3cb014f1fbc00c4063801e201401280a71ede2c249a9854f00c61fa421d8abc88870acc558443b857e009a014c029004d10762338b1316222c5458384eb1fe507ee09b81fa82f305e4586412b82860eca014c8010ff604ac01443379eb60cda095d27500164a8420e8fd10a9e20140958ca71edd04ae20e8fd102564d74005412b883a3f442a78805025642747b7412b8c5e1ffc20e80bd087635a47e880630016110c6e4812b159244d46178abf172e45ea221c41d1fa226d221dcfd1100a4d4c7b7441d8ff6002c3fa8019004a20c45e243e9857e0e8a19ac33516750f964ea8b008797002c5c343b3888e110c52643a784ae08321d1c29f010642d21adcbcd14c50d3e1588c16817b10745a680bd168620d43ef85f6866f299c33142cd945e3aba139c54b18f108a626e848282d705ac6d940bd817a107439740bd84522d4405e841d089e2d32114c43b017b02f411482c504e62d3a162c7a50f4e1cdc5f48bb50b7604741cc8615046e042425c800c84e702f411487a7083a2d344158b510ef21ddc2b5800d066e01347d54229817a10745a68229163e3e845538273169e0b141a7858104e62d3c1148b1f083a2d341668ac306b6090c1d1435b966210745a68dbd19f10d3e1398b4f083a2d341668ac304522c7c7d08aa7055e0d3c1ad882b12462d442a1824316610d6e1ad8b47069e08a458f8273169e3e8455380bd074e090c0a2904302360fa21d3c2cd15864a2420e8b4d1662271c5e689c1193a0b3456182af017a1d2450a8c1d2246166c2ce8a6b07c90d6e1398b4f083a2d341ad80bc869f08a458f8273169e3e8455380bd083a2d34162c691074d09ce20e8b4d059a2b0c1148b1f1f422a9c15782c50af620541798319065a09cc57a8b3104c6150c7a08c9d1382248c3bf867f0bde2d12162c41d169a0b345618229163e3e8455382af09ba16042da8d0f166209643e0867f0d7e2d148ff82cd1586052420e8b4d055e1f544e0914119f108a61148b45058a2d1c30d841d169a1a6c05e8749059a2b0c90691fc858b0b34561841d169a0ac405e8769169250ec08d8229058a2d3c20e8b4d168a1a6c1668ac3069e20546e782f30632136c7e08af5235a148c5538923029231a21a7c41d169a1a6c3ea8a150b0216d46878b3103d214fc1e389231382326462096051a9e14121a6cde31b9d0b1620e8b4d168a1a6c1d180bd0ee21dac5a3834f169108a605e841d169a0b14353868f154e2d1c3b8878904510b161628b49083a2d341668ac307662d3c1e5834d168d0f8612d853a87970b3456187f515ea098c20e8b4d0f123cd43d88aa7027a2cc4157904713823274944828087670b145a480bd083a2d341a783a7968e0d6e3b883a2869f0b34561841d169a0d368fe80bd0e92271c5e68d84858b02f420e8b4d0fe21dac114c3a3169d02f6114834d16960e9c16280bd154e0d6c5a7841d169a0d3c1d98b470d220f841e58b1f08c3137435f87b687c30d3c114834d16960e9c1ad8b4f059a2b0c20e8b4d138200b457a882b16a220a490793210c0e3d521d9c34d16960b141ad8b4f06e210745a686a9207226cc1d1434f84520d345a583a7058a0d6c5a7841d169a1d0408e8399069e0e8a162c35b169e0b34561841d169a))) (q (q (ReplayFast.packedGroup 6 0x1c04d421b800e086a283c0070da5141600393148a07001c70544e3800e484226bc0070a5d13360039256894f001c91f44a1800e484a24ec0071a7112360038ffc8907001c7b54467800e2952227c007132d0b4e00382d285ab001c16a4443800e2aca21dc00716b510760038a2c87d3001c58b43e7800e155a1e6c00716f10b4600382d0874b001c5bf4391800e2e121b9c00716550b7e003855a8597001c59e42c9800e2b3a161c00716e109360038b668387001c36b41bb800e2e320dbc3b722d506c60038b850fee062e41883ca82f31ffc1f24025804a2baa0b9c0671b660f9c28a4141800e2d6c4248b848233001c52040ef8a6e305a076c0b90c1d039e46b8bab1f664172066c007233e2ba2064c0070ab102060038b2b167a43dc5b34077800e2ba2031c0070ff202f42758baf170a386c2b8404f8ff202f440b84dd0c2a185c2c0854d2bae013c57e8acb16720ac47e3404f800e495c3fc80bd009e27f45648abb157a2b04311807915360ae43488c731246448c13389c7137e023c5e6822d183a387a027c7f9056224ac03c804f153e2bec9e08af2809f0ac413187f912564efc03c8c732771010626b84388053001c9079212804f33243db4025800e4c5400387f9017a205c5c2878f16320adc2f980110fee2dcc5bd80250d9a137401480272c021ddc6134029800e2e143ea801116e601b41b2920f0e9217ac366807909ba013c02085230051013e26e86cd0bd6185c30a854d06ca1fe414e82a3021606dc07793f50b9101060038b850232575414e81b1036e06ec5cd8c3316d100a6ace86172baa06ec14e402796320adc57587f716f6188c3fd8b030ff202f440b87d509d6009426e96010f7e1edc2b5920f04ae0d9471c8b3f004e505c5684027857a3e8c80d89a8804b13ac29b86230faa2cb4945868f1246271c4df8bcd079e2ffc02f40118ee2424a007c54309fa13fc0478a5e8017001c5168b0116f202e41d94007801e001c0318011232a002c1d24011804e0094003802900c600446688802804b001c007800b00c6465406440198cce1d52008c063000e003c8ca82df11b9002e00580e70032018c0038a71019a003a005c0bd09d6018c007800705923544161800b232a039c00c93c50586002c0318007193e148c46e867f001e465407380190c060b240278a71004e0a7c0b8950924e1003e0078007009e10440a0400f804e003c012800700c6004400582c9008235446914041800e0fa40078025100a018c00894450385001e03b800f00820094008800b000e348a03bc02700c6013c20880410f39001e0408007009e1044031818b0082039c00c8025000e1ac40278077154a00d456082ad0052275401688cd08222cd49bf8cc30d3e06a447b8171178e3f541268b3880ef013c2088063007637e403b40818082001c04086b105961fb2040c17900c501060038063008202043f980190ff205cc9148c2929464f62040c00700c60104031839102e6001c0318c0d009e104463080bd005227540138c250a460e94076808114522b345588b6510ba2ddc27582ad04c608fc30e80190fde002ca2c94f7221e21fc47283f107ea0d0c478899b187e221c75b896a81030dcc04043a58fe21fdc92e43738fba211421d408180c6001c6068173005227543ee8ac5272a2d4c5548b5709d60ab48cc895901020062020c6b100810cd650d8814847f2b340ca8b7682e7018c00386ab00830dcc013400780c605cc0038f13004d001e02085cb0fe600640038c290fca180c19a400780c6010401480070b9a08fc19ac04f0822018c02085cb02e651149f587f30ff20064005802913aa148c2a793c724de20bc53f8a1916a60ab451d83f913ba23c20b9c0410ffa01040b985cb009e104454b9383185105ce02087f90fe648a400c40418fba010416183ca8083009c05e80410ba6205c027841100c605cc07387f106e619fc41c84eb1b7105ce020882f003101060b980bd009e0cd4020801100160e945608ac915962e5c2ed8c290c4619fc6ab4041817a0cd40278029158a2d549ca8b5709d61f6c1fc83cd21ba1f6c027806306e200a44ea8b590082039c5548019005a29da1e6cb55009e1044031837119ea1a2c0208aa8866b05cc0318335074a0e4456043a58022002c0078173017a013c208806300522754016895b09d6176c1d28b371fa214d451343a5817a0044005802913aa003c016895b1426013a19ac0bd009e00a44ea8ac516aa1fc427580190c0600b429a895b19fd05ce05e804f0052275401284e70032003c073817316b22b145aa868b0fb60fe49758e2e85974d440274173804a00643f780250032002c3f88839004a0064073800f09e202f4273802913aa2dbc19a9459159a4c045bb404f80c6013c0b98b1d004a009c612800f0aa905ce0b982c3804e41cc031417382e6009c67d806282e7013c013806306e60b0c91081730b9636f400586c9059620140078e1d074a0cf41e687f11ad2128488743cd80522754131939510722b321d2cc8700c505ce031942f286e05ca161c06305864642165c019004a070a027c063009e0b2c59083919fa2009a165c55100c608fe3f481798586009a027c027009e018c2a88c24809f013c0738b290fde1332040c7d9059d013e00c8063004e41cc027406380c602042278f6e826b0fe42758d5a815f) (ReplayFast.packedGroup 6 0x1b8417689031276137a176c2ed05ce02e448744df8ec21d7c38587090b110b8e27583cb0e161c2420e852d04c618742198fa711ca0d0c17141218c5e153c43882cb0aca1fd41f28481089e0f3443e83cb0e161c2430e843b083a1bf4910865902420bcc19482c904c610cc1a184eb1f4e2394171c93b13363cc413d86f505c615e2219c81f221e278427788ff05d2360417341218796196491087f50c5e0f3440a85bf1a2216f412c812100de01b4afb95571f6a137c96186cd0866145403b8bd1151a4b02090c8151a2209642df87f507ca1204227861d00ee04841cc88d1067a0b24131889d89d6443a44bd07f0f452246154827c911b1fd41f245899116162454740af8dea15c40ec84ef015d222e3af87610dbe15d4442c0b9151d21f631787ef0a9d213e1f2826700151e8649e87a1088e15c2411c3fb078217123d0c93d127e3eec1338a24843f1fec3f787f710c61e848e0884f110a01c43c0821f00521e044119500843f1e0403887d5057e4a0c0888b690d6e40f4a45920f16f628c4581870b0e12087c5968b5d101e13ac4e089bf0b9e21f2442c8630fee1fbc3d0884f23821fec15f8885250604445b494cb0d6e40f43b88b7b16062ad4385870911222cb429994351246099c4e089c7127a2ecc44582bf09d628c40368035111a2eac307920f16ba173c79848918ee2470415f8e0729ba0fbc10f89bf19a20ddc11491f116b9221643187a10dfa470444287ef19a214e2447d4b515621a9c594488ba0d20032442c7712a021aa4888864b22864b3420f8cd12759213e37e83910a9e1c043b8876d2a021aa4888818d0c96450c1d788230812003490e8059012e565a411c4b523851e863f787f70dfa218c1aa89a506c6208c1b2884f0722153c380951123021e82427c9a5104a0d94411836306aa1fbc3fb86fd10c6213ca8891810a721e86a8086a90f41213e37e82bf250604445b4849321262c645968ab5207a14cc3bf89c11882213c5ae812f09aa1ef49ab82030402022c93585f10c2a185c2848b3e90fb24f41bb85f91e623d3c1d980ae90e30f341d286ff04991c061e68701074921a62c7879c8e6b07ac54742e5933224f43e687cb0de60b942bb43a78faa3cf415f42338c461d6c61041e78d82095ca5d87b903ce05841d341e78462079a112c233044a1cd46314337938e2f348fd833690c71fbc568804f157a210c1644861845a26fa027c04f0fde21765688ac510820b22027c04f0fde1c5a027cab906aa218c036920f0e9221742f08a9b05920ae4a078ac9023617ac43087ef15a20dc43fd87f7159614dc491804f138e2afc5e683ce90c7218455c835510ba178454d87fb15761fdc56582c90faa27f415f800d041e477c3bc84eb0b9a0ae429b8923138226fc1bb852107de3cb45648f7504ce2682430cab906aa21742f08a9b05921a9c3488abf15920144a078dde8bc30b0412d8d490bc20e6a42ec355059201c43bb920f0fde215e562884115a121463bb89e690970b2c27585db1c8610ec2c18da30b8a49944a683ef187218cc3a4881e908f098ca0c482d857e120424647db8fb620b204ac6b5012913863b884e08be3139cabc455d8aba17c22e3c55d0b8d200e2ae88028b9315742e445c38aba170a2e0c55d215100562ae801488cb15742e044638aba1192068c55d08c5031e2ae80d0817b031c05e445d88ba02f22d6c5ad017916c62d880bc8187030c05e45af8b5e02f222bc4570179179e2f380bc8bc7178c05e45ab8b5602f22d4c5a90179169e2d380bc8b4b169405e445388a602f2400c8010179146600f85188c87007c321484584c6229a416c69314ed025616380948fb3005c700424ba442092a238c7d908e1097e036825e9043407c20547fd80e2366a18dc4e70635027e163809e8ff3000461f47f389d630da3f5c7eb07210fb602a83ec8fdb01547cc47e989d628f23f3c20b20151aae3558a268197153406547e58d8253e20dfc4e7037d09ce15c82728fa3007c3e8467b8d7e19ea1b4c6a706d11f8e0008a7a8fbf1f5c73c47dd8d4e27ca1dfc023077d1f4e0108a6a8f3b008c52f41578f3a055a269c6b309a51ebe2fb84a08d771aec5dd47a58a96314a249c7732345013602684928f3b1aec7374795858e47b23c9c6ad19b11e2e2a68a528ef71abc5ed476d8ee244e23b5c53704991d5645283728e5f1044a74472da74e0e92395cbe92bbd1c963fb95b68e2f56ac1644713a9da10ea378d51d07d11ba6a70824c8daf46f416146d5a95e0e42369d3a100ed1b469cf83e48d9f4e1c16146cba68a0f92364d30d05851b1699583cc8d874d241e546bda33a0f3235bd08707211ac670783ca8d572e3c03b46998202434234bd5e308851a365fc841c8d0350ec849457f8afe02f2336c2b122650aae568839105562c622a0c3a50586110c3468556800f001c2a04659800e3c3a185c007061518ce00386328ca3001c7d74603800e2f522fbc0070ed917460038bae8b97001cad8403d800e00f22c2c0070ba115f600391c88adf001c799456d800e558a050c0070141159e00394308acb001c8b8455b800e52ca2acc0072711155e0038bac8aab001ca8d4551800e53fa2a7c0072955151e0038ec28a77001c6bb4539800e453229ac00721c114c600393808a5f001c6f94423800e108a296c0072555146e00392448137)) (q (ReplayFast.packedGroup 6 0x4441e6841d0dfa1d2432c86a90f721edc12c84db13e201640698bb08baf1b0412d811b192e56ca2dfc2cb2286192ca1683b709ba13f429383728aef429416444a98fde0f2c3a486590d52448220fc4e705b6163c05c82e91202259c17786e70aed0fde31587d087cf198443f86290c561b9465842e989ce3b14472862b0dca1b8c51295d8839724044f181ca83e70b241f282cb09ca211a0e5c2e905ce02e437081d70c1e207c2ee8858835f09643da91451a56047430c40af8d82096c6a6803b2aae08d40e540978d5225d2031c1f3079616240f983cb0fde10ec0f983cb057e12a4165858309ce107c1e680af012e06bc1618623049a018c1f386f70b7e0b221f3c24d0586188c35f843b057e0b2c2c184e71c8600e42e884cd07ee0f9c7ee8d5a8b7f133484d4063879a07cc1e582bf083e02bc04b81af0586188c12686fd06e6018c36f85bf0b97110c3498c228b7f1b0412d87c10b5f37b4744406386e6018c16145999f8e0b22031c2bf0876018c6f29166895307cc1e580af049a0f340d782c30c460afc04b86fd1322133409ac5d106e6119c09a441f83e60f2c21d83e90fde21241c843f7899a390c93241af815e09340f983cb0dfa107c2cc86a91d5e1db43b8864b2a0206bc25483f6835f33cc3dd81af17ad16660f983cb0b131c043f783908af347ac0c48781134a0a8a20fc1f3079609a410f807687ef107c74441f3902e026c0578097079a0fdc16581f30b121bf41268e430d52192c1db85d1102e14b42728c0724ca253437189170ae215e22c4c43b0b2e160c24083908aeb062495242d9a3ae01da0f9c0af049a025c1fb81f30aea0b622bcc4810a3515d61e682c30c46205c91082cb0876139c2c1809b0aca1bdc84d82c883e707cc1f288170c0507ce1e6843b012e0fdc16582c3102e488432c844303e60b6624084a683e7188c20e84e70ba6160c47287cf221e0b644b3834303e607bc2b88447088a13a4455803c87ef0fdc25341379d5e1aa4a5d8137290e016406082f0814703fc70886a909de028c354864b1d5e03fc2ba92cd2a9e45222bac0710ee63c5433b40a3a3063abc35483491b4a1f640fd82f101460314a1d949b00b254042548cf289df0f6c32543f78fea0fdc2b280af049a205c37e809b09de20545da832d07c6145c3258a8d0d82197a23bc67f0fe50fde1f288050aca02bc12683cd102e025c21d841d0dfa199c68885af059207a419585d30aea0b0c9108659013620e40f382590886286c4c882ad05a20dcc23380350d260fdc349898d13c22e94692881e87ef188c64e89991eea34c416d84771d6e400c0eb81d907ee22ea2bac7b10f5d14d6357942089df00643228da907c631fc2e544df90020f92267ca670f0911961a0888c812f025c2b2442584c622321ecc7fb07c90b8e38287030c1d0b6e02589a30e41025e04b80768327143c4c882de812f0b6c04b82c904c60f943fd851a812f025c16d83910e0202bc12686fd04d20aec17185d71c2e064a171c465057e146a04bc2db07221c04057824d05c60b2404b8325064e064e0c9851a87470f8c6c68d2a83271bf403a82bb043e29d49d88193042234ac48942e384c60f943fd8602812f0b6c1c88701015e09341e682bb21820a3c0ae8097057632ec6688802812f1bf403a82bb083a20041f28267012e333c171806717a20e8c26787730d521eda171d21d07b214d4858409781a6025c5d8839f17550b6e057824d0dfa1fd41f2826305920ca40b1c815082e05940b182bb0652199c5308335091e192c1d1829f0d5246ba090c5f5129902be317854f111a174437e83cd0e121c2c317854f10e221f405781210c3a01dc16d82c9079614b427282e3067a0d040cf83e885c723944b3843b083a443c240858311150b6e27883cb0e161c2430e843b083a0b6c3af87611c8614b42728fa718a2166454742db85b61c2c38484f10796187421d841d1c8614b427294f711ca3e9c887899b18a22f642cc849f121d0b6e1e5870b0c3a10ec20e86e10a5a120416cc4e70b062394887896706862ea42b841218c5e13c41e683cb0c3a10743e687c700ee098c16481210cb2159419490c10576105c40a844f0902160407c85c30f42015c4f0881f067a46cc5fd8976824318bc2b2807704c60b24278832921820aec20b8815012a120407c85c300ae57aa057c87d0c5e21c42a783cd0dfa0b2c2b287f507ca0b8c40a8d1104b202bc03b826305920aec19a40af8c5e21c42b282cb0a9e1bf41e6887d05c620546888259015e0b2419a82bb00ed02be31788710a9e159437e83cd10fa048417182cb0fea0f941e5870b0e12107405782ff0c1e27c440a85bd0fea0f94240844f079a0f2c30e82d923ae4e4c271889c85b310743fa83e505fe1e8c13488151a2209642c08481089e0f341e5861d05b612040ec82d920fe14b488742db87ca0f34212844517b2267c4ce893b13ca15c42ba87c505b6207a212c41d0f46183c1e6862f10b2083c960812320fe0ecc5ec95510ae102be37e88151a2209642de85810fea0f94240844f07961c2c384861d0876107421284df08860524277827d11ee23c44ce8661122e02bc22286e705d913be1528a1a89bf0f2c20e91d72726138c21944258ebe1b84445842505d90b8e3fa83e50902113c1e5870b0e1210ec20e82f306520b2413182e30ebe) (q (ReplayFast.packedGroup 6 0x10f68e582a281770b0c1c8854f01f613c40ef806300ee0f3437e84dd0d7e3e8423087c10072094c266821b087a182c05d91cb0f1a0e5c15f87fb19a20a942cc83e481771d2437e8fa109ba188c1c8870d0e1e160420e849710a212dc1e594c70cba0edc06985ab180e2ec439f85db129a195c61c8917103e3eec4a080ba887b10f425b90c28deb00ec6f480588c673e8401d943d2aad08d604882ad108d03ee27881df00c61bf411a84d501f617ac29786150a9e1a641c78bb509b20e041c6d3290966125207dc6fd00c6077c278823509aa0e3403b88510a5a0f2c07d86070586196432e86331ae2153a32ec4d51bda1edc12d8259096e110c02c85a7091e176ca6383730d264352319c4e50cfe1b0435f844306e610c4605898d0b4e460c8d383e51c7a0b22303c06309aa1bf43b9814f0f6e1aa42a7438d879a15bc31185eb071a0b0a11ac4f103be018c1e686fd035e15bc31182c3046a0e3607d86a91d5e1ccca0042358d5217ac26d8dcf07221b8c81c41af835e139411a41af80c60b2c0d78329234e0c9c192854f0b660e8a0d7c2cb071a0f9437e83cd00c601dc0ef85b907960b240d785b5228a153c0e782071d5d06be16482cb071a0f9437e83cd00c601dc0ef85b90796410c0d78dcf0a9e073c3548d171d5e17063ec92cd040e17540b341afa396136c9038615070206bc08d943a871b018c8c185b3002506be8e5837107022ed47e1878d09b60d340d7838d0535073e32c82c300ee018c1e6854f072208940168373131a0fe44978431136e19fc22181710582096c01d81ce8b73472c3c785f3057e1fbc3fd8cd12386090c1c883e50bc20b241618373005a1f6c221423580ee472c0ef85b90ff633448e183e50592133411a45b989e2077c03b80630dfa0f2c2dc82c90652068c8d3854f072217d42f5821b0b8117ae30a852f071e21ba2e0c3cb079a169c24785db1a2e031c64b87b704a61e322dcc52d079613c41798063079a1bf411a83e523060c642a7839107c217d4221821b0026024415685810b4e123c85285db12ae031c47d95490c9d08d617981df00c61bf4131887f129a23c411a854f19163d0425ec6c1088508d627882f3176a136c2dc861106163d0422141df80c601dc37e81df0a9e15bc11a44a98122211a238d1cb073108d63f787f507ca1204126852d09d608d48e585e10aba110c08d8c89053a0b24152826310fe0524478827d1aea0bccaee82ca846b1fd41f284d526ea12e412d814f0886516c40a82c905e621fc0a482ad2bdd077e03180770dfa077c11a823989ba1afc90e87c10eea373a11ac48109d612a43f785cd079a156406391210472192c32691cb0bc21574966811b2bee345446d41df80c61e3c03b85f3079a0e440ef86a90d821afc161844306e608d415f87fb19a20f94164802d0fb508d61c881df0cfe1afc35482c30d8208d422183cb0bea0dcc031807706a200d40368071079a188c2e686fd0aba156421890d508e2263416584bd0b4a06bc00982a107ca0aec01682c8846b0f341b980630ad60f2c11a800d03c6178a11ac1e30bcd077e1c8806300ee0f3437e81df058608e48e582350e921d643dc83cb04a6483a11ac0770dfa018c11c83cd0722077c1618623046a003412987c109ba068c2ff860706e60b2400991f707ca110c016898d086108e626a84b90f6d08d61e682c30bd6179cafb83cb1a9a118422183730d26078e2ac87f283bf40e46af811b033e352c77688c90c99031e33f86a90d7e0b0c7388372815720541c883e5079a1074055835523960f2c26a8d530c2a333c02c838905923ed46f6802d0ee619fc36086bf131a0b0c91092690f0a110c1b98f5b02ee299a055c3e5079a02ac40a83912436003426a8d53199e016416482591f6a00b41ca8ded0ee6263416086bf0586110c1b98623086102ae1f280ab018e046c0ef83990c2a0f2c3d6920e818f003406384d51aa5077e40a839102360e641cb86150c26096415282bb09ba1ed4291805905920dcc7e3802d0596256c27791b7017e209c68a82c2815702ac08d80c31f7902ae00684d51aa6016405582591f6a0e543b982c11485004e0098800810f114c00640138dfa3e5c1c880770ff60f2c2fa854f00c6021c00941af84a608d43de4087a306136c3fd83cb079a13ac2ed808704a64cc464b82c30cfe1afc3118014810f460c26d87fb010e18541c68cba810f460c043838b1975048e3549038810f136c64b87bd26ea1aa43c64015a1420dca009c06300ee1bf47cb854f06920f340098399023a046c00a85c114ae0bc200ac349072a0b0422183990236047400a80870f7a136c02c81df047205c43dc84bd0d521afc16183730c463c82043c07122bd00561a48797001a1dcc521401380c601dc37e8f970a9e00541c887fb079617d41a483cd083a096c12c825303c6034c52d808703c60474129801506920f3420e812320fe18cc00680c105e203f40fd80130c9a194c28581ae8c6713546a985cd22c212e425a82c308c21edc31983730cfe42820f1c01504b6094c12c834900b2136c0438a5705e2170408395e0810f059c7578a42802b0d2415d83130cba22541cb8395052205940ae811b04a6078c1788801002a021a373c5e70dc7046c2b3466789aa178c30a43f78c520fda322c4dd10dd180e165837324ce4fb22fac70100c6) (ReplayFast.packedGroup 6 0x18c37e8581018e135403983cb01da16d42d48d0f059607a4273835903be124c2b7855506e614b42ed852724ca301c4a689171f7615c43fa884e86b3018c07685a90b6a0b2c68783cd00e60f2c2c0801307d20b0c91086590bb6188c0f4841d111a0d362738341103e278449e81bf0f41077e03887730d5247ac3dd8cf304b903b60398013091903a62ed938e80e7018c06384d500e2004c37e82bf0fde15ac3bb854f241e1ef43db84610d521b040398057070208043a2840b08c612ea063c01300c61bf407685ff018e16d48a2848d01d215aa0d7c6a927fe3aba063c0ed00ee018c0d780c70fde15ac3b8854f031e44e2063c3cd00c6004c1f480ed0b9a0d640d782cb09ca17fc2c0841d0dfa0f2c296834d1a1e031c0f4824d0ade1c240ef87f507ca0d0413387a112b6278440f821b0e921d843af87b7007a1acc7a7837283c7078c1f441af80c603b42ff858100260fa40d78359857e16a4108c1e3079506be1e682c30c46133416584e50b9a004c1f4841d0dfa03e41e5855d0cb257dc3db867f18160dcc35f854f049a1c2438587f507ca0d043d0910c81f30f3431182cb09ca1734031841d0dfa1fbc3fd856b0a9e0e441f287790e1e1c3423087a106e6256c2938cfe81db01dc37e80ed06b20f2c4d288290ee21de407c848f0e66194c3608211054503e60d780ed018e018c1ac83cb00ee1fec00982bf070245541e689a510521dc416186230ef2003426683e507220b2c272858107d2107437e805901a2034c07c8bb1043610a4164807521e6565c1cf8387129a301c2df83b70d7e10321c3c53d17550e0602b80530b910d660d780ed018e0d361c8801305ef20c41f441e390620e42063c62f059613942c0801307d21e3c03183cd083a20143f785a91a1e16ec3fa83cb0a5a07a41f285db0682031c16482f504c6107c0ef81bf0dca25b448282e6818f1fbc1e582cb09ca0f3478b81650436154c5cd8659018d03b60d782cb09ca160400983e900c60f3420e854f049a15bc3f785a90e121c2c1e5852d0bb61fd41f283410f42278440f86e10ec21d7c445896d120a0bdc17589f101d9077e47289670ae21b7c232910e839f18243de41af802601dc03186fd0b4a16d42db85b3228a153c11283cd01f60dcc1c88559091a1e3c2f987fb134a0f9441487710fca0b0c221862307f200d43ed84310d2600b44c982c903b60594767841881f71d240558659079602de4d288288157345c9669500802701dc03183cd0dfa077c05b82cb002616d41c880ab01f616e42fa83ca81f702ac03180b70596004c8a2825900ee16d42a782250b6e16940ef83cd0dfa156427585b90796176c06380bb040e2e6a055c063016e0b2c009914504b201dc2da854f044a0dcc2d281df079a1bf442886071bda0f2c161867f03c5004e05b82cb03be018c03b86fd002603ec0d7835123960e0c1c484d52bba1ef42a787490966316405541af80c603ec08d811d016e0b2c0ef904306e60f3437e81af0fde373c2bd881507020f2c24084db071e50ec13c87c10586148c23b41af835e0f3437e80630a9e03ec08d839102460b0c31180b70596077c00983e500ee0d3400685b904a60f2c1ca81cf05760b221a6c1af079a1bf4031854f01f6046c1c881230586188c05b82cb03be004c1f2807700e221441e581cf05920aec930836104220a820d7c3cd0dfa018c2a780fb02360e4409182c30c46047405b82cb03be004c1f2904306e60e3c0d787c10f7a19fc3a4892f131a00b416491a7064a0e8a0d7c3cd0dfa018c2a780fb02360e4409182c30c4613540d740fb816e0b2c0ef80630026410c03b83cd0dfa18541a681a309aa153c1c891cb0b720f2c2fa80fb035e188c16186a91a2e3abc3ec92cd0baa232207dc61509aa472c26d839904a602aa05bc1df00c613c405b856701f61bf403180b7102a153c1c884f103be01dc08d801307ca048c1ac835506a2472c1c4955709aa1afc2974359823a13c41ac82c90346333c90e852e86b30f341618623102a0e44278802d060222641ac86110a460c2c22182ad1f8e0afc91084e504690d6608e810d09ba136c1b9805907a60964afe8442816f03ec27881df00c601dc1e686fd0b0202dc3f785a91a1e139c12c80bb0726043408d860d06b250ec9108387072a0a9416082bb08860b2404886030d7e09340a484250b410e1e08d943b0586188c3f792210e920f2c19e834906a20e1c1f2843d0592105c0af8524887b139c13195d08727018c05b8d0f04b216a427380770fde160407d81df079a0e64468834923960b241f284d50c0e185c16192210122148c311887f21d102ee3e08ded0c1a11c205bc58101f613c403180770dfa153c1c880bb0c0e1aa404b903923960f2c08d8399072e096415282bb0b320b24048852d0436176c8528fc70b4625341f283ef122e34547dd80b7022d02ee1c8854f01f6077c03180770dfa02ec1b983cd0586188c2c08527072610f433f86c10886193c3a487ab08622634620857706aa0d241e583e50fe600b42d385ab199e0b222bbc395057615da327c9e71f6a0f2c3f985998b4e16ac02c439389b6135430691cb07260e6422182590f5a1a4c02c89e70b561fcc1e5443d8586149c1e686230b021f043db825b04a61d242218693086226346208c07076e193c108843d10a20f2c32e87f30b55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243c2c790a4825f0f341618623002a03ec1e58bcf0a5a011c27283a50e061c14380839110e201dc031841d0b0216a468785db0f4226344f08c75103e34942a040fb802a1622023c0150e020e443f786fd00ee0054438870100e2018c1d2839101f6041427883cd079614b45e7825d025e005c6b3818d0fea07ec09d804702b6343a0fdc1fb03ca525c32940478276191c2be80471b9d04be3fa83cb00e213941d287030e0a107437e83e5025e194c8dc84810bb60844164865f04c615f46e78bb50b020a6c19e881f05d2278a14dc2c9088613c44648395021a0a94048860284230f2c1d28165042104be1f283cb08860dcc24b83a5076e191c094c52709ca1c0c382841d0902176c09783f102421e8c487881f0536278c1648951119e105c28083e901160a5442f82f3068e04a413384328243163c05c812109f90a6e13183e7221e25341fb850084bb0dcc1d2807101f6041422186a50c9a4a9409e81710fea0f9412e82c904c62a2212ec3cb074a397c108cd0f03c7516c41d83e8825f10743fa83e50bb637642e288650b1e278c6fa41058af21abc2ba40fb86e6149c1e682c31afa264c48d87ef0796209c24040f985660ab41f4945b059101d62c090310b5101ce037807109aa1ddc30a87bd0f6e047c360805304b9005637e806300ee004c0398105002a0f341618623099a01d42e680f9059608941b983f901f60f2c15f85e90ad626943bc812f08861a4c66b829b132504be36082510f7103ee08481e281f31bf4031801300e6041400a8109091a13c403a8105099a1bf4031801300e60054084839105860afc2c680f880eb041426683cd0dfa018c0098073002a04241c882c30c460fa419183e505f60bdc1e582bf09d603ec36080750c9a0b2409e826310fe23c444840fb80c601dc37e801300e6041400a810907220f3419183e505ee0f2c15f84eb07d20bec26682c30c46110c07d82c904c6120c43f87cf11e2241413e813d0c9a19fc35f837318461d243708829067a4a4a07dc443057e0b0c1f4878f0be60f3410883730ab2088c07d806f09aa04bc1ae861484470acc01a869307f213ac311822286bb014c08f432382121fec246429b8ab2246c6eb4223886232ac4c989950bb2076c46a847303ae3d241114255934a1a64615421180ea137435f825482130f34161862307d21fbc40a87f5079648841f2865909020d0410882cb09ce176c40f910f13c6098c432810884231fbc1e583e90fea0f941a0922105860894101c3730bb6207c4f188650371072e1b981b98ab2209a084c2c922a203a41b940158dfa018c03b801300e604142a78015019e1fbc1e5881505e648841f487f509020f941a084eb0395033e26a8071102a1fbc3fa8da9065e0db41bc863104ba070c9ba838d0f79005637e80730a9e018c40a80770fde041400980150f1a033c6d4832f09b61ef43db825d03723152067c24d020a0b0c37e80630026153c0398815002a1fbc3c680cf06e61a141e58659079a188c16487f507ca03b61af8480819f13743de87b704061b3412e4015820a01dc031854f0fde1bf40399221102a0b0c00983cd00da0054067855501da04240f9c1851b520af426d890d0535042637e881505e60fa43fa862305920b2c04882a903e503b612682c307d2110c0e18631064636a41f28fcb0591033e26e806d102a1fbc076401580c6153c3f7824d020a0b0c240855d002a033c3428372802b018c2a787ef079612040828659079a0b0c311855d09d6176c0678014820b004c084854f07020d740b086a904021bf40318077070e01cc108806f0d52345c1d7840909ba08a408287ba8423004c084854f2a021dc410883e886bb1bf40318077002604242a7838107d20e440558771031504160378d610ce60d7440185e70afe041415140ab8d520e1c036806f212609743dd84dd01550e1ea1d90932222003426a95a10f750e0608494810a9d0d761ae82a283df1aa4a1d90932a02444460792cd080e36c20c4c6a9044a38442778eaf040e13b402c954f1cca3694acb818904ba0034a1d84d50f75042603b80730026018c37e87ef102a031c08482cb0fea12040f78da9065e22f426d83ed1c220a1c16d82890a2e0f5c9668359057a0c843184359801a50ec79643218d6a01b40fe825d0f7a19bc09d956d05450b6e149846d0c2a445c2ae4287865e0a1c16d86b52bd50b6e8d591d083df018c37e81090596120403b801300e6205406387f509d61fbc29683cb07d20f941a082f303961aa479a82250b82345a0e5c2c904c60f3420e824d0ade1c2438588e50395042627280730dfa018c40a80770fde195400981090642081c197820307ca3cd4164824d0ade077c221849d14da1ad4a5e41df87d227bc478852d10fd042637e807300c6004c40a807705e6042426d83231b520f9416482630fde0f2c1f4834109b6016406984dd06e613c4402878f083a077c14f82a524ce02445db8fdb11e223e423e866118a20b9c28081ef078e0b6a0efc2c90caa12740c48bd71e6a4b5c12641098dfa01cc031807703be1ef43e0943b0cde575430a81090545077e37e8063002601cc40a80c700ee077c128800d06b2042469043598c2a040469041df8dfa018c0098073102a031c3f7825d00da03b669e91bf0c29031e03884d50ee61ef43db82030d6a0972039c01300ee) (ReplayFast.packedGroup 6 0x26fc14380c704ce2ecc1bb82db1e9e0a2415e885f0a2e2a844a483b7212d047e296857d0f1e17cc49b883716d62c145be869b1246187427589c1138e26fc4e594350bf223fc4cc837710ea047c19f805f0711047e2758b7d023e18542e68dd71e9e33fc1fa87f916ea0bac6568a2503ee2ada08fc10d023e0df4aea823b0f7a1f0433795f686bf0d7c1ae854d0b6a13743a6438d8fde0c7e56b88f300ed00661ae85b5063e00621c4c2e117b2111c2228a7a870f0fd42ec8dd687031a0c5b54347862a52e415e8cad068e2c921bcc48708c50c7e6d4831f0e760f8c63e851686db0c7402c434dabba006439c8be90e6e027446f829525a230f21a3d1ab0e5d0ad615b8b0683e72c6c15a8ab68383033415287f1068e36a419785bd06ba0d3414980310a2e0f8c24884890fde05a42be81f3050e033c3c687b703821ef21a6c34d06bf1fbc2be434d868e0a341ae8da90b7a20b406682a50fde0d321aec7ef0a610d1e1528291013a0d1c2b2434d89b61cdc1f6846d0a16185416d84b109290d1e2da88150fde2fa42be43338aca16d41b987f10ade093418f83330a2e12443f7857d0796120414386590bb613ac161868521410a7e0c0829e8637115c03342318cb2444c161420f879626fc252420d8fde2df2100d397056214044e7892283db1b7400a841d0dda07b437741e78596139c36e8015083a2384472899d12ce1bbc089858f0989066e1a0881f069a27840ea899928c103ee36e85810b6a066c16181e701f61ad43598323088503ee36e81e70ade1fd41f285a90b6a0b2c2738d0f0e72160400a841d01f6137410083730aaa110c12b87b90bb6149c3a489ed129a13f207dc6dd03ce15bc3fa83e51a1e1ce40f485b5059616a42c087c10f6e09643a483e9102e107429680fa840316d42c084dd0645079e03b87f507ca066c16185a90b6a0b2c2738d0f0e72160420e8f350d5214d409e81650402081c22182c90176098c1f4848306820bd42ed827d11ea232a0cdc65501f20fa43fa87590fae188c2d485b50596343c0f48581083a03ec1f240f985861d6436e80150c4603e41b9819b0b0216a42da8d0f1ae20b2c933873909ce33c412687f503ce568c221419b8af6066c1068be90e6e0cb408e8425059201dc0d182bb1c2e0772106d45b1f2e0b2413183e483370dcc3ac862303361cc42408dcf07c2172a0cdc373049a1a143ac86231846120207cc2c306e220142f9878f0eb21f5c36e80150c46002426e8443041a03e43988be9058a093408e8d5303361a1c0a285cd0a460b2c2728cab07fa083c49f8855131a27a498b8858841f1b7400a80f90e621cdc2bd80090fea0f9403b826305920aecaf5926281f30024221945b102a3e5c11c80f905920bcc1f2907b0499083616180090072110c26e87590fae205c36e80150c4610742c085a90b6a343c6b8814f03d2096439c95f70f8208e433f824d0636182c1a3878d041e08c4106813d17de25fc5f98bdd0f0a3d6c3768b8b19250d1e12687590fae1b7400a841d092e12dc21b83b7197a29641cf897f17e64c5c1d0431b8596139c26e86dd002a10741cc833d121a0034a988523068e176c1f2881f221e099c4f0831b07660b9216fc2df0a250d1e1a48076864700541e68373049a0b2c2aa92fb0ac10ba6242846283bb016414880c90c5907262d38599234e096439481dd0739071e0e381c90d9a00ea14dd18d00cd09761c1921906de2054245890c842b534c03b421180ee20fc41986b884070cb42f741fb84d20abc34b41e390662b32031c0631ef217da0adc263020b1fec58140638d8e085425040479c622e0a00ac6fd00c601dc00a88710e020e4402382cb074a056c0fd8071020a1fbc1e585b503c620ec1f48df11b9d07ee3f78f79079616d41d2825d10760fa46e7805500ae0f8c0fd865283c71fbc1e585b503c5056e7bc83730fea0f9424087ef07962f3c1e685b5074a0b0c910868b0252143c1f18dcf07d20d0410141298a461fca023c3cd002a0e94381870510e21c041c8807700c6107437e8047058613343f783cb0fea12041f2857d0f3604a4164945b08fe105a094c5db0e96188c272826325d6239488783fd12ce243c2c780b91f7503ee2ed834c808f005438083910fde005438083910902018c00a87010722056c02b805507962f3c29686fd00ee21c402380fb04ba110c1b9852709ca0f341d2812f0422194c1db812884bb175435792cd0c9508460cc857d03f7472c19d8bd70545056e00a86fd00c601dc43887010722011c07d84e503f6194c32586af0afa472c6e78bb50b02343c0b2820102b60a6a0fdc01507962f3c29686fd00ee21c43808391008e03ec1b9852709ca0e941e683b7259a17548ec84430c8e120409781298fea04a41f2412f8bb611141fa84c11c82219445c40fb8fde1ab4a9991d9076e0f7c1f784810fde14b41e584f10bb615f46e7858104361712023c01510e21c041c883cd0dfa125c02380fb07962f3c0979533076e0f7c240888d0796176c29684e509e20e943818705083a07ec40f890f043604820fdc3cb0bb613941d287030e0a107437e89e1127a15f46e785811c9e1e82097c0150e020e4444683cd0586005407d83cb179e14b424b8701072204bc31183a50e061c1437e848103f60b24a2d857c83f70f2c2ed84e5083a098c43f910f129a)) (q (ReplayFast.packedGroup 6 0x86a055c0cf0796006416583e90fea0f9405592210586196424085db09ce0f343118341002a10740cd910f103e163c13389e1133207b2055c0cf0fea0f941e6848101da033c1f482f504c6006416584e707960d042be80fb063e14b42ed81af049a1cc479a8d17102a081c1db80ab0e92079c40f862b0c52278c4f0895111fe24f428082e7037e07543e841af84c60f2c1f483410c3a06bca7b910f0662110a076c0cf0afa0c7c1648cad08860d7c126856f00320b2c3fa848109ce0f941e583cd01f6005420e852d0bb6077c40a8da90c6219fc35983730aa237ec2b0812104ce25fc4c3822d01da1d7c3b087e283bf176c656844306be09342b7801905960fa41a083cd002a1e3c2f98be901a6077c494895b13c2376440f83ef13e21d244a28e070cea0dcc2a883230cfe162c84b41df8886139c64c8999127e1584133837303da137435987491e1906be30e81de82a73264620893f04ea18fa067c7f1003206bc5a08529003206bc5a0848109ce1fd45828b7d16361f540a98f6515a60bd40678b750c46238c478943e819f06bc2be80cf0fea2c1458d815315a60bd47b286c300322d04398848109ce345c1db8ff682a700640d78b410afa033c2408b7d146a1f541af8f17071a2dd40f98ab70cfe1afc4918b2f138e27245e682330c46139c1fc80ed09d2441a067c1af00322d0429481af16d6054c5ba8b1b019e0adc60b40cf803206bc5a0857d16fa2dac0a98b750fea109424084e7160a1a0c30e8b1b146a1f5418f89c1138e26fc4e48c99188224f45e685f907ce0e4c0678ab701c747ec4de86831a9e139c30e822b0c7a140427e80e30c3a010c1d983fb115d08ae1e0879d10be28942c789811f75033e2be84dd063e1b345368f950f6e08ac68780cf0f190e4e30e86fd10220e4c31d81f7027a4d1c55b43e79882326400c8b410afa12042738b6b16ea1a0c18f8b2f26be34243cc84fd0dfa0af42c0881507ce36a2212cb050d06187451a87d50d863d945698c171382326464e893f2c0a353c3c38ebf1d3e183a0a9c1af16fa2dac30e801916822c6c51a87d5063e15f43c785f302a61ac40f98ab70a52248c4e089c7137e32646208c9d1766353c3fa8b0503ee27bc569848109ce17e41c98425165e4d7c27e858f0e7e4262212c4dd0d661f0431891d11b524d5c40a808b00e90e4e37e8be90c72034c3ce42518292139c30e8923225627041328c9918821e1c31e840d0f3906be00c88370de220dc3ea857d07261fd4398848100322c24273831f035e2c445898623084a53bc4df8aef157a098c336892318e61a3c5508b0714da095c12884dd08c2343c3c6881509724dec6bd442589020064584838d0cfe1afc583853f0fe50fde4e089c71eea2f3413391fb099d0e3678b8731071906be3fa873100323cd41af84810cda086c41b8b0916262bbc55e8d17076e04f435487d50bb60fdc4ad89c11bb20fbc2ea8d151542059c82381af09ba2c1a1fbc4e71882327449e8e3d0a0234640df82fd07ed0e4e18f839309021fd441b8aef00321bc45888b1300322c242738b0f141235a420fc6830eb21f542ed8389182e0a945ca4389938226fc4cc893f187217e440f834307111036273858f27c50fd69788b39166a2cdc58e86830fe50f9e0e1863087af023c2fd439389021fd400c8393106e2c245898b0f157a2bbc33686f109ce18741d1c263074302448224393863e12043fa8019195a20dc5048b0916262c3c57786f115420e4c22d834309ce1dfc89589c104ce266440d838887272c3c2be831f195a2a8400c8b0915de116c34e85db0c3a139c3ea877f138226fc4e48c9918720ddc6a7881f0a421d241f78e07160e0f1c0768bf10242010a1c6ce5f23a10df629f875686bf3c5c2a9435d9672187459a4359854a46ac22d433f8bba127c2b84333827a4182197c11f0591073630e8ba283133264620893f04ea2fc208fc2a907d104263e884f31dbd03c62f3800c81db0ee422383f1115d00663f880190fde15f408f853080331fbc2be85310eaa16d407687312bba006403b818902110066298857d0e621204aee87f5003203c455e866d16262bbc56b82630312073458840f180321fd424088370d862df47b280f116ea0736347832e81e314c42be88370e6257740c48aec81db1fd43aa8019039a35a407882c9049a0f2c1f282c30d0a196407641cd803215f43fa875501e20fa4164824d002a0f2c1f2856f19d6098c1a0844300ee1204849852d0e920732198c74907de5242078c0190fea1d5424080f12a1a2af45878b1315de1a6c30e948e81e3120400c87f50eaa20dc36180f0865f188ca1a432189562bea16dc26510bd044e20e8015079a1d2c089428999d60dca143c7510225091e27586aa83831cbc123416f95962afc56484eb0bb6401208fc5b5018f153406340f196d63d945be869b02dd031e26e8fe70c3203c428940198fde0d741af838d00321fc42be875509020d346d483ed023e0f341e5824d018e0b0c3428128818f0d7c1c6801906ba15f41a68da9023e0ccc1f684db10220cbc24087f50b6a1fc406382db05120af428b91d107ae4b341908358823f15f41ae835f071a0d346d484db08d214b42ac881106620bcc24087f50f1e1d5400c85b50be61fc40e0811f14122c3c58d8aef16261a6c2ed87f30c3a248c5889435138e) (ReplayFast.packedGroup 6 0x18c3fa83e50fe215bc16091d701f204d41648263013504d600c825b065201ac39b83348137018c00c87f10cb20b0c07c84810bb613ac3fa83e504b6443c09a93930d9a1362031c01b059e006c03b801b0136006403195f90585018e00d801901361c7416487f1179e0f3403186230902176c3fa83e504c6079a050d5f900ed018e04d801b0fe2018c1e68373014201dc00d82c303320064160849d0ef60a82050c01b074a1a2c41c843b090204a40c3409b80360b3c00d87f1079a0b8c00c84290582093421982c30c3606ec0cc848109d6026c3fa83e503b20b2419480a1247a385c3f980cb06e507661e68015074a0b0c3a981d88137205c04d42e3803609341d2843305861d4c3f883cd0852186c0dd87f507ca0b8c24041d984c638f497581f3131a0ff40ec81d7118e155a171c2cb09ca0064160824d0bb6079c13182c90436011c17144338032475c214c01b00ed109639885ae8757006436087f10e6235343c483aa846f006412d86cd09b22ed42569557102a57dc11b933284032b2c1008b26880b139ca758d6924ce24fc471898d138225fc49183e7080a2d8456391fd164510161588abf15922fc45d2813d02e2071a1f3c2b115950eae00c825b058a555c804823709b62ed491b8dce81f3006407c83cc8727046c1a9839a871b0d2c1cc4201878e08021afc4e70b06426a1a7c54d087d006e3f7801a8683019400c401b8036026a19dc3db01790bd61588ac085df475c00c41cd967614fc5944187803216d47bc850f0fda0f8c17a401b8a6e006a050c5b50a46006419482c70ab24cdc844401b8faa073400d87f10fea12040c380a116822e0c5be8b0516ea139c344862315da0594569887f137e5582050c01b0fe2061c24087f5039a1be40b280a110662cec5bb8b6f15fe2b3455884e704c607ec63940a18fe21204419801905824c6c3ea8b3b16ee2dbc05084e70c4624fc171c9e103c7176c66e881e82cb059400c83291259061e00c801b090207340c38b4109ce1fd458287f116fa2e0c51a87d503c657e455b81650d462b4c7b2895d124627046208c9d127a2664ad6893f081a3a9c31582ef04f60b8a177c1d704210b8e4d685d914f508465d583b305c629ca0f1caed030f006400d84810fea1fc40e684eb030e1be4afc816503c620cc0fd86550faa28a45bb8aff1562176c131820912b627044f08dd91246411c1f7867f23b219d424b8749103e0d0c409809111b213441d5887e8413098c2ed87d51882327447f893d1c7a56b42068ea7037e18ac4d6873f144a1114375894105dd059600c8329082e0aec0b2877d023a0cea0c3c8331675011e6208c9900320ca449f8bcb051e160409e930928b5006e3f8801b037607343ea8d69030e33145b58b75008e2df41048ad3069e26fc43f955c841307345a08b830dfe00643ea832909022bb4a1384170576022c09e87f51a0a2fbc582897f130e17e45ee88e318a22f945e581d510d1061e37c801b090213ac3fa88331ad228a45b28b6f16ee107c57f401b839a08240c38211198a1fc400d4331866218ea00dcb8316d61a5456980190faa2df4ab0861d138226fc64c887f1f362c1400d8ab6842308241088833098508463f8821110662d92108c481039a13ac0c382091066006459d8acd16ee0d042c0821101420b043288cf8868f0ae434b43418032187410880a104c60b0457f8651109a2ac418c89c10292205464c930886631bf431b8cf71029084630e83a08413073400c832904120844a1384170576475c3be811d273a42c401c95bf28b62f44305860d197a101421b420980321fc419481cd0ab6061ca1384170576022c09e820910662d045be8cc516d62cbc37f8a468413156c59d8b6516ee496c9a68b28839b00640e6874f1ef2061c24087f10fea0824afc94c1066220cc7248f6516ea011c8ac8b2e841300640e6874f1ef212043f885b50fea17cc1b8888f041220cc51a8e49160a3d945698b2f156e25743d2943513822724314862b193a32346988ea7063e022c28b885f076e1e8c2638368863f06cc1394209911e1f545c18b7715fe2b345948ab10bb613ac0fd8263286a1e94314862b137e30e41bb8e410fc61d841a1881e839b12043f885b50fea1f540e68209037635a418f83410a9a20cc7248f6516d613ac37f8fcf1fc90d066b481bb10663d945ba804718462cba18fc7f1041235a40c384810fea2e0c5148b6516ee2bfc5b784eb083d08260e68187090200643fa87d50412475c4198ab71c923d945b595bb15a508260e68187090200643f887f50faa2d945bb8aff159a187413184eb11c626fc8eb81fb109907360c3848100321fc42da945b082e1bf409e8209117a0d1c18f8331106639245b58b75165e4ac40e6433197062ddc59487f316dd0c7e00c82bb082e347ca50816885eb31746e742758ca22d945bb8ab10c3a18e45e9877e84230844573420789d644aa0f9cf070ddd077e31184a8835f050c13e40ed857a0a440769346834b17a42b589a50349066e502863a81db022c09e84ff18962fba06bc2bd2a6900663f78018819f18744e089bf188224f41bb85f9099213f427f85730ae2375c3d083c701ae249438588610eba2682055c581001d008e1fd89a110be075c3ae89351a5d008630e870b028e18ea00fc023003e008486289fc803314c43f880ab0032))) (q (q (ReplayFast.packedGroup 6 0x18f200fc003003e05bc0b1830882df007c3f78b6a82c7007c001811903f627d4106869d02c604663f78ad281cb150c1d0402193821dfa00fc003068e007c5558aaf15362a9430e84e70a86024482287f52be5007e00183470fea007c5b18b3915962bf434e85430292098c76b8922803f00243fa8003068e00e400f8a1d158e2cd457c84e70a86024413180d100c60c542ed820912b637641f780e5076e1404090894d12ae245c43f88fb037e18a4010406384c602442a184e719f2248c2c7858b1382327474a80218fa60a0200fc003068e1e3c00485f300c6086c208869d0efe27044df8c9918823274010801f02322b0455d84e71a9e17e4007858f0c1e18742ed89f10711046634e877f138232640108c9d0c3a0524128863d0c762bcc38482631a623a5448f87a280c71a74001834724ce1dfc4e089c71932310464e8bb30042007c0318ac1157e139c6a783c7006a126c1eb850080c71a743bf89c1193200844e38c67193a187400c83710292094408c863d163a34c41e2806282c7150c12841198d3a1dfc4e08c990042271c6338c9d0c3a00641b8880504a2052431e8b1d0c761f746c883c50776084c12481f505b623aa053cfc915590026053800900ed036e06d83cc814f1fbc05340d1a2ee35a451540a780122bb441a8adf001300642fb800906520aec06887ef0fea0464165844f079610ec1f281630032120427385830fe20f3400980030886107420b813d0ade080412691cb19de0dcca4582c30cb21a1c0538bee823317dc0048019065204640b1c73102c504662fb80190012120415d80d109d6203c3fa87ef284e022c3f88329000604640b7831503b220d45b58b7d16824d34597420180320aec20b8329000646cc1ca825912ed07665a98b5716664d34590416f803205b615d948b25f90466275880f22ee04642e7883516d628d45be8ab7160a2d045ba85830b2a3594411894d12a6245c2fc8bab178e3cc4010860e823335a44078b5314322bdc5ab8b55083e2d7a068c0190652385c69a40098bee000c00c800909021fc406883cd088604643f787b107960b0caa5846706e604d634987f2823317dc004848101a213ac2e882c90e621fd41f2826308761fc41e682cb1c86160c08c8d170fde0edc1e5884b24ca301c2e283430c5218ac4a68917067e00f208cc0d10876120416582c90fea0f9413187f1079a0b0c311835e81b70b0c32c862303cd03462fb800901b603443f7883515a503462fb800901b6203c3f880190fea120400181fb01a21fbc3d8883516fa2adc7b28b7509d631ca068c00303f617dc00480db0fea120427580d11e6a04f43f788351eca2d042c18c4881a3036c3f887f50902000c3f780d081b7203c3f880190e621fd4240800315522b149ca8b57055e13ac6398b550f623cd468b8b33027a0edc9a08d8712ad03460fd883516fa2adc7b28b4116ea036c052c4e718e5026e3118691066e248a031c883006a23bc7bb40098fea12043f880090fde000c031880f106a2dac5be8ad312ba2adc7b2820680c7203c5a98aa916ae2b149ca82af040d00263f882c9049a15bc167888d090213ac21d85d30bee00643f883cd0006110c0a4801304c638f443f8fa712b625fc49d8d7f0c763cc4161867f083a04646eb8dcb0261000e00184e30a5a0d04266400380c6000c00487ef07550026004801900c6000c39886c12012365c3f8825b1bda1204212816d09b22ed406887ef102a08dc2cf85c3014a57a427c40098032018c00187310d82402412d8ded0582472c1ca8ce11769000e00480030ce100260318019026a002400182c105de1fbc3f88b751ad20f2c5b58b2f0d0614cc24084eb01360a7c1718b4081370f2c299809a82db1fbc0b741358fde04d40018aec826b000c031801904b60b043f783cb16d60bbc5ba86830902135c27587f11ad2026c19488d1026a0d845038b4123962fa41718ded0d9a2cba04dc063054213ac1e58f6515a624fc4e0956080071fd40b6806303b20064004803b01360064194800306c2281c1e1811b17d2243450f409b89021fc4031801903b200240b6809b2b063cdc10a84eb0ab224fc4e094b11245076604d883502da2b7a0b7c01906520b1c0018361140e1fd40808be904ba006412d86cd09b22ed419a416d8136006403182c102da0a843f882ef1ad2076400494eb25e2120427583f504022d8457d8b2502de0b8e18c8018840305b404d87f100c60bbc00c81d9001212041fa84eb25e253ac6b482c1102e0b8c92087590bca080418cc32911450b8e0b6809b0fe2018c177801903b2002424083f509d64bc4a758d690542302c5938af11646283420f416f87ea096c0b7826308090a8600c82c106320d245fd416d80320b0404d806304b61fc43fa848123ae35a40ec80090b6a53ac2bd829f02de05b457d8b2504c60ac4a1a429f80320ca41a6416d853e53ac6b4881702de05b40e3817105421d6497085e507ce523a150d233179a27940f141d980321fc48eb84810fea026c0ec883516a907664078d6903b20a8441a8b52854313ac41a8a19083e2bda0ecc83516ad026e03b809b059600643f8856f049a07648eb82c283b3006416084e500c61fc41e6801304b619543ac90fb01f20dcc2e886cd09b22ed45fd839d067a0d248e5910f07ca37b41318be9140e0b2204dc0770032) (ReplayFast.packedGroup 6 0x1d634e814902f61dfa010c82b15a50066001801900760084023d35510565212010c25b0d6a339200cc0030436475c1a3800b0036006459a8aa516720d7459f870707a1006e0018b8916d62adc5be81492b25006600191d7068e00644158b7a8033000c8eb80190036007e4158b688037000c10d861d07a220ac55a401980061374359821b0dfa044424993310f822da435b8ab5001a096412885e7023616642b3400b95a60026001882b15a1000e00187ef0a59000e00f80090006002c00d816500ed002e00c80030652002400f8731047242cca2d40038032002400f84810fea1fc43f7800300163de42da8021085e373c00d83a5030e1bf462e841d08860b241e683cb07ca0dcc29180d3179e13ac09785db055a098c09886290c56011c40f89e313c223d44cc8e870ff20842023c3430fc50086004801f001616d40018df08017008400d82c9008e006c3f887ef07962f3c0048d0f03d2160424087f50fde0f2c3f8800308860ab41f2826305960f3420e85db041242940f3813f129a18a448b89ad00163eea023c02100360b2403b801f0902006c16584e70fea0f9413187f1079a0e940238c5d01a601d4161862311ca266c08940758032002400f801b074a011c62e811d0e7a204403a80c90fd901d600d82cb0122000c22182ad0032007c24084e70fea0f9413187f10fde0f2c5e786ad0436176c2688c39103e0cf415191af0731011e16580910006110c15680190012007c24084e70fea0f9413187f1079a005420e85f306e220546e782f308d23d0411a88f911ea188c6288c8d0586011c1b99267190a216c2068115076e22cc329873f027a09140ea88ac808f0064195801f0d5a080a010c0090032007c3f887ef00061cc411c8021079a0f2c07c80fb1e6a1aa42bd954f02cd008600c8009003e011c398823909021fbc00182d10042007c398801900121fd43f78d711a1e44a412c811b0c1a0e54486836e808f007c00480190e6208e424087f500060d1c933804715762bcc54f8af109ce0244353904719f227042c0858f0b16310464e88150a020bcc1dc87d30509011e00f800900321cc411c926700060d1c24087f50fe2011c5578a9b154a57cc273809100ea0bcc40a85811a1e33e412c867f017501d6423885b0c46029a023c01f00120064398823924ce000c1a387f1008e16046b88d0f03d2096405d867f0d52248c4e08c4101362ce49cb80748137499c0018347000212043f887ef019e139c58e8b372896026a067d26700060d1c4918001137e27043f880cf02322afc1fb8ac8819f098c43f8c7301aa2c92023c01f00120064398823909021fbc010c8151b9e136c06485eb1f82046c1c793750ab9007e0108077003e120401080470fde1fd41f280190fe20f2c5e780030ca215bc1e68015049a107420b813d0c7625fc5ee82a6808f002400f8021019e011c03b40218012007c00d80cf00422b84023c047003215ec0018417057657aa067c0190652000c2da95dd0af62fa439b809d11be30f414a4021819e0ae401040cf8012007c24084eb0032006c10d87f10fea1fbc0018ab7155e27e45528a9f0c3a2a7410082bb083e0d4c8e58aad02de522c1718aa28043002400f801b0fde1fd424087f1004216040238ad504361dfc00084eb15b62bb457285db019d011e2dd801900060804a1382bb0346472c9ce814f0ee642d2010c01f0032086c3bf89c10d3a120427587f10fea008457e8af315aa187415d80468043006c004801f0032516c5f4811d0ace034c37e821b0efe270464c89bf0d3a120427587f1000617e401080d122562b9410082bb1472357a010c0190f9618ec31c813d028e1e7420b8ada803f007c3f88021059209342b780090b6a1fd41f28003088605243f8801509020ab427582630f9e21fc47d897f05023d3431f40218012007c00d82370042000c1a3876b02c6248a11bc0190b6a000c18a816f0a9a4cba0b1c003003e0064004801b068e008456385b50fea2be413187f1090213ac3b580d10fde2dac2ed8b63155628744e089bf193a24f474a8e3d06ee3a9c698862b1bae0fbc1d9885f0ae21e8c234847508f2373c1b482c51c0e2c8a010c2370006007c004801b068e00e424087ef0fe21fd40108ab7155e57cc27585db0c3a24fc29b89c129ee248c1f7867f1fea0c52010c0030032002400d83470b6a1a740a482490f921f34010816317d2270408e877f028a1562124c00300360d1c3f787f5049239247b28537225509260a4869d001216d43fa87f104922bf430e85370efe270464c8c9d0c7a18ec1db86fd0a2e205404582f31ab909260a4801900121e3c3f885b506e2098c0108be9023a05142ac877f225627044e389bf164e327463383771b221f7475382131c82239a010c149003216d42bd881505e60cb413e80cb193a156401042378fe23bd455c801b0fea2aec3f88acb00062a6c3f78ad3068e120427589fd0a6e176c20f877f22562b244df838904ce0ddc3a487610ebe375c1f787e31c0e0fc455f401f8fe2007a104cc471ae9007e00f801b049a0b2c164856f0411083643f83d88413006c1d283cd09ca000c2218f9b12fe21fc446401f8fe2000c00f844305920b2c126856f055a1fd41f28003088613940ecc14904c621fc48c401f803e12020b7c67f22ee0c54a1d84dd1101058e64c8c9d0662)) (q (ReplayFast.packedGroup 6 0xb04666804d072601f46864019803e093400c82c30c360b2c164801d06e6155434280df020a488402584e504ed04160018391057e1fdc273858d002a33c2025c2c32442000c3c785f3083a0e441e584e50d0a186c0c493f70126238c7f28929131a166c4bf871b0fbe2fc40a1804a81bf1a1430d82cb020a037c02383ca820b1f34136826f189d037e00186850c360b2c3e680770722054c8488dab189e110c37e8015027a20c409783e8803b000c00f82cb05920e4400e82bf0fee00543fd8118808f098c1ec401d8032007c16182cb0592093491083cb003a011c2728215054a0b2c16480df0006186c47188f107221a1c22180911f4a18d4418828307d20bcc180825b072a0d241f240df80060e44165861b11c623c44e8897f127e263416480911f4a037c29d9165000d037e152861b055a110c3668fa1206e096c37e87490c76371c53440478006488416182cb07221f34131826504da09bc13580df008e1c6c0d084de808f000c16186870886186c1c880470dfa3e8408f4047808e275c406859d0f3a147a023c98312a218fc02384fe81bf000c135826f04da09943e683cb0c360b2c1c8841d189e0f041e482db126a04143ce871b149225fc4c38bc717e62f7462889d909fe416400385810dce4d6415680df0892110c3b28bdf206e1dbc1e6410580061f34136826f0722167427f8953178e2fbc37e848d1f4202fe1568442803b000c00c9221003e0934161861b05960b241c88105003a1c6c186814b04fa23dc47888f5178e238c4eb863f09ea203200ec003020a007c00c82c3049a0b2c05f868707964884208861b05920e442f9883100060b2c0488391083a139449f88e3012622644a6803f0e7e0074459902c820b000c00f80190586093416580bf0d0e110c33f92210c360b241c887cd04c60f9403b848d1f42096c1a482c129e60e541cd805705e6043404888770066340c05a859d1132041464e908a82a702441654105800609943ce807704c60f943e6844308223e8412d834905821bf4a79839b02a611a408688990122007405a40bf8592093400192210586186c1c884e5091a02fc471897f0126292438d810481270c3c2ce80931fb5041630d88e311e225fc5248105101206ba082c61b11c625fc524879d100e499205fc0030c360e4420e8265017e0f0416d810500921c6c186814b14923fb44c489d711f625f4406410587920f043d187d1020a0c3c2ce895712a223ec4eb82850c6e2032082c7a30fa2320a06fc61b083a09944d0803d00560f040a48d011ff502fe27280911ff634144a986fd178e3e8431e81490885007e00c801f15822cd44748b370d06041406f8b410fee0bd49338003167e044459a892307a227044218aa5005a02fa025c04b0c1e252c5d584cb07760fcc20a4105803e2b0400c88e905ea037c5a0821b00062cfc3fb8111166a0f444218aa500f22c2206fc00310562cfa00fc0030faa006400f82bf10c61fdc2738d6901be2da42c6811102ca23944eb880d060204120b2c86304c604163fd8af881bf006400f80df10c60afc27394eb020a058e2c68cf8820b000c15f84e7165a55dc3c88b7281bf006400f80df020a45dc341807910862c42082c01f01be0afc2c684e719f2218a06fc00300322dcc3418003003e037c3fb80191ad20afc27388630faa090449180e5937e21fc08240df8006218c155807903f5007e06f8b6b0006007a06fc00b0032037ca7587d525e203940a7882b198a2cbc9af8790829f20ac5ba40e580062e241bf8b2d2aee2dcc30d818912b6263467f88192225037e208800b003217cc001821b01be2e245ba8cc50d06186c158809119f2305c2ce89c1101643fc64e89110509037e4158003043628c41bf8b7305620244341861b182e039489189c1138e27241328c41179a323499e93590782298c16d8bbd116a21ec41b803701be02d2097c25b05820e4c0e3876f030a01ec3de40f990fe23c451d40198006006415f88630fee1fec10d80f907220b2c00a811987ca16340488301198e203207cc0030032086c3b887fb0fee218c07c8b35167e0bd41ae8af302220f440168843154a27045848923206e1a6c58e40f9857e139c3fd87f710c6035407c8011042a3cdc085c4e71f8e2be457e80fb8c3a039207cc4e701aa0d1c2c684e71f8e33e457c869d153d03560018b6929962c0c15883a2817f2bcc6e68b088033006405f8076819f0c5c1c640bf8032029a05dc82b00e9029e03a809b90562bb203ac00315d5006600180190919011e2ce879c8033000c296821b00320e4412682c905960f2c04884e500ba110c02382ad21221da41b9948b1c0e1acc26e91cb07de100c7ea91110f6e06341a28cc9017e046c08585cd1dfe179a02ec25b05820e4c3404047800615bc1e682cb09ca02441268391083a086c01c8443055a42441b986b309ba011c3df87b704b21d1c0ec849100820f941f7805d1001011e10d86550e9250ec1a9811b008e179c2b389df0b31011e04882ad09ca42440a485db20b216344a682090b462f74132892517bd0066001821b003256bc02395af068e00e43b486b309ba522c7038fd52b7244443df87b72396100c0b8818d068a08ec66483eb017e046c21f810b053a17f42f3838b01fa022c3ff800b0136029c59a80751549029e436882b1609026e0018b69156a) (q (ReplayFast.packedGroup 6 0x218c0a7861b030e01e459691fd057e1f5410041878006008400c801b10c6053c991813300062ad43fb8b7b06e2053c30d8683193232746bf87870dfa1c241218b2d23fa000c5bd8a31057e1f544df80e50f9a09f40fa82ff1126225a0a7c0030d92000c36b814f1382061c03c8b2529d620f20c3c0030fee2db45b98aad1216262447d91530db5053e0018b73005a1b6a010c0030a06000c24681890356061c569814f031200840998537182e26fc1bb89c7179a186c341825b03321f5427585371fc23024576802b05820fe41c98b2f0ede40da0c3c82b030d06de2998826829f061c00d814e8313006c0c3882b16ea1a0c5be8ad3022235a40108019041e2fcc0c48133003216945ba868316fa2b4c0888d690faa32648b58bef076e050c0db8b2f079e0704119875d0fc506de00180190a9a137481b8fa1086a144425b90071a66103a0c4c683041e2f745f981990faa13ac5c588e304ca14dc60b802b13820fbc1fc8c99165e15340db4187800600845c48503091a061c001801b16e6062429b8c17137e0ddc6ec81aa830f000c00d8b73030e000c00d848d0a062dcc34180210312092a0dbc4dd1f4210d437e81b68313000c1f7801b16e6186c34180192516153426e8fa1086a1bf41db85370c722f4c60b40338a9a40dc997876e8043006c019802110562dd4099882b156e05245ba8c99193a24f40168d7f1b1e25c4582880710121c64400827d1aba1f3413290770a3103863b787b70f7213540bd4021804200ca042c5cd208500ce001801b15a24c8c5c4808500062dcc419803300061b7455a8133000628c464c8c9d1afe25c47538d1908f60bfc38f408580062e2441b932300362b4400c80e100062dec5c492cb156a2dcc8bb8133000628c42788c99193a35fc38481f5010a061e5e689c701dd021630d8431183a0212070c003156a000c5bd8b7314621f540708133938203ba070c2630c36326464e95ad1afe26f468c870905fe1e8c099885e80671ffc581401b8006006400d8b690dd22b1c4158843107e2dac5878b650ff601ec06e8af915560384591401b8006006c01987f70a3500ce001801b0fee140c01995af25d21c92019c00300361fdc281848d00320374019882b15a62adc59780e10fee20ac13040e1805a27043d240338006006c3fb801915a24c8c00186b7156a140c2468b8901ba000c59683710a661dfc4e089c7137e326464e8c6706ee41740c380330f963fa4140800301c214cc3e48e410c4228c480e89070622364411e87e2806714cc3bf89bf06ee271c63389c119320f4431e803303e206ac0d684131bb1061e0018b2d0a661dfc4df8377138e319c4e08c9d06e21e3c75380330f9214cc72087dd1cc63642019c77f138232641e8863d08f600ca00dc003030e141400d91d70da5006e001818700361fec3688863031221045ab81e715510626001801b10c6061c3fd86d104c60afc5bd8ab50006395410341878036061c421883f0312080c38a91d715cd080e0088ad700f71ad43b8940f04b61efc6b5807a8313000c0c3883f1086006c431801903122ac4328823f034f1fec36541898ff606245898aef03ce2a820c4c18913821fec15f80dd062a069c49141e7947630ec48541a78faa13ac2998aa3164e2bc430e80f883131fec64c802d03ce242c54f41878006006c43187d5030e062436a820309490626001801115d5061e0018b7b2996006c43182bf0faa006455a86b7030e2e047cd897f0ff640a4365418780060afc3fd8b0304c6062411481868313000c15f80dd030f50d459640dd8a9a061a00dc0030032146c281848d01ba20ac5698a0316fa2adc358801b1722148c5e38187138e1e9459740dd80061234a658b7b034e000c568848d0a06146c00c8ab526461adc06e83d10a4632540c3c6b309ba061c0c49145041608143df943b023608ba06ec003156a1bf4384870b03122cb43d28033800628c41b8878f1382271c4e48c9d18ce3234019854b01b9080e00182bf2996080627580e5800603920fdc4f7281e45b490741e78fee1fec57e41d98ee230d20d7c533160d03760468d5d006a03720d3d1d715d50626359818709ba3c448a2403380062e0464c871f11061874477863d1eee0edc0198189006a2cb20c4c6b309ba0d3a067c11d019d061e359854d265e00e4a1d84d31b7605ee129800c81ab137435987b68033000c00c80d50722093416482cb074a1c440bd842305860afc30d84e70b1a011c3fd83e5060220344eb84cd11c905ee0bd818701aa0cba0c3c0d5017f02fc10a417b80060354126839100320e9438882cb0592140c15f858d008e1fec1f2830101bd05be2b7820c81ab035400c8b3b000620fc59f4153800614e206ac003003203545b480fb907e2d9206ac0d510c60ac407d4119854a08544ff81fa81f7000c00c80d50fee1fec15f84e710c61b2c362826301f5035600185030033000c06a83910596006421d85970592046415f87f70ff6139c00a83e5060220344eb895113ed02fe16491d7017d04be16c844282171dc40d340d580320354158800310b9035600180d5167e00646f541058006146a06ac0191c8600640828119057e1fdc3fd84e7025e042c06a412f8006098c36841198006006428d41058006215a06fc091009709fc00fccb51019006610d8018803b0d247d0903704b6) (ReplayFast.packedGroup 6 0xf320a2c14500ed05be0198105044a05bc0d381f1030e0bd434785331246271c5e687850356083a0b7c033020a2004112882b16ea2b4c0a4cb2f160a1a3c299802d14f1051612d86c107c2169411282c10286047437a41438cce472c1cd40e18e460382095d60900e9012e22f89c51d6500ce00c801f00420b2412680330f86012c3fb87fb04ee0f94266812b07d20524266801109c504ae3fb83cd041a01ec095404b8a5a00ce010824d0592007c01987f70ade09dc0a283e900961fec1f281430293110c11482888287004403b404b804208340a2853b00661fdc13b856f079a0b24023801f057e093420e80190586052422181430cfe1a141b984dd0a9a58042b586111c7216040f482570f7e1d240254143804200cc1ec8021041a0b24016898d049a00cc00f87f70ade09dc16181490886051429d83cd008e0afc00c816f06e608cc27583f91fca3b745ff83bb028600f20b7c7f704ee0afc10686cd09ba15346c4856b0c2213ac2c0816f13a220320a2c02100661fdc1e6801f049a0b241068019028a0b0c3fd807b07ca04ae221812b0329051601080330fee09dc2b782c9049a05240a284428293011c15f81490d0e13ac76e4145804200cc00f807701f30d542f08777084100ce0198021003e093400c80f9046e0b64095c44301ba1a7c1b940f9806619fc01083cb049a0b0c342868706e6110c11b80f900ed012e406804b13ae276404688f5133a09f40958bde81f3007c7d086fd206e1d2412d8021049a186c164820d00320b0400e839307ca1dbc131802d06020f344f080f90b0216940268569067a207a07cc019003e40dc160825b0726153403e80459a1a28ca00ec54d003900ce11b802100ee00841e5823d065200cc02283e509d6176c00f82c90032017422180dd0ffe15641b9824d0292083400a83cd0ade2e4476e897f131209941bb88d51e9e06a2022c02109d601dc010820d059200b44ad88cd003e093400c805d088603740a480f90c42187c0d4403380420f2c11e832906e20b24126820d058600cc00a83cd0cb205142218149172225fc4c48c3917e62f7447d91fb17162fdc2ed8045103d051601083cb0066196412682c30c3608f4194801f0032176c275814507ca01dc85083730a9a1b3400e4145804213ac2ed8659079a005412682c30c360b2420e826304263e9c0f9858112761312019c021049a0b0c30d83cb047a0ca410682c90066110c27580f902f1039e2a684dd028a4cbc821811d0072157425a8cc914a20c62019c02105860f2c11e87ff0652008427585db0dba093430d801f0592083420e801907ca098c01683011f4e238c472898d127625fc4e888f112024d645fb814b028600cc2c09145101a15cc2b887290e3202e451283a91f420bb43078bff01ce0dca019c021041a0b241f2802d12b60ca400f80190066072a194c01f00420b24126820d003206ac1e6832b0652110c06e814917220dcc4c488d511f62fdc1f28077069200d460c432b804206ac00a82c9049a0834161832b088605246bf898911f62fdc26f432b8356008400f80190b4a137c109c25b00420b0c1e6801f059209341068019005a26341188ba506e605c42a686cd00fa0caa0d4c3730ab200d472081a9035a084c01e432b946601da194c02105b10c662a6904309ba05149978e03023a1dbc01c878b1415007e01082c9049a083421d8105057e161c2b287f7002a0c6426684e30ff6475c1f284430602007c51d43198fee005421d820d057e161c275816f13a2203418087fb04dd0c5e3ff83cc8007000c40143118006171a0d8c0030361009600180248283000c0a04029800600a2184c0030a890bd6001928a85df000c3f542e38006455a16dc0030ad90b3e0018716858b000c8ea42af800617c2155c0032aed0a86001837e853f000c85f429d800653ca142c00329950a0e00186d68503000c36a42778006153a120c003048109c600186d284df000c368426d80061b3a135c0030d95098600186c884bb000c900425180061b12125c00325c9092600192ca848b000c957424380064cf211fc00324a508f600185028477000c90342398006129a11bc003091908d60019006845f000c518420f80062dea106c003072108260018b18840f000c568420180062cfa0fac003170107c60018b7283cf000c5ae41a780062e220c3c003165905960018338829f000c5b4413380062ad207dc00316050086001802116d203ec001802116d235e401081330fee006c6b4816516c2053c0c3917700f252e20c3c2bf0faa13ac49f89c10ed6248a0a7c0030dd104ce001802116d220ac5b540ef9f42463c01940218006006c01093870006008409980ef1382395460b40ef800603bc43180210ff61b44131861b074d04ce001802101de218c3fd86d1005a27044078c1681df000c28d80218042006c431814f026603bc01081870006218c01681a682b7000c0ad418780360084431814f030e03bc43187fb026600b40c4c84315dd03be010801b10c6053c30d82bf0faa13ac07280ee830f008400d8863030e062403c814f03ce27042ac8c1683cf062403c87f70222053c30d8683057e1f5464c851d005a02cc5f7916b1e7a050c0a587f702220afc138880d17ea164c3078bab03821fec57841898fee04440a78133193200b46bf87fb153d061e00180210036))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa490e95b32306096402c80c1022e063409b87a7226d004e01980090026042400140a3843613ac117820701f6080410781330486098c48a894d11c60bf448b86290c560ecc4d640998d5250ec8dd91112a0203240068407096a46dc30886170f6e03d43a04093846e00cc082801300120264049811b00de03fc70886a900ba3cfc0258003031a56cc0518e8d0f4e4b3433a4099820a00cc0048e110d52038404c80af2306028c3a085b7023a3d5405e800d0f6651fc6a940af8066002408280130d52038400140998066002407f960901272bb4048c0bb00ed002611b80090126004c05782cb07960b2410d80910ffe0262057c01300120f2c1618093020a00cc11283730ab202bc2eb8160815f08941b983cb05861564057816188861a4c3f983168133083482c894d17ba139c161841d079a005432c86230342238c376830d061e09941d94009846e024c00981050be600cc3c7800916ea2b4c04c85d7156e1a440b08b2f07f214cc4918163938e26fc6338bb3179a0ddc60880c282c313ac0d3822502c62d0204cc1a716ea0264597868f0a66248c4e089c7137e31046338bb3179a0ddc6088a7d16ea2cbc1fc85f30f1e02bc55b80c3936200d40bb8f5f0cd5026627581a7044a2d042c68cf90d222adc1f0825b15da460c1a495fc80130024009809902cd02be1f087ff04b602bc2db811d270a030a057c3e10e8201640b080ae8187096c36083e1001a1f9426a8def1aa502f61ce839906920b4204cc1050126004c01984dd0d7e089441581f10482176c04c87231f42118409987490d22248c4e089bf18823d841f794c7076e090a04cc033044a090410084e703e208bc107809902661a4463989230fd2271c1fe83fb06b502661f08fa104b6460c3a0811d073a0b0403a409381260f9410682c9005a256c16183cb002604140e583e5041a0b24180826300660894a8f82ca812708dc00981050066024c5ba81a715a62c147b2802d0602270404c91fd165d02660d382252a3e2d02049c009017a04140098033012620ac0f880c3035220ac10084e703e2176c0dc858101321c8c7d093c1026506e613181b905fa0bfc08d81f10482334c100822f1f02026436e872301220c2c09986912246248c2c589c1137e183c64e893d06ee24cc79389ad1822112a0dcc6bf0402026439190c71ff106a61128166817b02f41f28033020a004c16481a906e60834016895b058606e41e541a9841a0c0413182c307961afc11282cb0b1a084c07083cd002a196406d86230ad1067657d868f15e105263478ad8817b004c05e800b02ce2dd40a481a682cf20ac095c1f10187061c34785331a8e209a05ec237020a00cc11286bf002603840058099843602640d38b051f8e2d0204cc21b09d6024c131882b045e07c41008249041e176c04886232362211c472910f07fa0bfc17e8967037e243a049c82b01f5004e40080930592083408283e504c60c0400985810b4a41341654013820a02642f380930796083405e801301260b24082809900ee00cc09582370bce1aa408480c302360d4c79f8613031a3a3446483db0a16565c5cd412b841a0f94180826301fe0b2ca0a80ff0bce0f2c10680bd90621b8c1f44099812608341e5803300261aa40828099017a16ac3a0903905ed02f6009943b012600cc354810500ee444400680330d5213542f180770cee47ac8648675031a15fc20380bd19e6059c5cd4099a8761aa48dd80768127200411b8099034e2b4c582802d13823d94019801302122df429b8093165e1e9455b960915d9024e0d38301146a03fc5a08cc501223fe4826809304fe211c23c88f10c5218ac3308844813300240098105046e17cc0198371021220ac11780fb041e026410082a1033a061c095809104c61e9435389c1139233e464e95ad191a376c793831e833b1aa426e948b1972003408d85e70c2a16ac2cc87411e2104ae09581328187169470887e5023a199c07f87e50d5235ac00680c30afe54dc86490950761026601980ff030e1aa403a805d1e7e04cc0b8818d0fba3a3409e83db173602640a2c0bd01110426354845f0e460674166401390020514082803300262dd40d38ad3160a141c5a083cb034e00b44e0807f165e0c040d48cc503be2df203fc68f0a7e248a009c145020a00cc084820d083a0b2416182cb07ca098c016895b131a084c0f5837309ca149c1fc8e4101260a241e680130cb2188c4db81f311c608640ea894d110e01fc39f428985960834164802d12b600cc0f5837305864e3c2e688990602098c064904d0b02184c086811b07a612f4070425d8d82096c1c980e084270bdc10641eb841a0c0416181a9079a13940ef4109828a041410992f10be620ac117820703e208040c382a101f60bd434789231382271c4df8c41193a23fc71e8bb306ee3e0c75f86250c4e4e3c40e810905fa13cc3e882ee82133afc131822f1a3204240f582e68427051408282370be600cc415822f040e07c410082a101f6090413181a90492083c311887f11c2253447889bf133a3afc491869102663e8437e86ef0dda075412e846f09e506a635f84dd0e460384322811b0bce09642cc8614828b051411b419583e2061c12483cf041d05be348868f154505160828033044a20040b783e5041a0b241e582c306e600b41fc898d028a110c34987850356) (ReplayFast.packedGroup 6 0x4c0048019041a1fec1f287f7079a0e94164824d233204ba00cc4cd003a1fec00e82bf00260b0c00c800b09d600241d282c9041a0f940168301131a006c38083cd0c46211c43f8d7d011627441b9880d0b1a30c4165401b8fee007200cc0130586007400483a50592006400f824d03760f6410687110c360afc20e8263005a0c044c684eb1dba23947f287cf0296275c1db8bf511f6203413f85811bb6022c39f85110a9a0dcc0e291128027004c00e804f023200743fd804f0fee0afc3ea800904a209ac02581f50036080401080448037002402581f5045e007402780130ff609ac13187f704a2006c15f80ff030e1a84a1a85330c5218ac49189c1138e32744cc8bb3004204cc75380351a62217c5de82110f46075c2638f1f110d0086010804b803a013c3fd800904d60afc41f804b16764e9c7e3404b803a20fc00480130ff609ac027802d1382006c07f8b290a66248c44795f915cd011609986a300c50086009801b2bf201d200ec0090479004e0098009047a07d40f88689040e1f5416d804b0039004e0058009047a20fc167826100262ac4348801d138200b4022401d85621292009c009059e20fc1588021047a0afc009801d008b1fec135401d856200b47e389c1167647f400e8b2880673074274401d8a9a0872009c5230e5a152c10e8b2880171ebc004c009001619b4197400b8012085400591d70d2e004c15682c880270024005821523ae0d1a005c00b10c60024009866d023d004e00482151e36002e0048215054a041400582c9055a0aa422183e904b6004c12e83e10d8218cc3a0829d023a472c439839c8027041400582c900120b0c1e5820d2442093430d801306e61564342801d079a08c43f9898d100200b44b9401d8592083400e802d02f100764ad88270355004e00c82c900120aa41f482ad0886096c20e820d042a0a9407790371f421534366801d079a25cc1318301002601f42c085a5009a13ac2ed833d0ac5004e00482a5042a096c1c980448017002c15880098066002415f87f710c6004c3e287c70faa0f3400a805b0caa1dc4354876d2a02138c3fd91eb093a0f9402e911f06aa0d9414c82290a56208202ec20d060210ec2e88587101a275c4e888f5122e09f413f8f310c85016e2668013801200cc009805b07d201743b886a92a020504044809100ed017602d820d002614ec00487f7002a0f344318047083a0afc01982c30c4613ac47188e513a223c44cd8007101a09f413f8b8b0aca16042c88593011608941b983f90a26148c6ad855f0dda1bcc3ae873480b7004c004803300ba016c3b886a92a02022404b809100e9025e004877100661aa404495012a2e02463b88011223e0b5441083650a5502263b8822909ba055c27b920e80df2084a4689a480b7002402e801310c61fdc15f803300de083c0ad81f109d6188c02d8187044a09046398025026501be009800910c60afc044821b0ff601ba044c05d0012218c0098033044a1fdc15f87fb10860a0c2c28aef160e188c131805a80df210c5848fc715dd0176009856480970afc10781f109d6188c0724013802601dc009804b00e9016e3479434809701bc00980090066012c3b886a900f6025ca078741023a0b44af3856b001a460426a8e770b6e354a025c0130012218c15f809100962b8c2758adb00b62a72025c09100de004c00488630fee0afc03c87fb25e23cdc025808926ce0172051ca9d01270fe4061409180de00cc112801300121fdc15f8ae50ff62b8c044cf3709d615647ba89c10292248a037c01304e1017657d862300b9012e59c8543009501765788af3033a262a025cafd16724e5c43640138012218c15f87fb0026012c106804707ca3504165404b802600241aa87f70ff6218c15f803300961dc4354876d2386475ca80911f28fe06342e685ed101e3a340818107076e0ebc13788c901122e6c04580d3014621b46f5404b80120afc00984eb06aa1fdc3fd88630066012c0f880fb0482083c1318c730266096c1608395073608ec07987e480970afc27587f70ff6012c07c821b00ba098c7e38b37167231cc552405d95f62bcc54f805b8b1a4f02025c7fb057e203c4208c4504dd004e00487f70ff60dc443182bf102e1e3c0258013041a10741618047079a00541f284eb0c460c0447189d111e220342c385910876214c07c89eb12d6110a009c0330012218c02587f70ff60afc00981f101f6083c13184eb0c46039402d80f9044a04cc3d2818680b70afc27581f10fee083c31188e512ce24fc4ad87fb01f608bc40781e7061231cc49185cf1b063cc4099865b036a04c2025c03300120d543b886a90eda470c07f91eb2a0251fc0c694e2802700cc00488630fee1fec15f88170f1e004c2f980f9044a1564025892302de2c943d28aac809715644e089c7137e00b45e68afb15e22bf40ce8a9f079e188c27591fb00bd004e019800910c60d543fb87fb057e203c009804b12462104136826f0d222d5c27583011552188c423825b0582022c1ca839b152208ec07983108097270401693988027203c009892310821c4a009c9c1137e00b41bb832115ed0026296800915da0244004c237012600cc00481050096004c04c8353023601bc02e86a91e7e06344648eaf1736016c06787a70ce9012e01981050012024c04c811b00ba004c025835300de)) (q (ReplayFast.packedGroup 6 0xeca8b80af8a3a32643fb8111015e04f45f78d78815f00240d282bd268e0a4c179823f013a11b440680590b0252fc3f0861504aa06143d4920e811b002426e96010ad6410c71c858102be3e54406824b053d020e004800519a22b8c0419177000a53ac03c868310822d4a041c009000a0b5c04680830436248a041c009000a1fdc088808d0142020c66882bf138226fc64c8c4115c202cc56a8adb153a363c00e4083800a01e49338923001201e412d82c719a20afc4e089bf19320ddc5708bef027a071c04191df0b9a091a041c0090106065a050c0050123002442084be811b002400282d7011a45dc2528009011a45dc00287f702220afc3ea89c1138e26fc64c851d13322f34668809115c245ac27585f915ca2a7403f91fb1716363c2c08887077e025e182880c812300246688ad4811b2104002808d29d61a0c03c8b52811b0014048808d1245024640780790ab10236002805f10821fdc4e08c9915be02148a2807e810b0024163844c80ff00bc7e7932680bf33440044005800a08da023cced0011001611e805f00ea017c0238005020a069c02d812a808f08f402f80750012001402f807f020a08040f881a300b601240c38ccf25e20a84023407f806e01d202fc05f047901f6179806395da00242c68cb32181017e4158aed0012017c415806316822dd400286f7156e1a443c787d5020a17cc02d8b2f25de01fc1fc816280c720ac5768005009e041202fc23d10562bb4004882b000a2dd401b8b41020a01040d18049198a2cbc9778ccf008f01fc2d389bf21ae14ba01bc047006d0156774857e80a7002402a8053023a0c9c0ee405d8d1a284202dc00903460aec37b86bf0072016c02a832706d6497c1ea91cb080210e202dc0090dee00e435f81a30e82333c230864507be094c21c8f391bf9013e00482bb0346385c3a08ccf07c616cca678517092a019c228865323960a341cb8395023605ea020c0490081013657186911539007e026804b0e82013c00483e307b6191c00f404f8012169432985171922019c26d84571fad013600485a5023a0c9c04e80fd0a2e43cc19d404b8e860022024c0090576015408e85ab24be199c8e5404180121bdc01c81ab0d7e068c3a08ccf0c8a11842d383df04a6010424a84af0f19011e00481a30576385c2d28741199e0f8ca6784950636145a01bc0090576385c3a08ccf07c616b40c9401f80ce4b52002c237003e01d4004801f029e07c4341861b034e03ec11787d5057600dc10082a10482248c4e089c7137e26645e68c3906ee17e49ac8105047a068c023885f177a250400285db103e1d944094005801207c430d9359045e2ef44a080051272217c12082a100960724024802d0489012e124820f110e075c69740498c364d6411788130eca4c5c5ff881f0266008c2e68fa1041e354c664404787f6307440c83fe806f002400f814f03e21a0c30d81a701f61f54082823d0a6e248c4e389bf179a0ddc9ac8037025613ac6ec854d0bf20fec3f1809f262e04ca01bc0090576385c2d281ab032a153406580290a26015c939401f90562bb44158b6b16ea1a0c30d8b051082007c6628b410a52248c4e0803721fd0116181880c806f1f543418529124626fc30d85f9146a0f045d588b110f227041e38c99260e2724646851d18820dc400780491b1e1c6c1818115006e203427d80b4801f183c2ce800e803f002411e810510562dac5ba86830c362c1451a883f10821f5429b89231382271c4df8c990a3a319c5d98bcd06ee0114275801f182217e40888b7d18da2fbc09e926124c60bcc2d9880d0b2608b43ae805f0fc62cbc0428bec808b20ac5b58b750d06041429b8923138e2f344e08c990c361f542d281ab02222df46368bef076e143c2a68b2f07f207041198cc117fe04943f1402d8b9a14ba014c0090a9a05aa010c54d013d007e00482bb1c2e1f540d18cc90a6e304400f839303a5007e3c785f304b6096455b914501ce024c597401d8faa139c2c685f9001d006e00481a305760e4c37e81d302210066004815f02aa45141b6401387022dd2005c269001300240a98013003202fc00540198012004c1d282c9041a0b0c00e82bf0fee1fec38083cd008e0f943118301099a13ac43f88e513a2266c40685930225002e00982c9041a002400e82bf0fee1c0402387fb07ca0c0400582cb0b1a037a005c01b00260834164801d00321fec1f283010fee011c1e680090e020afc275801f0f86138c1aa95f90886002c40689d713b2274447a899d122e2fdc13f8ddd0c8604fc2e6917503d9002e009801d0032002c3fd83e5057e002400d80ff05920834180801f09c657e42ac84430f860dcc01688990fee011c1e687010be60e9420e83710b02164c014808b0a2e0f6c2708020805309fc64288f711f604544ce813911620a1c42c401f803a0afc00980090032006c275820d05921fec1f283010fee011c1e68701074a107400f880d13ae27644e888f511ca267448b8bf704fe18a4315808d0142217c2218e870c8608440eb8980803f007415f801300120064005801b01fe13ac1b9820d05921fec1f2802d1252233444c83010fee0f342f983a5083a0dc42c085930b22156405084430d4a00d400f808b0a2e0edc7978eb107e21e7c3e981ac80430d54014818f0f05007e4238c850c5218ac0d9401b803a) (ReplayFast.packedGroup 6 0x1c542b288430d521dc4a808ad701ae01bc88f40738012148cae0880e80db00240328025000a01b404a8073047a20fc16d82bf24ce2cec2c6807d00fe0bcc40681a113ae022c4e1906d111e248a03fc009125a01fa03ec00b00f90256004806d00ca0014a958073047a20fc03fcae70132002203ec21f1bc101ce3d7806d80120014032807f004a1aa4039920900da20ac0828ab7165e2d04823853f1382310428e80b30b1a139c04a807d101902ce00486a9241201b4049859901462bb204ac6fd100e109a036c00900fe1aa43b6805f00d9024600482bb01220d4c1cb409180121aa48d38ce10f6e1dcc5e8407f80121aa40a840738012001403286a901260094a958e11234e016404e90c121e620ac039876d00db064403687fd06ae32e2039c0091c22469c354809300b20274113401f801238448d386a90126016404e90f3003e16c416f40698d52024c3b4845f1d663ce46a28a2f02fa19e2032c0650e2a02540398065057e00940348315022216144218aef160e2c3c550861d035e248cac989c11932147452c889f0776025c0214069800a025403285651086080a032c09500e60444012800500d201fc032883f16522d9459d81cd078e09d2032c065274901fe0048069012a0afc0398111004a001403f831519a24bc449189c11932310428e8adb0b1a0abc406808b05e62f8c14a407f80f6042a034c009012a0014034807f012220fc573809985760d5453a825f1bbd024603487ae80ff002401280690ab6025403980050f5e019403585590b6601fa034c009012a01cc0888025000a1dc403483150ab2248c4e0851d0122503c1ab8099101a0bcc05991450b6e09647da872b22c60a3c28480bb104a4b4a05dc601238502ce0048cd100d20c542ac807f9246270464c807e813300246688069062a156449189c11932026204bc593012d01a6004806903b1025604a823c814b067c0044095846e01cc012809510562dac5a08b2f26be1a6c921837c8147002415d81a30a5e179c2f18ce2812b01cc001800900e600942ac8095062a248c4e089c9193232344158105165e115463685a5076e145c0458273021a199c5e88aec812b002400286b504b601a408287c126d20252050c0090a92424a039c0730fee08da039c2db0356009400287f700e64bc4051882b0e4901ce00480730e4e469c66487f7013a430404d4073800a1fdc0d5802500e64bc405080a3862a248c4e08c4110562d049af95bc81431da461a40738fee026c00280730fee0414046c0090576385c3b481a329424cc47da92df03c2016403384590df501ce00486b5025900960398715011a01cc01240998b0201fa046c23d00e7002400286b300e6137404680990fee1dc4114808909ee03543df86bb0ad6483c1028e3906ce040460085668133023411b4093a2860022046c07309ba0014046877103f5023604d801d0009020e00491d701ba0aec04c921d06e901ce138810500be1592026ccad001100760b68008800b0134002801d00bb01140a9404d803a1c54002801d004b017c9d2401d800a00740f880fb00ba020c0128133011a013403a8187006a152c0f886910be608243fb820f0f1e0afc17a82230e921d743ad8073124e11ca039c2bf09d607c417a81870a961a443fb820f0c461f545f983770cd209140b881750b9a1f8c151839f134a102c26a84bb05d20de4039404d82661a443fb820f0c4608bc15f87d509ba1afc112821b009a248c1338075138e2f348fd89a10cd2198c0b8874905460d8c8e3408d803a07c401281330d22020c2f9805d000a1fdc10780fb0f1e1f5404681870a961e944e38c6717662f3411982f5018502360a781f102661a443fb820f045e0afc3ea84dd09d614dc0688c1700ea099c4e089c7137e272464c8c41127a2f341bb91fb012626841008cc11bae15340b885cd05460d94acd408380ba1592012c01d00ba0094002405d803a0114002404d814a0802022c00919a201d200ec045009a007402e8691050501764218aa0803b013402e801c808b013400e804500bb011ca8b4045808a00143fb804d0aca17cc3c782bf0506156449189bf06ee271c5e68bb30faa210c2ac8b1315422c1c8fd83f9182226c2023c6c1008d011600287f7009a159400e86bf044a01140239516808b001415f81890506086c49189c1188201744df8377138e2f3428e84eb0faa020c2c684ff10862c4c5508f7523f6304404782670089020e4218b08809b002400e80050dee020c668804c8107002400282d70012007437b80050fee1e3c3ea80a10be63344041855915ca248c4e38c6717662f3456c82330145020e00480050142334400e86f70fee0afc3ea822509d6086c49189c1138e26fc620851d179a0ddc02e8ad515ca188c7ba826718122b6c54e858d1aca47ec047804590b20ef45d88044803b020c00e8d790d060a0a00ec083050600143fb80830222023400282bf0436248c4e089bf1932310428e80b30312210c5878b09058a011400e40938faa038a046c4a51382326405989c7179a2ecc6338999011a00143fb80830aca17cc6b481110f1e0afc3ea80bb0ab216144218aa1160e2e2c04940bb801214743fb82bf0faa13742a695c101963f9c0f48581101a16144218aef15420c148fd84eb04f60b9449f408d894a00143fb8111010615944e0851d011a))) (q (q (ReplayFast.packedGroup 6 0x469c00440ab9df60022054ce170011029e5118008813b371400440998576002204ac09d0011021614a800880ff0a44004407b8626002203cc28b001101ce0ae800880d7057c004402f858e0022011c2bd0011006600490ad1b5a44da007c801000b0014017845b019a003c0238152801f00bc00c800f02a5006601780230009003e00787f7000a00bc03f80cd08b60afc0888019043601ac15a884300222c241628127162101ae004800f005e006410d87f70222001403f86bd0c3a033422d82bf054a1f5435d8c2d0d0613ac0c4884314122c2416280ed00d60bcc4eb81a11306022c19990e48033003c3fb8005005e01fc35e878f019a116c15f87d5003201cc01d82b50d362104421856500222c44057892912b62634889838707f21d74056407380120014017800f019a116c2b281a509ba38e491e820b1f2900662ac80090a46001401780cd08b6203c03984dd07da006406591a11f2901ae2c684e7012e2034179830300f2099c035879d1d46259a03cc0091dba238c09e894d177e0a5a035c30304ce0b741d991a8805f0024007802f000a334470a402f8012025403a802f0dee4e92017c09500ea4e94007806b012a2b8415f8075005e2b6c2c684e70fee01ec03c92f1022210b2035c09526fa01d2017c095005e4e9403a402f812a003c00282a500ea210456f8079007602140178009228a385c035801904f20c740bf856a812b0024668800f847a029c007800506b2003c00291d712aa20ac04a408d9992023204ac2b90265003e007823680ff0adc5874069801215340b595c1030205540658257038d008e15b8208801f00240058005054a003c11781f101f6069c15c813300ea1bdc0a786830c3601a40c3854b020a01fc10082ab05420bd401181b70bb6256c4dc91b1024232642c582670299008e00482a10402096c1c981a3030e152c0f886f7029e186c341822f0faa0124043820f04920654011900520e2263438585cd04ce3104055852e810f1dbc78c407f8012096c1c981a300d601143f9820f0ede1c9c3de4045801201ac2d9809f04b60e4c0a186051a920034229857f1dd20112034c009001e07c400282b902661bdc0a7861b0d0601d412d81a701f608bc15287d5020a0e4c7d090370dfa1d243b7820f004208042a182a10046176c0348999054d008e30d807d0bbe01944c68ccb14d205c40e3813d1dba2fbc133897f17ba008a032cc991792019203ec61b19560ff41fd806500d326344f08a69196e207a032cc99133224fc31c86ed04ce3892010c021001100a600481a30a9a00a48a285b3064a497c93190c123960564286824f00cd00a600490430052005c701878b234e49cc860400f801e0014415895480c30024024825304b2007c2cc80590ace1b9c1c7800d08a615fc075829080ab00242d2854d0052143c28983dd24e5007e2f180f0801f026c00486f704b6041400282a50faa006c1c9801f10562dd451a8b0516d6186c27586830a6e01545a0858d19e22cbc81b8fa10e921dbc5be823500c21e54234800f131a198c3328171038e04f476e863b04ce25fc4d08bdd03ae1bba030c08b20b206844a6830504590156004853716ea1bdc5b5868309d6186c51a81a30be61e3c152809f1c2e01ac2a68469165e0fe402a911321b2428483889930776176413381db177a251c05884cb083501560048b7507f214dc37b8b6b0d0613ac12d85f30f1e1d243de8cc916fa1d6c3ae8055125202b202ac61b0faa326449f81c1004b099c3f1401f80121bdc082825b003600144158b7516d6186c3418537003e33145a08025165e02a46d5402580120414415825b000a0a941c990370ede2df43a486f700362dd45b5801f1682331429b86830c362c1451a87d5004a11a4007898d00c21992007c7d51882266487f893f0dde0f0413381d51756003a00fc0090d06186c00282a504b60e4c0d187d50b4a027c00f806b0286181459783f900ca25fc5f986630e921ef4248848700aa145a032c005054a1a0c8b58bef076e04f428b81c71dd20614043857e804b0124012405d8012012412d8143004a114c2bf80eb008b43041c1819e804b00248d3923d00b1007e004806b0b5a096c36683dd0a2e143c00f828d03a2071c215818100ce115c1da401f801201ac2d683dd0a2e0a6c22b83b508022f42002c025003e017400f8025000a03ec3b88065030e0114104856500d21db4354950100ea01b63b88011223e20841b282990a5501a600585330fee083c3c782bf09d6205c11786550faa053c142869b286a248c13389c1137e01d464c88ff13320ddc10f80110c7618e41c38133028e0f141dd8a250086219c17c89a700fa1fe41754065808a1594114804d00e9007e0128075000a019411e802501f608dc0d3810500da01a4001801e80db01d400481870a66053c34d8923137e0ddc61c89c718ce1f5415d91d7026601b40f184eb0bb60e1c2fc8f4f006a3d7c3f1406d8012475c09982bb030e14cc0a7869b1246272464689c1188201fc2d294a100d901fe10080a3055616046034065804a08f4032823680fb0b84377822109461d9a037c00900d21aa40498e1100b202742d8851707b605140c690f319be07f4aa3401f8d52024c00f883503ce1664051406d9446022c139810d0cce2f42032c005003a01d2012c009000a0094032806d046e) (ReplayFast.packedGroup 6 0xd448e5801f0ee6101c22e84ba8013001403b804d00030014161800d057e1fdc1e6801500321334004821b07b2003c00080050596163427583e90c460bec00381a113ae27644e8808f12a22194472899d045a3044133875d077a00f40ea84470de500260028077000a003c00d800d0012011c22187f7079a1e3c15f82c3044a0dcc00c83e90be61fec1f2855904461f6c28e875d0eb600d434982fb09d6133431180151eea2034133858100420edc28b80950e82194c07680792169008600283f909d61064493837719fe00f42af83ac8013001403b8005001e003400d80090fee005416182bf059616340408019099a093401086cd09ba36242b5821b07d21fec01183e505f6068404580b300fe01ac171937b02c9008600282bf05960fa416183cd002a110c1ec800f00021a1c2c684eb05f620344eb89d913a2260c4c781f7122e17e452c8d4f23f608aa004c00500ee003c002824d001a0afc27584cd003617cc00c83e905861fdc1e680150f1e1fec1f282fb004220344eb89d913a2276c28e8983131e26742fc8b8b0012110c34381f70fb629648fd8373076e221c2a68515077e022c05c810f111100260078005001a1fdc00a82bf05860f3400c83e90ff60f9417d8021101a27644ce8b8b049a13ac26689d10bf2275c4c7801b033200248a285b300d6095c0578a6d06e61a141fc802a80430014007800d0fee006c12682bf0be600541e682c30f1e16042c985910012110c343802106e61f6c64c90e501de2962010c01b0032031a004c005001a1fdc3fd83e5099a006c00c8015079a0afc16181990046002403483730076008409e80bb016603dc12a846d02ca20a430a87a9017d0086002800f07f2093434284eb0c46439476e897f04ce2fcc119802a8037159400cc005001a004e02f8076801b001400783cb05ee003c00280190596004c00683cb0586034c221801b079a20bc03b843b00b60dcc29381348037001400983cb0bb60034069844300320b2c273922105861c8c082801b00420dcc29380e90d260fe443289d313c605c440f8077067a038a010c005001a041402d80768037003c00285db0b1a139c3a487630eca11841b9852701d21a4c1fc895b12be17145e683b9060e00f200cc237001a0414002804f00ed004e002801900260fa200cc00507960b0c0d583cd0cb2188c00c823900ee001416584e5001a034c22182c30092010407080df06e6169c349802d21410066002800d006e01da006c00d046d004e002818b001d0036002800d01e201da006c005001a0f9400980190886003c00283cb0bb60b0c12686870596139c2c6861b2442086c411801b19560ff4010802511c22f347ad87e280430d0c6b9931680370014007800105860f2c2ed9221049a163441184e70c361d8c3b280250a8e238c932896712fe0f247dd8d8f110900660028001001e003400982cb09ce16341f281050586093430d83cb244200bc12d85db137200641b9801b072640dc10d87490ede208c1e680db13da099c4a689d110be00fc406809706061e8a00cc00500ed004e0028105001a0f2c27585db002601dc00282c3049a110c34380390c36026407080a900520dcc0e190a10e92009c32c4013800a00341e581050586093403b800504b600bc070809f072600840548373010e1a1409483cc801b20040028077000200141f2801305960414161824d0c360f2c910809900320f3400a8659001a110c343821b09ca01f42ef8065131a00cc5d2400d800a0b2c12690fb06e601146a4809904b60e4c00f805d001901167d080990196166200cc09901c2012407586e700c2021a009c801000a04141e58077000a003c1f2824d0586026402280550ab2110c1b98c2f006a06ac1e680150cb208c486c898d132626640ed946117be075c24c886b2075003e1068005800a003c031801303ea0a043518133013a054a009c0050ff608dc0318013001e19fc002807b0ff6069c072809d012604cc3538187243a03cc02c883503ce04747aa80192916085c1a580cf01820bc43d381bd226d0066072800f0cfe004c0498063000a027409986a7030e487402c807b00721fec0d380f3106a079c26e879301aa04747aa8eaf0c8a01cc78a8385018a0062031c0050ff6026c00280f301e9004e00287fb0026003c002806303e21a24348868f03ea04cc0c380d700e9018e11b8013001e001404e882b15322dd2025c0950095004e00287fb00c620ac009800e80c7003c0a7868303e1003e00287fb001e01d40798236801f20ac07c8005046e02744aa823d020a03ec93c8923138231045a0807b00c6003a07dc04f15d903e600287fb046e039607280f300e903d63fd823681e70014078c099197503be1dd804281cb00143fd82370a6e03bc072800500f620ac55b8b6b12aa2df4ac9813d019a2bb2072c0f1046e00143fd800500f620ac11e86d901c903c63fd800481df1ffc0024009834a0022076d4cf001103ae0e480088017002c10f40e782e60022072c3610011038e8d9800881c3068c004409f813e002206fcccf00110376860800881af19ec00440d586d60022069c6f7001100c6018800881a3237c00440cda4c20022033c0670011032e3f3800881934d5c00440c3a2c6002205fd4bf001102f696f800881774d1c00440b3a0c20022058cce7001102be8d08008815b)) (q (ReplayFast.packedGroup 4 0x2615f8237000a01dc002800300020264004804901c2475c03084430726021c00e83230b02028a004c2bf0209000e002800100121aa407f800d002a000c3b8876d2a0201b403b4003800a01dc008800900021aa40498015228a00347088059009603fc28b83db1cca0634acb81ef0e46192405880028023002400086a9012600548a2800d1c22016402580ff0022145c1ed81450156060c1694015801a1592008c001001203fc400806e801b001400080091c221aa402580ad01ba01da004c00500ee00243fb80010ee21fec02f800d002e06346968051236e10240388031027607940ff81f90f790036002800f00120afc3fb87fb07ca017c1f482fb0ade00541e6824d00021594008844304520acc1b98559006a1a7c006839f0032022c00d801f101a275c4c1889b113e02d40878042803f003c2c985910085006e00782b321ca066c4c3837b14b90066006800900be159400080110ee200648a280c901861ef42ff84d5016d00660538517075e19f47968299241d0036004805f0aca000400882290ff61dc403380e7001a03448a380c90186073a006c057047e05a40424009846e0014004807700f60004050809906920334a50839504b205a2004c237000a01dc00481050002026405494a1017a019c006808d000500360708001014a) (q (ReplayFast.packedGroup 3 0x1400182cb0012163400583e9001a00441b985550a4e3d4c4a889d7000e0bec1ec82368023002c000804d046e08a42b2400d800a002c1f481b104ed002e0028011001e0014001800b059600242c6801506e600344eb880d12ce1554273824d0002205c29691d70bb6149c22185c50ae615c47a9869f07e203644a98bc717661904021846b1d61005600e80008023017c1e5400d92a2003c0028003059600242c68001003a155410d8f528017003c00280990002000c16580090b1a139c37e827700161da4ad7801d07960dcc2aa823901c214b43db8fb50bb6149c60385c5129a0fbc48b8d2d0cfa15c42208cbb1bed) (ReplayFast.packedGroup 2 0x2054c002807700be08f4000c00500ee00040058771000e5404004800301121db4354806c8017000c11b40098aca000e0028077001e002400080070006020c04c80e100a61d04091811b0121002600280130209001e0028077001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462743 : (runProg 6 (evenMask 217) (s2462743,get4 s2462743 0) p2462743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  intro h11 h12 h43 h58 h64 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2462743 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 (R u121 Z3150 121) 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1095 70),(R Z3909 u27 27),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2465⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1293 u58 58),Z4002,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2648⟩,⟨⟨(R u71 Z720 71),Z3593,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1488,Z4087,Z1488,Z1488⟩,(R Z2141 u58 58),Z2755⟩,⟨⟨Z926,Z3776,Z926,Z926⟩,⟨Z1615,Z4163,Z1615,Z1615⟩,Z2329,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3251 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1130 7),Z3927,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1827,(R u57 Z2497 57)⟩,⟨⟨(R Z469 u76 76),Z3439,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R (R Z1373 u75 75) u123 123),Z4035,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,(R u7 Z1977 7),Z2664⟩,⟨⟨(R Z787 u76 76),Z3641,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1516,Z4105,Z1516,Z1516⟩,(R u43 Z2191 43),Z2779⟩,⟨⟨Z963,Z3813,Z963,Z963⟩,(R u1 Z1644 1),Z2353,Z2882⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3276 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1170,Z3952,Z1170,Z1170⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,⟨Z1406,Z4052,Z1406,Z1406⟩,Z2017,Z2686⟩,⟨⟨Z849,Z3683,Z849,Z849⟩,⟨Z1538,Z4122,Z1538,Z1538⟩,(R u12 Z2238 12),Z2801⟩,⟨⟨Z990,Z3859,Z990,Z990⟩,Z1701,Z2376,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3322,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1213,Z3984,Z1213,Z1213⟩,(R Z1901 u69 69),Z2604⟩,⟨⟨(R u6 Z650 6),Z3530,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1439,(R Z4070 u27 27),Z1439,Z1439⟩,Z2060,Z2704⟩,⟨⟨Z884,Z3722,Z884,Z884⟩,⟨Z1576,Z4147,Z1576,Z1576⟩,Z2280,Z2821⟩,⟨⟨(R Z1051 u69 69),Z3882,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,(R Z2406 u15 15),(R Z3076 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3173 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1102 70),Z3913,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1794 u107 107),Z2472⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3380,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨Z1307,Z4006,Z1307,Z1307⟩,(R u70 Z1944 70),Z2652⟩,⟨⟨(R u71 Z732 71),Z3599,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1493,Z4091,Z1493,Z1493⟩,Z2156,Z2759⟩,⟨⟨Z933,Z3783,Z933,Z933⟩,⟨Z1621,Z4167,Z1621,Z1621⟩,Z2333,Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3262 u123 123) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1144 71),Z3931,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1833,(R u57 Z2505 57)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3446,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R u12 Z1387 12),Z4040,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u71 Z1991 71),Z2674⟩,⟨⟨(R u1 Z802 1),Z3653,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1520,Z4109,Z1520,Z1520⟩,(R u43 Z2226 43),Z2783⟩,⟨⟨Z975,Z3825,Z975,Z975⟩,(R u1 Z1653 1),Z2358,Z2891⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u64 Z3280 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1187,Z3962,Z1187,Z1187⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨Z618,Z3505,Z618,Z618⟩,⟨Z1414,Z4057,Z1414,Z1414⟩,Z2028,Z2690⟩,⟨⟨Z860,Z3691,Z860,Z860⟩,⟨Z1561,Z4135,Z1561,Z1561⟩,(R u12 Z2242 12),Z2806⟩,⟨⟨Z999,Z3863,Z999,Z999⟩,Z1710,Z2380,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1269,Z3988,Z1269,Z1269⟩,Z1905,Z2618⟩,⟨⟨(R u70 Z661 70),Z3546,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1451 u61 61),(R Z4074 u27 27),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2072 57),Z2713⟩,⟨⟨Z894,Z3738,Z894,Z894⟩,⟨Z1582,Z4151,Z1582,Z1582⟩,Z2287,Z2833⟩,⟨⟨Z1057,Z3887,Z1057,Z1057⟩,Z1743,Z2416,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3193 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1113 7),Z3917,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R Z2482 u128 128)⟩,⟨⟨(R u12 Z437 12),Z3386,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4010,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2656⟩,⟨⟨(R u12 Z752 12),Z3613,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨Z1505,Z4096,Z1505,Z1505⟩,(R Z2165 u105 105),Z2764⟩,⟨⟨Z945,Z3789,Z945,Z945⟩,Z1630,Z2337,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3268 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1152 71),Z3935,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1839,Z2547⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3469,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R u12 Z1391 12),Z4044,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u71 Z1999 71),Z2678⟩,⟨⟨(R u1 Z811 1),Z3660,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1526,Z4114,Z1526,Z1526⟩,(R u43 (R u12 Z2230 12) 43),Z2790⟩,⟨⟨Z979,Z3833,Z979,Z979⟩,(R u65 Z1673 65),Z2362,Z2898⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3284 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1196,Z3970,Z1196,Z1196⟩,Z1879,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3512,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1425 u76 76),Z4061,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2042,Z2694⟩,⟨⟨Z870,Z3710,Z870,Z870⟩,⟨Z1565,Z4139,Z1565,Z1565⟩,Z2263,Z2810⟩,⟨⟨Z1003,Z3873,Z1003,Z1003⟩,Z1720,Z2384,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1274,Z3992,Z1274,Z1274⟩,(R u6 Z1915 6),Z2630⟩,⟨⟨(R u70 Z670 70),Z3563,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1475 u89 89),Z4078,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2117,(R Z2724 u61 61)⟩,⟨⟨Z898,Z3746,Z898,Z898⟩,⟨Z1587,Z4155,Z1587,Z1587⟩,(R Z2297 u61 61),Z2837⟩,⟨⟨(R u6 Z1073 6),Z3899,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u43 Z1748 43),(R Z2434 u107 107),(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3219 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1122 7),Z3923,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1823,(R Z2487 u128 128)⟩,⟨⟨Z454,Z3433,Z454,Z454⟩,⟨Z1353,Z4014,Z1353,Z1353⟩,(R u7 Z1962 7),Z2660⟩,⟨⟨Z769,Z3623,Z769,Z769⟩,⟨Z1511,Z4100,Z1511,Z1511⟩,(R Z2169 u122 122),Z2770⟩,⟨⟨Z951,Z3803,Z951,Z951⟩,(R Z1637 u128 128),Z2342,Z2869⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u64 Z3272 64),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1158,Z3942,Z1158,Z1158⟩,Z1848,(R Z2562 u58 58)⟩,⟨⟨Z590,Z3477,Z590,Z590⟩,⟨(R u12 Z1395 12),(R Z4048 u27 27),(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u71 Z2004 71),Z2682⟩,⟨⟨(R u65 Z830 65),Z3670,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1531,Z4118,Z1531,Z1531⟩,Z2234,Z2794⟩,⟨⟨Z984,Z3840,Z984,Z984⟩,Z1695,Z2369,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3318,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1204,Z3978,Z1204,Z1204⟩,Z1884,Z2598⟩,⟨⟨(R u6 Z641 6),Z3519,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1430,(R Z4065 u27 27),Z1430,Z1430⟩,Z2049,Z2698⟩,⟨⟨Z876,Z3716,Z876,Z876⟩,⟨Z1570,Z4143,Z1570,Z1570⟩,(R (R Z2273 u76 76) u107 107),Z2817⟩,⟨⟨Z1022,Z3877,Z1022,Z1022⟩,Z1725,(R u43 Z2393 43),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3351,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1286,Z3998,Z1286,Z1286⟩,(R u6 Z1923 6),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3569,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1484,Z4083,Z1484,Z1484⟩,Z2126,(R u125 Z2735 125)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3759,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,⟨(R u64 Z1603 64),Z4159,(R u64 Z1603 64),(R u64 Z1603 64)⟩,(R Z2302 u61 61),Z2841⟩,⟨⟨(R u70 Z1086 70),Z3905,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u43 Z1754 43),(R u64 Z2455 64),(R u125 (R u121 Z3143 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 Z3155 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1097 70),(R Z3910 u27 27),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2466⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1294 u58 58),Z4003,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2649⟩,⟨⟨(R u71 Z721 71),Z3595,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1490,Z4088,Z1490,Z1490⟩,(R Z2142 u58 58),Z2756⟩,⟨⟨Z928,Z3778,Z928,Z928⟩,⟨Z1616,Z4164,Z1616,Z1616⟩,Z2330,Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3252 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1132,Z3928,Z1132,Z1132⟩,Z1828,(R u57 Z2499 57)⟩,⟨⟨(R Z471 u76 76),Z3441,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4036,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u7 Z1978 7),Z2665⟩,⟨⟨Z792,Z3645,Z792,Z792⟩,⟨Z1517,Z4106,Z1517,Z1517⟩,Z2223,Z2780⟩,⟨⟨Z972,Z3817,Z972,Z972⟩,(R u1 Z1647 1),Z2355,Z2886⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z3277 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1174,Z3954,Z1174,Z1174⟩,Z1860,Z2579⟩,⟨⟨Z610,Z3498,Z610,Z610⟩,⟨Z1408,Z4054,Z1408,Z1408⟩,Z2019,Z2687⟩,⟨⟨Z854,Z3688,Z854,Z854⟩,⟨Z1549,Z4132,Z1549,Z1549⟩,(R u12 Z2239 12),Z2802⟩,⟨⟨Z992,Z3860,Z992,Z992⟩,Z1704,Z2377,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3323,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u57 Z1223 57),(R Z3985 u27 27),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1902 u69 69),Z2615⟩,⟨⟨(R u6 Z651 6),Z3531,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1442,(R Z4071 u27 27),Z1442,Z1442⟩,Z2061,Z2706⟩,⟨⟨Z886,Z3733,Z886,Z886⟩,⟨Z1578,Z4148,Z1578,Z1578⟩,Z2281,Z2823⟩,⟨⟨(R Z1053 u69 69),Z3883,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2410,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3174 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1103 70),Z3914,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1796 u107 107),Z2474⟩,⟨⟨Z421,Z3382,Z421,Z421⟩,⟨Z1309,Z4007,Z1309,Z1309⟩,(R u70 Z1946 70),Z2653⟩,⟨⟨(R Z735 u75 75),Z3602,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1494,Z4093,Z1494,Z1494⟩,Z2158,Z2760⟩,⟨⟨Z937,Z3784,Z937,Z937⟩,Z1624,Z2334,Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3265 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1146 71),Z3932,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1834,(R u57 Z2506 57)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3451,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1388,Z4041,Z1388,Z1388⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨(R u1 Z804 1),Z3654,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1522,Z4110,Z1522,Z1522⟩,(R u43 (R u12 Z2227 12) 43),Z2784⟩,⟨⟨Z976,Z3827,Z976,Z976⟩,(R u1 Z1656 1),Z2359,Z2892⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3281 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1191,Z3964,Z1191,Z1191⟩,(R Z1875 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z619,Z3508,Z619,Z619⟩,⟨Z1416,Z4058,Z1416,Z1416⟩,Z2035,Z2691⟩,⟨⟨Z863,Z3696,Z863,Z863⟩,⟨Z1562,Z4136,Z1562,Z1562⟩,(R u12 Z2243 12),Z2807⟩,⟨⟨Z1000,Z3864,Z1000,Z1000⟩,Z1715,Z2381,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1270,Z3989,Z1270,Z1270⟩,(R u6 Z1909 6),Z2619⟩,⟨⟨(R u70 Z664 70),Z3547,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1452 u61 61),(R Z4075 u27 27),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 (R u43 Z2076 43) 57),Z2719⟩,⟨⟨Z895,Z3739,Z895,Z895⟩,⟨Z1583,Z4152,Z1583,Z1583⟩,Z2289,Z2834⟩,⟨⟨(R u6 Z1063 6),Z3888,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,Z2418,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1116 7),Z3918,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1803,(R Z2484 u128 128)⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R (R Z1319 u89 89) u122 122),Z4011,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1951 70),Z2657⟩,⟨⟨(R u12 Z758 12),Z3615,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1508,Z4097,Z1508,Z1508⟩,(R (R Z2166 u105 105) u122 122),Z2765⟩,⟨⟨Z947,Z3791,Z947,Z947⟩,Z1634,Z2339,Z2862⟩⟩,⟨⟨⟨Z141,(R u64 Z3269 64),Z141,Z141⟩,⟨(R u71 Z1153 71),Z3936,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1842,Z2548⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3470,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨(R u12 Z1392 12),Z4045,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u71 Z2000 71),Z2679⟩,⟨⟨Z814,Z3661,Z814,Z814⟩,⟨Z1528,Z4115,Z1528,Z1528⟩,(R u43 Z2231 43),Z2791⟩,⟨⟨Z980,Z3835,Z980,Z980⟩,(R u65 Z1679 65),Z2366,Z2901⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3289 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1198,Z3972,Z1198,Z1198⟩,Z1880,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3514,Z633,Z633⟩,⟨(R Z1426 u76 76),Z4062,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2043,Z2695⟩,⟨⟨Z872,Z3712,Z872,Z872⟩,⟨Z1566,Z4140,Z1566,Z1566⟩,Z2266,Z2811⟩,⟨⟨Z1004,Z3874,Z1004,Z1004⟩,Z1721,Z2385,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3337,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1275,Z3993,Z1275,Z1275⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨(R u70 Z673 70),Z3564,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1481,Z4079,Z1481,Z1481⟩,Z2119,(R Z2725 u61 61)⟩,⟨⟨Z899,Z3749,Z899,Z899⟩,⟨Z1595,Z4156,Z1595,Z1595⟩,(R Z2299 u61 61),Z2838⟩,⟨⟨(R u6 Z1076 6),Z3900,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2435,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3220 64),Z35,Z35⟩,⟨(R u7 Z1124 7),Z3924,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1824,(R u57 Z2490 57)⟩,⟨⟨Z457,Z3434,Z457,Z457⟩,⟨(R (R Z1370 u89 89) u123 123),Z4032,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2661⟩,⟨⟨Z775,Z3629,Z775,Z775⟩,⟨Z1512,Z4101,Z1512,Z1512⟩,(R u43 Z2181 43),Z2771⟩,⟨⟨Z954,Z3805,Z954,Z954⟩,(R Z1638 u128 128),Z2346,(R u64 Z2870 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u64 Z3273 64),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1163,Z3946,Z1163,Z1163⟩,Z1849,(R Z2563 u58 58)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3479,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1402,Z4049,Z1402,Z1402⟩,Z2005,Z2683⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3671,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1532,Z4119,Z1532,Z1532⟩,Z2235,Z2796⟩,⟨⟨Z985,Z3841,Z985,Z985⟩,Z1696,Z2371,Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1207,Z3981,Z1207,Z1207⟩,Z1886,Z2600⟩,⟨⟨(R u6 Z642 6),Z3521,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1431,(R Z4066 u27 27),Z1431,Z1431⟩,Z2051,Z2699⟩,⟨⟨Z878,Z3718,Z878,Z878⟩,⟨Z1571,Z4144,Z1571,Z1571⟩,(R (R Z2274 u76 76) u107 107),Z2818⟩,⟨⟨(R Z1025 u5 5),Z3879,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,(R u43 Z2394 43),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3352,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1290,Z3999,Z1290,Z1290⟩,(R u6 Z1924 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3570,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1485,Z4084,Z1485,Z1485⟩,Z2135,(R Z2749 u113 113)⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z3763,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,⟨(R u64 Z1607 64),Z4160,(R u64 Z1607 64),(R u64 Z1607 64)⟩,(R u125 Z2305 125),Z2843⟩,⟨⟨(R u70 Z1089 70),Z3906,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u43 Z1760 43),Z2457,(R u125 (R u121 Z3144 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3158,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1099 70),Z3911,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2468⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1295 u58 58),Z4004,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2650⟩,⟨⟨(R u71 Z726 71),Z3596,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1491,Z4089,Z1491,Z1491⟩,(R Z2143 u58 58),Z2757⟩,⟨⟨Z929,Z3780,Z929,Z929⟩,⟨Z1618,Z4165,Z1618,Z1618⟩,Z2331,Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3253 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1139 71),Z3929,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1829,(R u57 Z2502 57)⟩,⟨⟨(R Z473 u76 76),Z3443,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1375,Z4037,Z1375,Z1375⟩,Z1979,Z2666⟩,⟨⟨(R u1 Z795 1),Z3651,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1518,Z4107,Z1518,Z1518⟩,(R u43 Z2224 43),Z2781⟩,⟨⟨Z973,Z3823,Z973,Z973⟩,(R u1 Z1649 1),Z2356,Z2888⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z3278 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1176,Z3956,Z1176,Z1176⟩,Z1866,Z2580⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,⟨Z1410,Z4055,Z1410,Z1410⟩,Z2022,Z2688⟩,⟨⟨Z856,Z3689,Z856,Z856⟩,⟨(R (R Z1555 u15 15) u27 27),Z4133,(R (R Z1555 u15 15) u27 27),(R (R Z1555 u15 15) u27 27)⟩,Z2240,Z2803⟩,⟨⟨Z994,Z3861,Z994,Z994⟩,Z1705,Z2378,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3324,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u57 Z1225 57),(R Z3986 u27 27),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1903 u69 69),Z2616⟩,⟨⟨(R u6 Z653 6),Z3543,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1445,(R Z4072 u27 27),Z1445,Z1445⟩,(R u57 (R u43 Z2067 43) 57),Z2707⟩,⟨⟨Z889,Z3735,Z889,Z889⟩,⟨Z1579,Z4149,Z1579,Z1579⟩,Z2283,Z2824⟩,⟨⟨(R Z1054 u69 69),Z3884,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,Z2411,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3183 u58 58) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z3915,Z1105,Z1105⟩,(R Z1797 u107 107),Z2476⟩,⟨⟨(R u12 Z433 12),Z3384,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1312,Z4008,Z1312,Z1312⟩,(R u70 Z1947 70),Z2654⟩,⟨⟨Z739,Z3606,Z739,Z739⟩,⟨Z1499,Z4094,Z1499,Z1499⟩,Z2161,Z2761⟩,⟨⟨Z939,Z3786,Z939,Z939⟩,Z1625,Z2335,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3266 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1148 71),Z3933,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1836,Z2511⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3456,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R u12 Z1389 12),Z4042,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u71 Z1994 71),Z2676⟩,⟨⟨(R u1 Z806 1),Z3656,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1523,Z4111,Z1523,Z1523⟩,(R u43 Z2228 43),Z2785⟩,⟨⟨Z977,Z3828,Z977,Z977⟩,Z1661,Z2360,Z2895⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3282 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1193,Z3966,Z1193,Z1193⟩,(R Z1876 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3509,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1419,Z4059,Z1419,Z1419⟩,Z2039,Z2692⟩,⟨⟨Z866,Z3707,Z866,Z866⟩,⟨Z1563,Z4137,Z1563,Z1563⟩,Z2260,Z2808⟩,⟨⟨Z1001,Z3866,Z1001,Z1001⟩,Z1716,Z2382,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1271,Z3990,Z1271,Z1271⟩,(R u6 Z1912 6),Z2620⟩,⟨⟨(R u70 Z667 70),Z3548,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1453 u61 61),(R Z4076 u27 27),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 (R u43 Z2078 43) 57),(R Z2721 u61 61)⟩,⟨⟨Z896,Z3741,Z896,Z896⟩,⟨Z1584,Z4153,Z1584,Z1584⟩,Z2291,Z2835⟩,⟨⟨(R u6 Z1065 6),Z3896,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1745,(R Z2430 u107 107),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3210 u122 122) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1118 7),Z3921,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1820,(R Z2485 u128 128)⟩,⟨⟨(R Z446 u9 9),Z3390,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4012,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1952,Z2658⟩,⟨⟨(R Z763 u15 15),Z3619,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨Z1509,Z4098,Z1509,Z1509⟩,(R (R Z2167 u105 105) u122 122),Z2766⟩,⟨⟨Z949,Z3792,Z949,Z949⟩,(R Z1635 u128 128),Z2340,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R u64 Z3270 64),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1155 71),Z3937,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1846,Z2557⟩,⟨⟨(R u12 Z553 12),Z3471,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1393,Z4046,Z1393,Z1393⟩,(R u71 Z2002 71),Z2680⟩,⟨⟨(R u65 Z821 65),Z3665,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1529,Z4116,Z1529,Z1529⟩,(R u43 (R u12 Z2232 12) 43),Z2792⟩,⟨⟨Z981,Z3837,Z981,Z981⟩,(R (R Z1687 u105 105) u113 113),Z2367,Z2904⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3290 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1200,Z3974,Z1200,Z1200⟩,Z1881,Z2594⟩,⟨⟨(R u6 Z635 6),Z3515,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1427 u76 76),(R Z4063 u27 27),(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2045,Z2696⟩,⟨⟨Z873,Z3713,Z873,Z873⟩,⟨Z1567,Z4141,Z1567,Z1567⟩,(R (R Z2271 u76 76) u107 107),Z2812⟩,⟨⟨Z1013,Z3875,Z1013,Z1013⟩,Z1722,(R u43 Z2387 43),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨⟨Z315,Z3339,Z315,Z315⟩,⟨Z1277,Z3994,Z1277,Z1277⟩,(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3566,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1482,Z4081,Z1482,Z1482⟩,Z2122,(R Z2726 u61 61)⟩,⟨⟨Z902,Z3756,Z902,Z902⟩,⟨(R u64 Z1597 64),Z4157,(R u64 Z1597 64),(R u64 Z1597 64)⟩,(R Z2300 u61 61),Z2839⟩,⟨⟨(R u6 Z1077 6),Z3901,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u43 Z1751 43),(R u64 Z2445 64),(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3221 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1126 7),Z3925,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1825,(R u57 Z2493 57)⟩,⟨⟨Z466,Z3436,Z466,Z466⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),(R Z4033 u27 27),(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨Z781,Z3632,Z781,Z781⟩,⟨Z1513,Z4102,Z1513,Z1513⟩,(R u43 (R u11 Z2183 11) 43),Z2776⟩,⟨⟨Z955,Z3806,Z955,Z955⟩,(R Z1639 u128 128),Z2348,Z2875⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3274 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1164,Z3948,Z1164,Z1164⟩,Z1850,(R Z2565 u58 58)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3486,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1403,Z4050,Z1403,Z1403⟩,Z2011,Z2684⟩,⟨⟨Z845,Z3680,Z845,Z845⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,(R u12 Z2236 12),Z2797⟩,⟨⟨Z986,Z3854,Z986,Z986⟩,Z1698,Z2372,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1210,Z3982,Z1210,Z1210⟩,Z1889,Z2601⟩,⟨⟨(R u6 Z647 6),Z3522,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1434,(R Z4068 u27 27),Z1434,Z1434⟩,Z2054,Z2700⟩,⟨⟨Z880,Z3719,Z880,Z880⟩,⟨Z1572,Z4145,Z1572,Z1572⟩,Z2276,Z2819⟩,⟨⟨(R Z1027 u5 5),Z3880,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2396,Z3052⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3353,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1291 u58 58),Z4000,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z682,Z3589,Z682,Z682⟩,⟨Z1486,Z4085,Z1486,Z1486⟩,(R Z2138 u58 58),Z2753⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3774,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,⟨Z1608,Z4161,Z1608,Z1608⟩,(R u125 Z2318 125),Z2844⟩,⟨⟨(R u70 Z1091 70),Z3907,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u43 Z1763 43),Z2462,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3172 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1100 70),Z3912,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2470⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1306,Z4005,Z1306,Z1306⟩,(R u70 Z1941 70),Z2651⟩,⟨⟨(R u71 Z727 71),Z3598,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1492,Z4090,Z1492,Z1492⟩,Z2154,Z2758⟩,⟨⟨Z931,Z3782,Z931,Z931⟩,⟨Z1619,Z4166,Z1619,Z1619⟩,Z2332,Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1142 71),Z3930,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1830,(R u57 Z2503 57)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3445,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨Z1386,Z4039,Z1386,Z1386⟩,(R u71 Z1988 71),Z2667⟩,⟨⟨(R u1 Z798 1),Z3652,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1519,Z4108,Z1519,Z1519⟩,(R u43 Z2225 43),Z2782⟩,⟨⟨Z974,Z3824,Z974,Z974⟩,(R u1 Z1650 1),Z2357,Z2889⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 Z3279 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1181,Z3958,Z1181,Z1181⟩,Z1869,Z2583⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,⟨Z1412,Z4056,Z1412,Z1412⟩,Z2023,Z2689⟩,⟨⟨Z858,Z3690,Z858,Z858⟩,⟨(R (R Z1559 u15 15) u27 27),Z4134,(R (R Z1559 u15 15) u27 27),(R (R Z1559 u15 15) u27 27)⟩,(R u12 Z2241 12),Z2804⟩,⟨⟨Z998,Z3862,Z998,Z998⟩,Z1707,Z2379,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3325,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u57 Z1234 57),Z3987,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1904 u69 69),Z2617⟩,⟨⟨Z656,Z3545,Z656,Z656⟩,⟨(R Z1450 u61 61),(R Z4073 u27 27),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2070 57),Z2710⟩,⟨⟨Z892,Z3737,Z892,Z892⟩,⟨Z1581,Z4150,Z1581,Z1581⟩,Z2285,Z2831⟩,⟨⟨(R Z1056 u69 69),Z3885,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1742,Z2412,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 Z3192 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,Z3916,Z1110,Z1110⟩,(R Z1798 u107 107),Z2479⟩,⟨⟨(R u12 Z434 12),Z3385,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4009,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2655⟩,⟨⟨(R u12 Z751 12),Z3610,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1500,Z4095,Z1500,Z1500⟩,(R (R Z2164 u105 105) u122 122),Z2762⟩,⟨⟨Z942,Z3787,Z942,Z942⟩,Z1627,Z2336,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3267 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1150 71),Z3934,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,Z2541⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3458,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨Z1390,Z4043,Z1390,Z1390⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨(R u1 Z809 1),Z3658,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1525,Z4112,Z1525,Z1525⟩,(R u43 Z2229 43),Z2786⟩,⟨⟨Z978,Z3830,Z978,Z978⟩,(R u65 Z1670 65),Z2361,Z2897⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3283 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1194,Z3968,Z1194,Z1194⟩,(R Z1877 u5 5),(R Z2590 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3510,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1422 u76 76),Z4060,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2040,Z2693⟩,⟨⟨Z868,Z3708,Z868,Z868⟩,⟨Z1564,Z4138,Z1564,Z1564⟩,Z2261,Z2809⟩,⟨⟨Z1002,Z3868,Z1002,Z1002⟩,Z1718,(R u43 Z2383 43),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1272,Z3991,Z1272,Z1272⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨(R u70 Z668 70),Z3550,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1454 u61 61),Z4077,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2081 57),(R Z2722 u61 61)⟩,⟨⟨Z897,Z3743,Z897,Z897⟩,⟨Z1586,Z4154,Z1586,Z1586⟩,Z2294,Z2836⟩,⟨⟨(R u6 Z1067 6),Z3898,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,(R Z2433 u107 107),(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1120 7),Z3922,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1822,(R Z2486 u128 128)⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R Z1321 u122 122),Z4013,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,Z2659⟩,⟨⟨Z768,Z3620,Z768,Z768⟩,⟨Z1510,Z4099,Z1510,Z1510⟩,(R (R Z2168 u105 105) u122 122),Z2768⟩,⟨⟨Z950,Z3801,Z950,Z950⟩,(R Z1636 u128 128),Z2341,(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u64 Z3271 64),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u71 Z1156 71),Z3938,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,Z2560⟩,⟨⟨Z580,Z3472,Z580,Z580⟩,⟨(R u12 Z1394 12),Z4047,(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u71 Z2003 71),Z2681⟩,⟨⟨(R u65 Z824 65),Z3666,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1530,Z4117,Z1530,Z1530⟩,(R u43 (R u12 Z2233 12) 43),Z2793⟩,⟨⟨Z982,Z3839,Z982,Z982⟩,Z1693,Z2368,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3317,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1202,Z3976,Z1202,Z1202⟩,Z1883,Z2597⟩,⟨⟨(R u6 Z638 6),Z3517,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1428,(R Z4064 u27 27),Z1428,Z1428⟩,Z2048,Z2697⟩,⟨⟨Z875,Z3715,Z875,Z875⟩,⟨Z1569,Z4142,Z1569,Z1569⟩,(R (R Z2272 u76 76) u107 107),Z2813⟩,⟨⟨Z1019,Z3876,Z1019,Z1019⟩,Z1724,(R u43 Z2388 43),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1283,Z3997,Z1283,Z1283⟩,(R u6 Z1921 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3568,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1483,Z4082,Z1483,Z1483⟩,Z2124,(R u125 Z2728 125)⟩,⟨⟨Z905,Z3757,Z905,Z905⟩,⟨Z1601,Z4158,Z1601,Z1601⟩,(R Z2301 u61 61),Z2840⟩,⟨⟨Z1079,Z3902,Z1079,Z1079⟩,Z1752,(R u64 Z2449 64),(R u125 (R u121 Z3142 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3237 u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1129 7),Z3926,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨(R Z468 u76 76),Z3437,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4034,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,(R u7 Z1971 7),Z2663⟩,⟨⟨(R Z786 u76 76),Z3635,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1514,Z4104,Z1514,Z1514⟩,(R u43 (R u11 Z2190 11) 43),Z2777⟩,⟨⟨Z958,Z3808,Z958,Z958⟩,Z1640,Z2351,(R u64 Z2879 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3275 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1168,(R Z3950 u27 27),Z1168,Z1168⟩,Z1851,(R Z2566 u58 58)⟩,⟨⟨Z607,Z3488,Z607,Z607⟩,⟨Z1405,Z4051,Z1405,Z1405⟩,Z2016,Z2685⟩,⟨⟨Z847,Z3682,Z847,Z847⟩,⟨Z1536,Z4121,Z1536,Z1536⟩,Z2237,Z2800⟩,⟨⟨Z988,Z3858,Z988,Z988⟩,Z1699,Z2374,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3321,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1212,Z3983,Z1212,Z1212⟩,(R Z1900 u69 69),Z2603⟩,⟨⟨(R u6 Z648 6),Z3524,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1436,(R Z4069 u27 27),Z1436,Z1436⟩,Z2059,Z2703⟩,⟨⟨Z882,Z3721,Z882,Z882⟩,⟨Z1573,Z4146,Z1573,Z1573⟩,Z2278,Z2820⟩,⟨⟨Z1032,Z3881,Z1032,Z1032⟩,Z1731,(R u43 Z2399 43),(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1292 u58 58),Z4001,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,Z2647⟩,⟨⟨(R u71 Z714 71),Z3591,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1487,Z4086,Z1487,Z1487⟩,(R Z2140 u58 58),Z2754⟩,⟨⟨Z925,Z3775,Z925,Z925⟩,⟨Z1614,Z4162,Z1614,Z1614⟩,(R Z2324 u105 105),Z2845⟩,⟨⟨(R u70 Z1093 70),Z3908,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1769 u3 3),Z2463,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462743 ok2462743)
