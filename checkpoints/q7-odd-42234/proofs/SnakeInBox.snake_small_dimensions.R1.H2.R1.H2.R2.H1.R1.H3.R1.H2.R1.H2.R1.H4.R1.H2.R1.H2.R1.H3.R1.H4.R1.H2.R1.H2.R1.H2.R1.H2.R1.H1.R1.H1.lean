import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153061708849987774) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 927851487757353094) (lf 9445746397716005191888)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 14631223386) (lf 103916265447589) (lf 103916265447589)) (lf 1695823) (lf 136904835915945)) (node (node (lf 999903581619609754) (lf 3162443) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 35738222026805) (lf 138553498501216) (lf 35738222026805) (lf 35738222026805)) (lf 778311) (lf 69826438324327)) (node (node (lf 1384489) (lf 3473789) (lf 1384489) (lf 1384489)) (lf 35738222010401) (lf 139103053766869) (lf 135255098540210))) (node (node (node (lf 565253) (lf 70926889525345) (lf 565253) (lf 565253)) (node (lf 12819226791) (lf 15033573472) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 1892455)) (node (node (lf 729121) (lf 3244315) (lf 729121) (lf 729121)) (node (lf 1107989974287311026) (lf 128655343566906) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 16040714443) (lf 131407546245347)) (node (node (lf 1306066984232058915) (lf 3440987) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399665309) (lf 139653681234026) (lf 103916399665309) (lf 103916399665309)) (lf 6510288969) (lf 140203773485287)) (node (node (lf 128105521160359) (lf 12080021509) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 1826911) (lf 16577781943))) (node (node (node (lf 630789) (lf 141304224751857) (lf 630789) (lf 630789)) (node (lf 106114751783085) (lf 12215189544) (lf 106114751783085) (lf 106114751783085)) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288719529) (lf 116561655005256) (lf 106115288719529) (lf 106115288719529)) (lf 132505178595529) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 3408231) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 1558297154224209946) (lf 62129722695729)) (node (node (lf 10994736881380318609451) (lf 819205) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15235326147) (lf 140202699612319) (lf 1153058410315055288))) (node (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (lf 5436448837) (lf 66527500754985)) (node (node (lf 10537361557) (lf 3408193) (lf 10537361557) (lf 10537361557)) (node (lf 105016045559987) (lf 136353669906516) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237843) (lf 139104396091597)) (node (node (lf 1324114368627269666) (lf 3482023) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 105015911309487) (lf 1810525) (lf 141303419347153)) (node (node (lf 3288703019) (lf 12080701492) (lf 3288703019) (lf 3288703019)) (lf 918844288368394372) (lf 106390194929469984315408416) (lf 69826438225983)))) (node (node (node (node (lf 1597573) (lf 70927023841393) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 1491089) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 14161240211) (lf 3293455) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571364) (lf 15704965226) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449747535) (lf 132506789159081)) (node (node (lf 53330676293661) (lf 3178833) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860085) (lf 16107044964) (lf 68723570860085) (lf 68723570860085)) (lf 5973385289) (lf 69826438291535)) (node (node (lf 89462576903014139050622984) (lf 3383707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96718788228421268288176160) (lf 123709890928845) (lf 991285))) (node (node (node (lf 1613957) (lf 70926621089857) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 15436226662) (lf 1450033) (lf 1450033)) (lf 8560262138234951729288) (lf 1612345848116068390)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 130307900334251)) (node (node (lf 11476983971) (lf 3375457) (lf 11476983971) (lf 11476983971)) (node (lf 106115557138605) (lf 138555109113976) (lf 106115557138605) (lf 106115557138605)) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 6789194545579406164104) (lf 12482723845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 8523620447) (lf 13872528070709319761976))) (node (node (node (lf 1417361) (lf 141304224686273) (lf 1417361) (lf 1417361)) (node (lf 106114751766697) (lf 116559507521576) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 9076843046387410583718)) (node (node (lf 981886983952621714) (lf 3391797) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136902151184565) (lf 126457259802696) (lf 136902151184565) (lf 136902151184565)) (lf 8855378520966094717072) (lf 59930565189709)) (node (node (lf 99517413499043) (lf 3359083) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956079) (lf 121510733439179) (lf 111225898279995991999184944)) (node (node (lf 129204227498147) (lf 15704342533) (lf 129204227498147) (lf 129204227498147)) (lf 14161633475) (lf 1144037465621381278) (lf 68726792364093))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 123157382692916) (lf 12550824099) (lf 12550824099)) (lf 7315628109) (lf 62129454227497)) (node (node (lf 12684894365) (lf 3522881) (lf 12684894365) (lf 12684894365)) (node (lf 103916399648923) (lf 14630551642) (lf 103916399648923) (lf 103916399648923)) (lf 117112149942421) (lf 1080994218401956012)) (node (node (lf 100617059377319) (lf 3375481) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 53332555816989) (lf 9445818464107210014928)) (node (node (lf 90673421238059478307651620) (lf 13422878792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 123710025212065) (lf 14093889002892771967038)))) (node (node (node (node (lf 1335443) (lf 70927023808609) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 12886089792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 99135754527527676485877768) (lf 15504007331)) (node (node (lf 99516339626131) (lf 3375385) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163456660) (lf 17047142526) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731143) (lf 1080992019110232232)) (node (node (lf 123708011454623) (lf 3359063) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311917) (lf 128658296356966) (lf 68723839311917) (lf 68723839311917)) (lf 794713) (lf 140203907735787)) (node (node (lf 89464347826477860678582280) (lf 3506559) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421873) (lf 139103322218653) (lf 827477))) (node (node (node (lf 4899282953) (lf 141304359002353) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446959) (lf 16107315312) (lf 62126769446959) (lf 62126769446959)) (lf 58829979623499) (lf 135805726957799)) (node (node (lf 120407194837147) (lf 3424553) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119913) (lf 123158187999296) (lf 66524279119913) (lf 66524279119913)) (lf 53331750395977) (lf 129207851638955)) (node (node (lf 15235113123) (lf 3490145) (lf 15235113123) (lf 15235113123)) (lf 139101174472861) (lf 136354476007624) (lf 9372026984762366017710)) (node (node (lf 8560118009301034123400) (lf 13422362629) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 69825364451407) (lf 136905775456473))) (node (node (node (lf 1679533) (lf 141303956119745) (lf 1679533) (lf 1679533)) (node (lf 7084346957107568115856) (lf 126455112319016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173398221003) (lf 62129454243941)) (node (node (lf 4093878299) (lf 3440955) (lf 4093878299) (lf 4093878299)) (node (lf 1116998273120780456) (lf 138551887888456) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 14698586323) (lf 62129722662957)) (node (node (lf 810742502000967812) (lf 3506539) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691405487) (lf 122610245066907) (lf 111225898279994892218925104)) (node (node (lf 129205167055019) (lf 16643981317) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 70925010329693) (lf 141304224522429))) (node (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (node (lf 33538661720085) (lf 131953475846196) (lf 33538661720085) (lf 33538661720085)) (lf 15906480331) (lf 66528037642313)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 121510330671253) (lf 62129856929895)) (node (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548590) (lf 53332555767837) (lf 9445818464106941382832)) (node (node (lf 15906218155) (lf 1106020) (lf 15906218155) (lf 15906218155)) (lf 6912811079) (lf 141302345490641) (lf 141304358953183)))) (node (node (node (node (lf 1089541) (lf 70927023611969) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 14228267092) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 7315726437)) (node (node (lf 810733704834072708) (lf 3490073) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505339063) (lf 119859250413626) (lf 135802505339063) (lf 135802505339063)) (lf 14966989007) (lf 61030211084363)) (node (node (lf 1008911880453062800) (lf 3490135) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115557187757) (lf 139653412798566) (lf 106115557187757) (lf 106115557187757)) (lf 53332287332425) (lf 132507192058063)) (node (node (lf 128104447402149) (lf 1187845) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 8265136760400524181660) (lf 16712130791))) (node (node (node (lf 368657) (lf 141304358969569) (lf 368657) (lf 368657)) (node (lf 62126769446953) (lf 16912621692) (lf 62126769446953) (lf 62126769446953)) (lf 12175328513094859710530) (lf 128108608413863)) (node (node (lf 102815008776339) (lf 3195179) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 131954281152576) (lf 8120639529) (lf 8120639529)) (lf 101553901283135817486237712) (lf 1062978719843958954)) (node (node (lf 29139809902627) (lf 3391845) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697964) (lf 52232909840411) (lf 9372022478413690945710)) (node (node (lf 58826892337187) (lf 14630469637) (lf 58826892337187) (lf 58826892337187)) (lf 5033746499) (lf 123710025195679) (lf 141303956054201))) (node (node (node (lf 148439304618000) (lf 9482770504547611443392) (lf 148439304618000) (lf 148439304618000)) (node (lf 8855301943827363070096) (lf 138549740404776) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436448843) (lf 66528037642343)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (node (lf 33539064422427) (lf 14227898452) (lf 33539064422427) (lf 33539064422427)) (lf 14698569875) (lf 132507057873101)) (node (node (lf 56627600613411) (lf 3375473) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 999920078253867162) (lf 132507192074449)) (node (node (lf 1053944579064430763) (lf 17046683653) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681115943859833552900) (lf 106389051217826615441096736) (lf 140754468700348))) (node (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 101716973740181) (lf 12483739706) (lf 101716973740181) (lf 101716973740181)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 14966595743) (lf 3424585) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844155546) (lf 126458870415456) (lf 855787295844155546) (lf 855787295844155546)) (lf 972894631594852500) (lf 62129856897103)) (node (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371806279240076607646) (lf 123709890977997) (lf 2023603)) (node (node (lf 12684992677) (lf 16644104312) (lf 12684992677) (lf 12684992677)) (lf 113812943986883) (lf 123709890961569) (lf 140204310257855))))) (node (node (node (node (node (lf 141841429446660) (lf 1153061708313116862) (lf 141841429446660) (lf 141841429446660)) (node (lf 3288719403) (lf 12080021521) (lf 3288719403) (lf 3288719403)) (lf 1035937878814244998) (lf 8302034753247350751392)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 15033876576) (lf 103916265447573) (lf 103916265447573)) (lf 5436465227) (lf 128108608430249)) (node (node (lf 1318945) (lf 3195211) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 139653010145376) (lf 35738222026797) (lf 35738222026797)) (lf 188022797303878) (lf 61030076833839)) (node (node (lf 26940786663461) (lf 3506557) (lf 26940786663461) (lf 26940786663461)) (lf 96716463925156082222497824) (lf 121510733455517) (lf 1024121))) (node (node (node (lf 1122437) (lf 70926889525313) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 819217) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 729145) (lf 3277083) (lf 729145) (lf 729145)) (node (lf 1107986675685277862) (lf 131953878499386) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14966972615) (lf 131407546245323)) (node (node (lf 11208532131) (lf 3490139) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 136355548954736) (lf 139100906021045) (lf 139100906021045)) (lf 8120967257) (lf 131407411994831)) (node (node (lf 128104984289445) (lf 12080685108) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 6510338139) (lf 1144050661371723958))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 132503030849709) (lf 102265856147496) (lf 132503030849709) (lf 132503030849709)) (lf 129207314784459) (lf 9076870068535266394310)) (node (node (lf 981871590655615122) (lf 3244337) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184567) (lf 119860189937736) (lf 136902151184567) (lf 136902151184567)) (lf 123709085556937) (lf 62129722712141)) (node (node (lf 88253503491431971867082756) (lf 3424615) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 122610379350227) (lf 62129722499121)) (node (node (lf 102816082665643) (lf 1089636) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 1144037465621479630) (lf 1121531562716496056))) (node (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 109963242962996) (lf 12550856883) (lf 12550856883)) (lf 6241787981) (lf 57731273269289)) (node (node (lf 12684861595) (lf 3440961) (lf 12684861595) (lf 12684861595)) (node (lf 105016045559979) (lf 138552693194836) (lf 105016045559979) (lf 105016045559979)) (lf 119311307530389) (lf 139104396091565)) (node (node (lf 96218610196643) (lf 3506545) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 53332555817045) (lf 141303419314385)) (node (node (lf 4094009387) (lf 1491079) (lf 4094009387) (lf 4094009387)) (lf 954873085387358340) (lf 123710025212121) (lf 1720445434923434078)))) (node (node (node (node (lf 1204359) (lf 70927023841377) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 12482723857) (lf 3154468903) (lf 3154468903)) (lf 44535120453641) (lf 9445746396616225063072)) (node (node (lf 945853788618653843) (lf 3326223) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 846777897163571348) (lf 16107618416) (lf 846777897163571348) (lf 846777897163571348)) (lf 5302214727) (lf 136904835670185)) (node (node (lf 6510092321) (lf 3211601) (lf 6510092321) (lf 6510092321)) (node (lf 35738221977645) (lf 16643981412) (lf 35738221977645) (lf 35738221977645)) (lf 729173) (lf 69826438291503)) (node (node (lf 89464347826477860678582308) (lf 3408255) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268019740704) (lf 139103322218709) (lf 1024101))) (node (node (node (lf 1122439) (lf 70926620958785) (lf 1122439) (lf 1122439)) (node (lf 62125695688749) (lf 15704342545) (lf 62125695688749) (lf 62125695688749)) (lf 8560262142083443769480) (lf 1612349146650951718)) (node (node (lf 155035032059931) (lf 3227943) (lf 155035032059931) (lf 155035032059931)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 130307900137643)) (node (node (lf 12013854883) (lf 3408225) (lf 12013854883) (lf 12013854883)) (node (lf 106115557138589) (lf 139654620758136) (lf 106115557138589) (lf 106115557138589)) (lf 136903762026697) (lf 140203773452495)) (node (node (lf 8560118009301034123428) (lf 12483338298) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 69825498701903) (lf 141303956300009))) (node (node (node (lf 1679505) (lf 141304224555201) (lf 1679505) (lf 1679505)) (node (lf 132503030833321) (lf 119858042454056) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 9076870068535266164902)) (node (node (lf 1286173) (lf 3424565) (lf 1286173) (lf 1286173)) (node (lf 136901614280873) (lf 128656283091016) (lf 136901614280873) (lf 136901614280873)) (lf 8855446076609906966672) (lf 59930565189677)) (node (node (lf 99517413531813) (lf 3391851) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 121510733439131) (lf 111225344864161882050265136)) (node (node (lf 129205167038635) (lf 15704563818) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 1144036915530023070) (lf 14020102025498287898684))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 12080414772) (lf 12550824083) (lf 12550824083)) (lf 14027432139) (lf 66527500738633)) (node (node (lf 14832378013) (lf 3547567) (lf 14832378013) (lf 14832378013)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 1135037413930401964)) (node (node (lf 127005338443943) (lf 3408249) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 68725718605909) (lf 9445818464107210014896)) (node (node (lf 11879686315) (lf 14228185172) (lf 11879686315) (lf 11879686315)) (lf 4899528771) (lf 123710025179345) (lf 14093889002892771967038)))) (node (node (node (node (lf 1597587) (lf 70927023808577) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 13422362641) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485861384) (lf 15772442819)) (node (node (lf 117108525670547) (lf 3408153) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 105565599039546) (lf 105015777091763) (lf 105015777091763)) (lf 7449862223) (lf 1117020816129196200)) (node (node (lf 864779649745649808) (lf 3408215) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723839311901) (lf 131956831289446) (lf 68723839311901) (lf 68723839311901)) (lf 8120901705) (lf 132507192090831)) (node (node (lf 89464347826477860678565896) (lf 3539327) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421857) (lf 139103053717709) (lf 827445))) (node (node (node (lf 756683911430455428) (lf 141304359002337) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416605737) (lf 16643981329) (lf 35737416605737) (lf 35737416605737)) (lf 58829979639883) (lf 131407277777095)) (node (node (lf 102814874558611) (lf 3457321) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 12885721152) (lf 4362543145) (lf 4362543145)) (lf 62128917192781) (lf 1071986469458690250)) (node (node (lf 8338730055520019054755) (lf 3514795) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 1794139) (lf 8855513644349823500462)) (node (node (lf 8560118009301034107016) (lf 13422862408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 8523604047) (lf 136905775456441))) (node (node (node (lf 918828892453732484) (lf 141303419248833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8855234388183685070992) (lf 128654135607336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173263995074) (lf 66527500755045)) (node (node (lf 6241361947) (lf 3506491) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (lf 14295916739) (lf 68727060930605)) (node (node (lf 810742502202318980) (lf 3309933) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691405471) (lf 122610245001371) (lf 132507192107241)) (node (node (lf 129205167022243) (lf 16644087928) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 70925010313297) (lf 139104127525053))) (node (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 4094074917) (lf 136351522422836) (lf 4094074917) (lf 4094074917)) (lf 14027432133) (lf 66528037642281)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (lf 990910679573217476) (lf 69826572574827)) (node (node (lf 127005875298467) (lf 3506553) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751548574) (lf 68725987057741) (lf 9445818463007429755056)) (node (node (lf 11879686309) (lf 15436144742) (lf 11879686309) (lf 11879686309)) (lf 6912794691) (lf 123710025113761) (lf 141304358887647)))) (node (node (node (node (lf 73733) (lf 70926889590897) (lf 73733) (lf 73733)) (node (lf 11745452199) (lf 14630469649) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 954848892909928580) (lf 3522841) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 123157785346106) (lf 105015642841255) (lf 105015642841255)) (lf 16040730831) (lf 1630363545496281162)) (node (node (lf 1335331) (lf 3539287) (lf 1335331) (lf 1335331)) (node (lf 106115557187741) (lf 131957099724906) (lf 106115557187741) (lf 106115557187741)) (lf 6510288981) (lf 132507192058031)) (node (node (lf 101716705222823) (lf 1187973) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744825) (lf 9298167940976811344028) (lf 16712130743))) (node (node (node (lf 630801) (lf 141304358969537) (lf 630801) (lf 630801)) (node (lf 91880723694654925561987088) (lf 17046683665) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410416455883) (lf 131407143526599)) (node (node (lf 120407194820755) (lf 3457325) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288719541) (lf 136352327729216) (lf 106115288719541) (lf 106115288719541)) (lf 114912858317001) (lf 1071985919098699946)) (node (node (lf 55528088969251) (lf 3424613) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697948) (lf 1558297154291458122) (lf 1974385)) (node (node (lf 58827831877675) (lf 14630821978) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 140202833862863) (lf 136904835801273))) (node (node (node (lf 1302673) (lf 9482761497348356702400) (lf 1302673) (lf 1302673)) (node (lf 12282405043) (lf 139649252048936) (lf 12282405043) (lf 12282405043)) (lf 5167996997) (lf 62129454243913)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (node (lf 1414164371881812010) (lf 126458065109076) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 981901281160872082) (lf 132507057873069)) (node (node (lf 56628003282983) (lf 3408241) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 999920078253801626) (lf 132507192074417)) (node (node (lf 1053944578930204834) (lf 17046741118) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111478853827) (lf 106390194929471084095537184) (lf 139104060407996))) (node (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 103915996995749) (lf 12886392896) (lf 103915996995749) (lf 103915996995749)) (lf 15906480325) (lf 132506789404873)) (node (node (lf 12819095707) (lf 3457353) (lf 12819095707) (lf 12819095707)) (node (lf 846779546229620890) (lf 128657893703776) (lf 846779546229620890) (lf 846779546229620890)) (lf 990909030104334484) (lf 62129856897071)) (node (node (lf 8486322021408760414342) (lf 3375485) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1581121) (lf 139103322218715) (lf 1859795)) (node (node (lf 15906218149) (lf 16912539772) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 141302345441489) (lf 140203773386943))))) (node (node (node (node (node (lf 1204357) (lf 1148553160883421374) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 1035941177416278150) (lf 9445746397716005191840)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1491044) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 4362346525) (lf 3293515) (lf 4362346525) (lf 4362346525)) (node (lf 35738222026781) (lf 15435874404) (lf 35738222026781) (lf 35738222026781)) (lf 1777753) (lf 69826438324303)) (node (node (lf 26940786663433) (lf 3539325) (lf 26940786663433) (lf 26940786663433)) (lf 96718788228421268288241712) (lf 139103053766861) (lf 991333))) (node (node (node (lf 1220741) (lf 70926889394241) (lf 1220741) (lf 1220741)) (node (lf 16040583343) (lf 1187940) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 1612349146718330950)) (node (node (lf 10330573028833030733832) (lf 3359011) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1107989974287311014) (lf 136351925076026) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16040714439) (lf 131407546245291)) (node (node (lf 11476967587) (lf 3539291) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 138554572243056) (lf 139100906021037) (lf 139100906021037)) (lf 8120901705) (lf 131407411994799)) (node (node (lf 128105521160357) (lf 1490949) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728441) (lf 69825498701915) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 141304224751809) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 106114751783081) (lf 105564391079976) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 9076870068535266394278)) (node (node (lf 981886983952629915) (lf 3309873) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136901614297257) (lf 123158724870216) (lf 136901614297257) (lf 136901614297257)) (lf 132505178579145) (lf 62129722712109)) (node (node (lf 95119098552483) (lf 3457383) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 122610379350219) (lf 62129454063665)) (node (node (lf 129204361732267) (lf 15435874309) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 1008928926708908190) (lf 1153058409375531192))) (node (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 116560312827956) (lf 12282388643) (lf 12282388643)) (lf 7315529805) (lf 66528037642341)) (node (node (lf 14832345243) (lf 3473729) (lf 14832345243) (lf 14832345243)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (lf 121510330785989) (lf 1135039063399416012)) (node (node (lf 100616656707747) (lf 3539313) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 53332555817037) (lf 141303419314353)) (node (node (lf 7315267629) (lf 12483354682) (lf 7315267629) (lf 7315267629)) (lf 954875284410613892) (lf 123710025212113) (lf 1720445434923434046)))) (node (node (node (node (lf 1335431) (lf 70927023841345) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 12483436602) (lf 7449468967) (lf 7449468967)) (lf 99135754527527676485877828) (lf 15772475619)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 16644489336) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731147) (lf 1117024664621465800)) (node (node (lf 106113677910173) (lf 3342673) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977629) (lf 16912449636) (lf 35738221977629) (lf 35738221977629)) (lf 6510288969) (lf 110621361574202983892762670)) (node (node (lf 89464347790445215167578120) (lf 3441023) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96718788228420168508112928) (lf 123709890928797) (lf 1024085))) (node (node (node (lf 1368199) (lf 70926084087873) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 15704662122) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443753096) (lf 131407277777123)) (node (node (lf 155037179543579) (lf 3309863) (lf 155037179543579) (lf 155037179543579)) (node (lf 4362543157) (lf 116561118134336) (lf 4362543157) (lf 4362543157)) (lf 53331750412361) (lf 131407411962059)) (node (node (lf 15235080355) (lf 3440993) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472885) (lf 139654889193596) (lf 139101174472885) (lf 139101174472885)) (lf 136904298930377) (lf 140203773452463)) (node (node (lf 8560081976655523119240) (lf 12885426181) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 6376087631) (lf 141303956299993))) (node (node (node (lf 1417373) (lf 141303956250849) (lf 1417373) (lf 1417373)) (node (lf 132504104607917) (lf 123156577386536) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 9076870067985174806694)) (node (node (lf 2214830107) (lf 3359035) (lf 2214830107) (lf 2214830107)) (node (lf 136902151184553) (lf 131954818023496) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906933904) (lf 68727060930661)) (node (node (lf 774711505958748292) (lf 3441003) (lf 774711505958748292) (lf 774711505958748292)) (lf 1432179870104240174) (lf 121510733373595) (lf 111225898279995991998988336)) (node (node (lf 102816082649251) (lf 16107044869) (lf 102816082649251) (lf 102816082649251)) (lf 8338874188302428700867) (lf 1843297) (lf 141304224653533))) (node (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6863008549520194945170) (lf 126455917625396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 13758980293) (lf 66527500738601)) (node (node (lf 12684861589) (lf 3178821) (lf 12684861589) (lf 12684861589)) (node (lf 105015911276715) (lf 128657491050586) (lf 105015911276715) (lf 105015911276715)) (lf 121510599237781) (lf 1135039063399170220)) (node (node (lf 127005875314855) (lf 3424633) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 53332555767885) (lf 8892402629997261095088)) (node (node (lf 11611234469) (lf 14630838362) (lf 11611234469) (lf 11611234469)) (lf 5302198343) (lf 141302345490649) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 70927023743073) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 13422960712) (lf 11879702695) (lf 11879702695)) (lf 119310502125765) (lf 15772442787)) (node (node (lf 117110136283283) (lf 3424537) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (lf 14027448523) (lf 1117024664621220008)) (node (node (lf 1008894837821505680) (lf 3424599) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 95509714816837451367415836) (lf 136354877866086) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 729161) (lf 132507192090799)) (node (node (lf 97318121824421) (lf 1105925) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 139103053717661) (lf 696373))) (node (node (node (lf 900799099506311300) (lf 141304359002305) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695672361) (lf 16644186232) (lf 62125695672361) (lf 62125695672361)) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 3506473) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023593) (lf 126456722931776) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192777) (lf 1071986469458690218)) (node (node (lf 1351717) (lf 3539297) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 52233044189259) (lf 9372026984762365821102)) (node (node (lf 1400875) (lf 14227767301) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 123710025195727) (lf 141303956185305))) (node (node (node (lf 385041) (lf 9482770506747171569856) (lf 385041) (lf 385041)) (node (lf 8855301943827497320592) (lf 131952670539816) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1053962173398212802) (lf 57731273498697)) (node (node (lf 4093911069) (lf 3522875) (lf 4093911069) (lf 4093911069)) (node (lf 34638710399019) (lf 119860995244116) (lf 34638710399019) (lf 34638710399019)) (lf 14295916691) (lf 110016824868412175078228012)) (node (node (lf 1368103) (lf 3211631) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 120410684874907) (lf 141303419363565)) (node (node (lf 837765199746654370) (lf 16912449541) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 53332555735073) (lf 140754468831452))) (node (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (node (lf 11363464596172608667668) (lf 138550545711156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 62129453998121)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 139652607492186) (lf 855787295844221098) (lf 855787295844221098)) (lf 8117540287063797563540) (lf 62129856929839)) (node (node (lf 127005875364007) (lf 3539321) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751483038) (lf 68725987057693) (lf 2023651)) (node (node (lf 12685025453) (lf 15704580202) (lf 12685025453) (lf 12685025453)) (lf 6912860231) (lf 123709890961617) (lf 141304358887615)))) (node (node (node (node (lf 172037) (lf 70926889590881) (lf 172037) (lf 172037)) (node (lf 12819226795) (lf 14630920282) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 6778560549)) (node (node (lf 954862087519248516) (lf 3162395) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 855785096552530086) (lf 12483067962) (lf 855785096552530086) (lf 855785096552530086)) (lf 13893198023) (lf 1630363545496281130)) (node (node (lf 2617548835) (lf 3359067) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472891) (lf 136355146301546) (lf 139101174472891) (lf 139101174472891)) (lf 8120901717) (lf 140203907735759)) (node (node (lf 128104984289447) (lf 11274616837) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744817) (lf 9298167940976811278492) (lf 17114783975))) (node (node (node (lf 237573) (lf 141304358904001) (lf 237573) (lf 237573)) (node (lf 91882494582086001678942224) (lf 17046839422) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206509478091) (lf 131407143526567)) (node (node (lf 120409073901723) (lf 3522863) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107974313) (lf 138551351017536) (lf 101717107974313) (lf 101717107974313)) (lf 132505178595533) (lf 1941613)) (node (node (lf 29140078370853) (lf 3506533) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 1558297154291458074) (lf 62129856913489)) (node (node (lf 58827831894059) (lf 15033171973) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 140202833862815) (lf 1153058410315186392))) (node (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 12550840499) (lf 12215287860) (lf 12550840499) (lf 12550840499)) (lf 6241755211) (lf 62129454243881)) (node (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (node (lf 1414164371881811994) (lf 128657088397396) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1744981) (lf 139104127639757)) (node (node (lf 56628003266595) (lf 3441009) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117039) (lf 990912328639266970) (lf 141303419347177)) (node (node (lf 1053944579064422562) (lf 1187975) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747289283) (lf 106390194929471084095471648) (lf 1153060608667254972))) (node (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 103915996995733) (lf 13423263816) (lf 103915996995733) (lf 103915996995733)) (lf 15906611405) (lf 132506789404841)) (node (node (lf 14966579355) (lf 3490121) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 131956428636256) (lf 855786745484361882) (lf 855786745484361882)) (lf 990910679573102740) (lf 69826572574799)) (node (node (lf 8486322024707362447494) (lf 3391869) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356260913) (lf 123709890977949) (lf 1859763)) (node (node (lf 15906349229) (lf 17046757502) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 123709622460577) (lf 1153061708850118878))))) (node (node (node (node (node (lf 1335429) (lf 2105473) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 1490961) (lf 4228259887) (lf 4228259887)) (lf 1035941177349128326) (lf 9445746397716005126304)) (node (node (lf 12013756563) (lf 3244303) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 15436529766) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 6509830173) (lf 3342667) (lf 6509830173) (lf 6509830173)) (node (lf 68723839311931) (lf 15704342628) (lf 68723839311931) (lf 68723839311931)) (lf 6510288981) (lf 69826438324271)) (node (node (lf 57728185999399) (lf 3359103) (lf 57728185999399) (lf 57728185999399)) (lf 96718788228421268288241696) (lf 139103053766813) (lf 991317))) (node (node (node (lf 1351813) (lf 70926621089889) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 15435874321) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560226109437932765320) (lf 1612349146718330918)) (node (node (lf 1269787) (lf 3522851) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161190) (lf 138550948364346) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16040845519) (lf 130307900334283)) (node (node (lf 15235063971) (lf 3318163) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021021) (lf 139654083887216) (lf 139100906021021) (lf 139100906021021)) (lf 123709622493385) (lf 140203773485263)) (node (node (lf 128105521225897) (lf 1491077) (lf 128105521225897) (lf 128105521225897)) (lf 141300197695649) (lf 6510338127) (lf 8121032793))) (node (node (node (lf 1286289) (lf 141304224686305) (lf 1286289) (lf 1286289)) (node (lf 132504104607919) (lf 109962437656616) (lf 132504104607919) (lf 132504104607919)) (lf 129206509461699) (lf 8781695141208057757862)) (node (node (lf 981886983818403986) (lf 3375413) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288703145) (lf 13422592072) (lf 106115288703145) (lf 106115288703145)) (lf 8265082710607389065360) (lf 68726792478821)) (node (node (lf 99517145063587) (lf 3506535) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 122610379350171) (lf 111225898279995991999184976)) (node (node (lf 102815948431523) (lf 15436128358) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 1144037465621479582) (lf 2072701))) (node (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 119858847760436) (lf 12282388627) (lf 12282388627)) (lf 6241755205) (lf 62129454227529)) (node (node (lf 10805813397) (lf 3506497) (lf 10805813397) (lf 10805813397)) (node (lf 103916399648939) (lf 123159932829786) (lf 103916399648939) (lf 103916399648939)) (lf 121510330785941) (lf 1135039063399415980)) (node (node (lf 127004935774371) (lf 3252619) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 68725987057755) (lf 132506789224625)) (node (node (lf 7315365933) (lf 12886007872) (lf 7315365933) (lf 7315365933)) (lf 954875284611965060) (lf 141302345490653) (lf 1720445434923302974)))) (node (node (node (node (lf 1597575) (lf 70927023808625) (lf 1597575) (lf 1597575)) (node (lf 7449600047) (lf 12885426193) (lf 7449600047) (lf 7449600047)) (lf 99135754527523827993837576) (lf 15504007363)) (node (node (lf 10182981059645553156100) (lf 3277077) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 846776247694688404) (lf 16912924796) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989319) (lf 1117024664621465768)) (node (node (lf 123705863954589) (lf 3391829) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311925) (lf 17046683748) (lf 68723839311925) (lf 68723839311925)) (lf 8120967257) (lf 132507192090855)) (node (node (lf 89464347826474012186542088) (lf 3473791) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421881) (lf 139103322218701) (lf 1024053))) (node (node (node (lf 1630343) (lf 141304359002361) (lf 1630343) (lf 1630343)) (node (lf 62125695688745) (lf 16107044881) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 128108608643239)) (node (node (lf 102815008792731) (lf 3375401) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 119859653066816) (lf 3825639465) (lf 3825639465)) (lf 62128917192783) (lf 131407411962027)) (node (node (lf 12013887651) (lf 3473761) (lf 12013887651) (lf 12013887651)) (lf 139101174472877) (lf 123159866671304) (lf 9372026984762366017742)) (node (node (lf 8560118005452542083208) (lf 12885991488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 8523604059) (lf 141303956299961))) (node (node (node (lf 1679517) (lf 141303956250817) (lf 1679517) (lf 1679517)) (node (lf 132504104607913) (lf 11275108392) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 1946378261) (lf 3391803) (lf 1946378261) (lf 1946378261)) (node (lf 864792845495992488) (lf 136352864600136) (lf 864792845495992488) (lf 864792845495992488)) (lf 8855446076609772716176) (lf 62129722662989)) (node (node (lf 810740302977712260) (lf 3457387) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115691405495) (lf 122610245066955) (lf 111225898279995991730552880)) (node (node (lf 129204361715875) (lf 16107217008) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 53332690051161) (lf 141304224653501))) (node (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 128654940913716) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 57731139051561)) (node (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (lf 119311307415701) (lf 1957999)) (node (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (lf 7084410014100092207262) (lf 68725987057749) (lf 9445818464107209818288)) (node (node (lf 12684992683) (lf 15033491552) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 123710025179297) (lf 141304358953199)))) (node (node (node (node (lf 873787397950718084) (lf 70927023743041) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819243183) (lf 14227767313) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 1053968771877191842)) (node (node (lf 117110136348821) (lf 3473689) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (lf 14027448519) (lf 1925227)) (node (node (lf 1008911880453079184) (lf 3473751) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557187765) (lf 138553901154406) (lf 106115557187765) (lf 106115557187765)) (lf 991321) (lf 140203907735783)) (node (node (lf 101716168335525) (lf 139269) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 9298167940976811344076) (lf 17114800375))) (node (node (node (lf 237585) (lf 141304358969585) (lf 237585) (lf 237585)) (node (lf 62126769446957) (lf 16912449553) (lf 62126769446957) (lf 62126769446957)) (lf 12175256455500821782594) (lf 135805324288167)) (node (node (lf 120409073885339) (lf 3522857) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 128655746220096) (lf 8120705081) (lf 8120705081)) (lf 101553310987325458780586000) (lf 1071986469458493610)) (node (node (lf 24741763391523) (lf 3375461) (lf 24741763391523) (lf 24741763391523)) (lf 7084401006900703232156) (lf 51133398212635) (lf 9372026984762097385646)) (node (node (lf 32438613270563) (lf 14228168788) (lf 32438613270563) (lf 32438613270563)) (lf 5033730115) (lf 140202833862875) (lf 141303956185273))) (node (node (node (lf 647185) (lf 9482770506746634698944) (lf 647185) (lf 647185)) (node (lf 8855301943827497287824) (lf 136350717116456) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1679437) (lf 57731273498665)) (node (node (lf 6241394717) (lf 3178813) (lf 6241394717) (lf 6241394717)) (node (lf 34638710399003) (lf 123159530176596) (lf 34638710399003) (lf 34638710399003)) (lf 14698569923) (lf 139104396091627)) (node (node (lf 25841275035683) (lf 3285391) (lf 25841275035683) (lf 25841275035683)) (lf 106115691372719) (lf 999920078253867210) (lf 141303419363561)) (node (node (lf 1053937981860438178) (lf 16912523388) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 106390194929471084095537232) (lf 140754468831420))) (node (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 101716973740197) (lf 139650057355316) (lf 101716973740197) (lf 101716973740197)) (lf 15906513101) (lf 66527500509225)) (node (node (lf 12819112095) (lf 3375433) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221082) (lf 15033204832) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573217428) (lf 69826572574823)) (node (node (lf 6715398561535624495238) (lf 3187075) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588483047582) (lf 123709890978005) (lf 2023635)) (node (node (lf 15906250925) (lf 16107233392) (lf 15906250925) (lf 15906250925)) (lf 12027736546106405347394) (lf 141302345474265) (lf 141304358756543)))) (node (node (node (node (lf 303109) (lf 70926889590849) (lf 303109) (lf 303109)) (node (lf 16040452267) (lf 15033171985) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 13134568226422339960868)) (node (node (lf 466977) (lf 3195163) (lf 466977) (lf 466977)) (node (lf 9076653869361651925158) (lf 126456320278586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966972619) (lf 1630363545428901930)) (node (node (lf 2886000675) (lf 3391835) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665325) (lf 138554169589866) (lf 103916399665325) (lf 103916399665325)) (lf 66526963769417) (lf 140203907735727)) (node (node (lf 101716168335497) (lf 11275378728) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744801) (lf 9298167940976408625308) (lf 17114783927))) (node (node (node (lf 368645) (lf 141304358772929) (lf 368645) (lf 368645)) (node (lf 97318524526761) (lf 98967321215016) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 127008828350631)) (node (node (lf 120409073868947) (lf 3178801) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 139650862661696) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573321) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 3359079) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 12765570287955624935450) (lf 62129856716849)) (node (node (lf 58827831861283) (lf 15033475168) (lf 58827831861283) (lf 58827831861283)) (lf 14161584323) (lf 140202699612367) (lf 1153058410315186360))) (node (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 12148170915) (lf 102266661453876) (lf 12148170915) (lf 12148170915)) (lf 7315497035) (lf 66527500755017)) (node (node (lf 10805813403) (lf 3375425) (lf 10805813403) (lf 10805813403)) (node (lf 1414164371814563866) (lf 131955623329876) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12544200349672429617172) (lf 139104127639725)) (node (node (lf 1324083581899038754) (lf 3457393) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200686117023) (lf 999919527894007962) (lf 132507057856721)) (node (node (lf 1417261) (lf 11275395112) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 106390194929471083827036192) (lf 2089087))) (node (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 99517816152213) (lf 14228570196) (lf 99517816152213) (lf 99517816152213)) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 14966841503) (lf 3539273) (lf 14966841503) (lf 14966841503)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (lf 778329) (lf 69826572574767)) (node (node (lf 8486322024707295297670) (lf 3416479) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356162593) (lf 121510733455565) (lf 1728691)) (node (node (lf 8707709976289488486564) (lf 11274616849) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 141302345441441) (lf 1153061708850118846))))))
set_option maxRecDepth 524288 in
private def p2195390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c3df864f18ae267462c89c50cfe19e40b989b1139a2ec440a8809137a275460b832d0bf20a2460dc7dd03f605325d8c021003e006c3f38c1b0a022ec40c64c59933a05544ca801f003600643108ba302f223f4008812310e20a2414688b5065a0cac0c689d50136306c40585291379315e327815502da1a2c4e28bfd93622fde1f8862897bf0aa43cd88f70e862684157899d17be1efa3a1c93711ee22bc3cd8021003e006c12d8b9517e6301c0aa83570f7e193c5ef899d031a2e8c4e2867f0cf226c44e089cd08261d0c30f4ba3932a008400d80190c4205e4008812305120a34195809b0a562e8a5efc64f0042006c5f4868b174627125e3c2a90f36008400d82ad056626844ce8b9502da1efc4e2864f0d161a1c4d889cd07e2205c37b840f176f2f1c3f2403f807e235e4d6884517f900fe4038c1f055a0acc4d0899d172a2fcc0b689c5007e1f9c5ef85a9137900fe0b689c502aa26841bd8807130e263443a886d11be24a44a1803f11ae0e245db89d5108621044de89cd0b521bdc2ef87450c4d2ede0b689c502aa1e6c5db8bf7178a3156294878d13692ede3e3898d10da24544c388751252201c3ef89bd10ae16a434385db178a15bc4da852b18a626c246bc30713aa21044e089cd113b1bdc3288626807f26344368915130e21d449488df100e010401e8997135202ac5db889d113e120442f886311ae24244428059007e0e2411889cd109a26f42d485df0972314e1f88502807f00fc01e8bfb0629307e00d801d014a225c43788b311f6224443a8987112a21b44718c1f18a32fd45cd4c4f869e3022626c16d0c892fd63cd8021003e006c5ca82bf02aa1efc3278bf9031e2fd44d84c4b84c60d9417b4c1f900e307c4d68851107626f44ec8c258b521f9a60fc807014e0e1c1c58c1b13b220bc4ea8c1f060e0d944d44c1b807a265c3f387e50b6616bc1048c1a89ff269428285170a22145427f80a313a226f44d8879b1892210c61289d517e30d0c5f98bf098931e6c6038b9a984b201c4288843109a20e44d689d5139a27643f3898710ea237c1c3838b061e08e461289a0988f1cac3fe4c458fc6310e5df89289193007c00e801b014a09d44648892988308840364c3f90da24b261ec5670bb530ee33c87bc987305545ca448989121f8a5fcc01f0036193c3458bf8986f0b243e048c992fe232249cc97f127130d63718052913324cc44c4c338d0a1ef2618c7010c5530be2c48c2d87be13ca615c86d12d930a64bb889c984f25b44b788e2984b2674611c68b178930863f384930fc9307e17f830f060e26844d48c1d84ba0bda60dc059015a2214602c979113d2e866028ba09833098c18e82f6974326b44d28103174227445fe8b9b182f1e6c16188450f7e0064196825b172a0a241d98123033207cc0a64c158f1e2752609c44b0ab9304619687d8981f140c24887e2981b0b140c4899c98170c8c17b4c0984c60a82602c10b137a26945d089d117fe3012603c2bf0f8130165cd8c038f360afc3e08529180326d43c889c097ff210c5fec9d517f71e2c4e04bf9831e26725fbc64f107227640b6868b138a26c45ef83f1131e2d9c3144bf5881e26741f8816d13892fce3cd825b057e0a825f8c78f13412fbe43788b297db11242af4beb87ba13ca5f4c681059a1efa5f3c807109e1f8c37e89cc97cb1c5c3ff4be38b261f524bec97f12f92f8642887bc918f2efc4634bdf900e21343f286f713992f7616487be97b716943f34bd984b60aec1504bd78dde19125e9c4d117a52f562ca852e97a715dc2ac4bd1859a093c0d84bcf865e014a5e6c25b17970af41514bc9908a1f025e3cbbf11ed2f1616587c29787203c37b87a90fca2f064b48bbf9312261a5dec26704ca005a000c997000201640b088871157259c4554bbb908a2ee616187be919b21d44664bb7933226541b1836100d92ed612d82bb05452ece41a87d49763103c5d7cbab11692eb62078bab90e223f25d4cba113a12e9e48a896f13192e96164884f0f7d23ce4b388f2974726c41f8840e97431e144e04b9f8e021f925cec8470fa916b62d683f50a052e6e4d0879313812e662b0853a972f0cb41d94b9584b61e6c15f82a2972720d45c8c32d0fad2e3e4c4893e971b03c42ce846f08fa1ae25b8c46f16e12e2e480897711d92df62528b7c97131cb4252806c970f074c35d4b858d7e1a725c1c1670d0219225c0c7990f012dfe363869a929326244a44b7d844a01b25bdc797106e1ff25bcc611002d2dde23881f100a52dd63788af896e711c42ae4b7188e21f525b7c77f05d215625b6c1c305f12dae35f8af696d31c7441887fc96cf25844a24b3d967a000a5b2c0f105ed2d8e05f855896c30fa42544b5f8f3a2d76306878096b71dd4359486190c2000a5acc58500a52d5e1938b4696ab09a4135801696a71ad435d81fd08e2014a5a8c88510f301144318878969f1bc4313485d90be21740014b4d8c26112c35c4b4b8006011442e897710ed2d2649f8624968f1b7c36e8052968b11242df85569687097418b82f6966f1df43bc8b3696830fe459fc44507992cf602c886112f2221259dc88500b12ce61e083bd0d652cde0b68648966b145c3d445138a1e144c5624b3396662c2c58a865116452cce5998b050cb22c22599c6530cca2c4a598c50f15ed2cbe3c2878715b1) (q (ReplayFast.packedGroup 6 0xa3412d8a0898f320bc3ea4c75857e28220d6c13500fa01e463a8a290f0a28d434081ac98ef04245a8cb5100b1317e375876c835b317c0d64c75945a31d451886f10ca204d4282807d00f21e143c987910c3a28d45028a19059614ac29481a9142a28840aa83f1096a189c01e840c96930fc425a874712b226245a44c75826a31ce03e80790f0a1e4c51a8a050d0e0b2c0d94c718216177a431c301070d2186431886098df0b145044c6d86ca0a9a635c5a90fc531a61a182a690ef21dc0224c6798c61ffa632c5a10c0d318e1ad8a0898c306c462fc16d14113176504835b0761316e0dd81bf0a7a14ec054843508622d2a3f4c817068e1fa2480c97712010cee1de846d07c90ce619d804d0671315e268855897c7212462a8bcf0dc22f8a62ac7d90fae16545d04c5182da06c25e7c331179d31260b88648987b1c6c60dc1710c89305e5b8844c981b1ff4400835f16f9300e23c83e497e32fc46018a470cd22b1a601c6750cce293a600c71b0ee12ffe569866f161d2fc65f88b0897fb28c440a8a3c97f72fd437186e116b2014c5fcc3310fb12fd63ea87d7065e2d625f8cacd0cde29525f3cbdf159219bc5284bdf8caa195c5234b598b0e2d625dbc35b10012eb6196828a97530ff43214ba384b60a825cdc67b0c8926b612481b2932b258447d49118b46176a487c155054521d643a89110a0523f63888b7a91af1af43a6489f90ea261c61248938b523094445cba70a0522164b7891490db2624488486b8472064a000c001175121a6371874386661f5a280c3f10c4912262438488814313c4147401b84ba0c5c144401980b221a444540019736269400082a90142027c00d879b113e26b45ef887506fa261c49f801917e62e5412d835b13b2316c28089bd0e8627541968c17051217e40918c1a8e87269400082a90142027c00d889f135a2f7c43a837d130e140462a89bc8a032fcc1ad89d906b20d0c12d89990b9a309440589d5065a305c14580e702290df63cd87c08037006c1be44df896a177a00dc01b100e2fcc5ca834309be26b442888451076213c4de89d513b227342d48c25130e21d449485df0bb612d42b789b10a5626d226fc2b3133a05b44e2886d0686201c5fd89d5108220bc4e689d9176e26c42958c008037006c1bec9a1055a2eb44d6401b8f360aa43e1864f100e2654010801b17e62e5412d834304420df44ce82b3135a214441d884f072a26f44ec89cd05123094091898702f221d433f88f717f90df6327879b0042006c6118681136222144e2403d927e262447b40019736269401e80a10002235c1be89ad05861e6c3df864f0036007426f80a50206007c5ec8b9504b61d0c1a1835b06ae055443a89d9182e24fc62d89d5133a063c45a887111fa2e8c4e286790cfe27344d888090a01137e44b886f116623ec628437d86fa042c4de8529136a300c3ca89a086fb008400e801b014a2244449889710ea21ac437891d121e22cc47d8bf5134223241be82ff13aa1f642b084df136a14a42c089bd1372168c29e45018042006c45788b510ea21c44c388fd0fce140420748d798922692000c00110db2ffc4de437d861e2322000c9a500021ee41be810b11ad0df6403801d003602944488875130e0df44d68845107627544ec8bf118490df600d801d014a225443688e3112221d44c3879b06fa2fcc15089a104c6232418089a886fb201c1a18387184a2764417836513aa0c1c4d44001934a1e6c000810b135a211441d82c313aa27642d4878f13421f0c327883b13b20b0c403879b003e006c5ec8b9504b60d0c1ca81550fce0a244c3819910ea2674457818e8003006c00e80a5112e21bc459889510da24b44488875130e201c4d2879b06fa26b441d884f058627644e687c3189e16a44d487e70bbe1f8c5f3834b096a1bdc0008bf913610df600d801d014a225c43788b3112a21b449688e3112221d44c38807134a1e6c00f8c3d13422324187830113aa26a4420882f04c627344ec85a90fce177c3f1834306920df425786f7054200046064c3d8f36007c00d8bf3172a096c15f834302aa1f0c1c3864f05fe063c1448199133930d605f855e983f0d0c5f94bb78042006c25a865b0dee2edc2094c158e121f8a5fec9b1096a104a27fc2bf0f85028605084fe978f02fc17e48b790e622da458c96f11612ec62d487ea807b00f45d44ba18dc230d24cbc79f06b62f6201ecba109fe26943cd803d06862fcc4d08997135a0b0c62782a513522eb416b87bf11920abc5ef899d10ea24fc62b4bad908a30524cbc343014e0ab446482ff05ae26a401fc26305ed00f64d2879b174213fc60f82a9007e276401e889f135a0d6c5ef8bf3054a21d44d0893f055e1efc62b899c913f0aa43cd802100360ab415989a1133a2e540b687bf138a193c34589b1110b315c1f88bad128d00f660f879b13322654403883b105e20dc41c89ad13aa27344de82ad056626844ce8b9517e605540b6816906da0d944e2806d13521204183803d10ea24fc62b8bc5110a1e344da852b17f9221632889c0807b00f44cb88df12520e241188059110a218c44f80ad0b4630f201fcba1134a13fc60f82a90f3600fc5e389ad17be21d449f898717622684157899d18b71efc5f4864f0d161a1c4e289b1139a0fc462cc6f70c492ec63cd801904b62e545f98c0702aa) (ReplayFast.packedGroup 6 0x28c43e8880704f615844988b5d131a262c4c3896f12fe262448a891f11be14f4053803f19aa285469583e90a22140a695c80700fe01e4215868b140208e4693c10b071533562868cd496bb28742d28c250fc60d1c01f8a09141a33143cd826316b924c62d289309a4b348c2c58a21143a20bc51e85a5108a28444208a310fa2201c13d85611a4e349450a850d096a175c498c92b126225fc499891f132214f461280a7007d349603f807908561a2c6924d27944a0fa46938a290ca21bdc62c8d2999a61f8a693c2a90f321f0c3408d2585662802691ca391a431e2c5124d1f8dde1aca292c5250f51347628b85029a371bdc518403f86860d1c01f4d198de633e465d4d1792c2257a68ac3f1096a1032677ccef19fe140a689c989125233622ecc3470fc909ee13d85d9146a33962948cce99bf1bdc1f88cab91161f8a5cbc07d00f60b245cb49458022005426d45d98bb209ea443c88700b117663c187871472162c50c427b943a011c02585990b3a32ac13d44e18f3a1ff213dca2109c214142e585611a1a28d42958a150b4609ec2ec89450f32337a4a2c841147a141403f807d14520fc428189171232258449989451322344c672876f0dae32dc5164d13908228f403f807d00f6017402f86ef0e721f8c3f686d710320d0c3b98a111a1f1eec1d84cdf908219e43df8cdd944a2824637c2bf16ab1e4c50245d9947a168c02e8049133627745188bfd096a175c496892b126225bc4bf8933122a247c4c885030a761f8c65d8a0907e210bc3778a2d0f3628a43068cdf0f021aec5aa8cdc84f714ac50a8505105e1e5c3fe88010dde343c5188c6f0bb209ec5148d1187e23416281891718f725844a2862484f71e5c41787bf0092012c390862d144a1ba43c087d70f26281413d8c7a8bb31764431cd0514211766154852b142a12d41a18505021620b42ec8931141224cc1b282bf11ce28344318a0498df14ac50a864f0cea31bc3df4d0f8dde1c5c51483f10a06245c4b089450c4a19545124d0d8f0a2892683cc430bb525b6085882b0bb625b43d44c61857231845004d01906a2eda67ec93312612d3600980bf19410bce3bf844b169a0bcc2af45cb8b96340451a8a091a1a33f43fb8bf299fb2824686825b1a0228d415f8d070b961e5c6678cfd00be017402d8049008e301c29484ed09c21714145828d0a8e0cf43c083650ffe049c17e86af03ad34365028cfd0f1e28e2685c51119b1342667f85da9a0f172c6808a351a0b2824681c83b00fa01ec1ad82c30761340667e8783147133fe436892899fb333c02f805b0b02162c2e245cb999e017c02d85c90aee172a67dc6f70fc533e63a38cf7930e33d64c4895899e71cdc3594b5d99761bdc5168b5d145133c6378862499df209c25a851f0bad33b6053853c90e321c44984ceb8dde1ffa674c095051d339e61f8780807f283401f8a0899cb01fc03e87710f9a1db2671c07f00fa2104670c6790ee1337e02e8049002a184c35d878104c6075266ec26503a9336e28d8cd98216176a66bc51919ab12d42eb4cd3931a250e4b7894299a318343594871990e21c44b14ccf943233363c88a2498bb20d403e807b18b930fe00880130c2d2de64ee899b0c1e2de24b6cc3f12d9332e0a08274999308e40c84cc7940a2824603c79b180d331602d8047198702240614cc180fe01f438886d70edd32fe11c8748997b01f403c82c518a132ee37987e2997313640604caf8b02155a654c2c50545328e17f87da90df21bc64a488385961efa42fc85f11060162630c07d00f20aa4630486f90de328c3c28791146a286441784ed0fb1328e4378ca3195232bc65587d8996f193c33c8c99145132d60b98b94996705cc3264cb182e61922655c04b008e32aa657c86f194632a402f805b0096011c4cd87d909da026c00980850102113c2e4855e995b15ec3ec4ca991d231d2652c10b09bd328e437804b0092011c6528ca919461ba43ed8cab89da1662654c04b009217dc6544ca590de012c0248ca50af632a64238ca78dd21f6a652c807145a28f4437850500be01740258049008e266c5108785146a21044228a310dd2284437987db02161584276809d01360044009808504c202040eb844f05f6157c50685a10bb6310c3f44ca3908231d2650c44f0abd2f6e1a38bda993f20c43eb486f90de31d264ec8310fa931ce30b878090df21bc51088e98a5222ce3c88a1890df325404687930f22281450c828705060cb4276886f1421225e4c9838710e721cc474486f82161e4450c852b142a1e4c50281ad0a0a225c4378a00912f01f403c804b009206cc63987b50dd21f52437c66f00620acc052889710de22cc0c78155172a282264dcb95140932661f88c978e02189264ac78b1471324e085803105660292637cc6f140132463798c6a991f12d44108750991b0afc12d8288991728844168c89896a1d1a643c82d096a1d42642c07d00f20b140d94c838e02189a640c2b90f51187630e840e87a30f441f5840e98fb16842ab41ad835a31d63c28a3491f7158430ec3cf09f506b60d68a010282281409a861d18ea14143c88a190a5614a450a8a210cde00c43c58a3918f602342768c7d05120cb450882b30216029444b886f11f6103c20983f1096a28a45188c7f8f3219e442087be98fb012c024827d0fb61f6442086e898f7))) (q (q (ReplayFast.packedGroup 6 0x26cc37649db8ca229424ebc5450b0626cc02949cf812a272e146828b138f07e40a649bf89a2112c221854507c213ca4ddc52b0cfe1f0a4dbc44b079926ce35981f10d7526be08582b3071926ae2ee895f0ea1196632c8bc29347202c635499f8ca2316200bc9cf002d25fe4db897e92f326bc4bc4977934e25da4b3c9d712cd25864df896092af274c4ab493393b624ca493c9cb124d248e4d98922923f268c48f491d938e247248cc9c3123124164cf8904920726ac48148eb937623aa4cdc7a11a8d26261a78c1891bb1e645c1402b93362372011c023005501b61098d6c8067008c0194035804600d2007c00f00d90036006806c8017002c036401793ee005a4bfc9eb002d25e64f3801692ef278c00b496793f6005a4b0c9ef002d255e4fc8016926727f400b492793ea005a491c9e9002d247e4f08016923b27cc00b491993e2005a482c9df002d240e4f2801691d727b400b48dd93ba005a031c063002d01860308016805f00bc00b402d805a005a015c02b002d01960328016808b2374022400391ba000a02cc92700b1236e493890490cf255c433486592ce2192454c967115123564bc8902917325e445c48cf92ee236a45ec97f123d22ee4bf88ce90fb262443e48a793122472108c8eb042104864758120914b23ac46a489b91d6226a444c93312452206499891883d325840f44211917a08420f4c8bb03d10486453812090fb2294090405991120162022c881008921ee43d804490cf21f4022400390ce000a432c86500052e1e30a8b8699cf021c6734b4d89b22d32606c02f18192fee4248bfa9ae320846b84d4f8a56353a5f2c79d17c9351e1328d469b0f1e846eb4c498f42361a605c25d181530f63088c3c97d318446244b898f322fa211ec02f1711023e03a823c803b0074047423b80ea08ea0a1c01f02850f5e01083d687b300841ec44b780ee12da5c1c611170512e603b84b89b4b21146d2401b8592006a6b6c07d1bb1340603f8d6c998320c46604cbd8f3e3402601c681197900a60148c02899b01fc2664407805e101a200c02f0801100e0178402880b00bc20243e380520f8a267c07f099d131e03f84c6899701fc26544c980fe132204cc0250131026e012809a84a701f4129425180fa094212bc07d04ad096603e8258822701ec089411780f6045a019c02b0065046603d8118806b00ac01a411580f604525bec02f16f905f6016817c82ef00b40bb409d804a027212ac07d04a9054e013815282f700b40bd417f805a05fa0bcc02d02f10f9601483e487c300a41f043e780520f9a0a8c02702a10536013814c829f009c0a74d8f80f6363a6acc46d1ab10cee014833a9bb7051c0a581d69bb307ac12a4dd784c6361a6eac10b055a0e1a6e9c0f10b3e374602883409b9f11242ab4dcd88921ae26e5c31d1959372667b87e49b8f11243594dc5894e12643b84dc38ed6126c3b94dc18892183439186b29b7f11242544dbd9886177a4a7c961129d25be355855c919725bc4654dbb8b5e2b524a5c97f129536e606f83ac9b6f1e5c3ff4db58386089a6d9c0fd05ed1b6e36c86db00a536c60e582f49b5f07c40eb4dad8822104c1da83d890ff0114493887e9b5716bc2814da98ace2b522fec5fd0ee5369e3b584770ee1257e4af8961125d23be4b388ee9b4b0c743eb4da38d7e2b726d0c4ab1b3f0fa42154d9d825604a417a4d9b87d2190a6ccccf70e91365e0f682f49b2b130c3014d938e021f8a6c8c1d305e936361f48d8c9b1f03d406f81149b1b12ac2124d8b836a0bf267ac747127f33d449f4d8992fa256a373c2fd05ea038c5a946e58dca01443734ce78112339a6c3c16d053d36163348cbe9b071f946c0c34714f535fe027804d0dd135f626885810fb2315c1b9c55703fa038c5b8805286e3168c53342a586e6019c1b8429d854a1de414e4c4d8f423132658c6110f4232c26bdcc7b0fc9330e131878105ea0bec1b18cc29af316542c980529aef163c2c880528b4f169c2ef84850a050e961d28395053d35d60278051066d35ce07f83749ae312d4378865b0d821d1a6b7c28d051203b404d4d6d88ee131a13dc32d04f535ae3438882988300b46204d698e3e359e1b387fe9acb0db44004d6383ea0cda6b0c7950f262b626afc9f900d935762ac855b0792113a6adc0e30ab935661de844e9aaf2bc42958ac29aab00940768ba09aa7009401484fa9aa3343451a4c5d855231725cbc845172e28126a4c82f1a91344e3cb88370f79261e68989869a9f1a146994d4d84721d426a5c031082135263cb87fc9a8f05cc1534d458e421ff2667c2630f0124ee4b7893a807f348c01f8581199d22564b7889498f731ec4c74d4390761f026a0c2cf0f8534fe4278c3691f325bc47c4d3d812a0a2a358c6b105f934ee04380c0977b266c4ee8bbc9a73096c3c04d3796f231645144d358216178201fca251166289401f8c7489c320c438b84e09a6701fc03c89dd00be10ac21683db080d34c61368780998f01fc03e86ef0e021dbc36b8a2c84f70c8c1b7403f84f600fc6634d2f905a218a663ca250f26331a696cd1711c934ae4c489870fc530ee3cc8c3a9a4b01fc03e86ef0ede338c36b8a290e0228b25aec10b070d24c6500868b0855227e44f8958922b194462c8cd30fcd00fe6928d230b16288450e882f147a16944228a111082) (ReplayFast.packedGroup 6 0xfcc1fa8b3c9e570ccc19a80529e530c941938d7900a63c9e23d87d49e4b354c2c087d90faa0c94193847b00a53c8e05b855c9e430eec2034f1f8ef20bdc17e81ef06813c7617b81ef05f93c6e07a86029e33307417d821d1b5d0c4e189810507193be640b87e919ee36121d1c58b0faa1f640fe8ef900a611dc300860b07463c5e07c81129df303a40768ef89e2b0afc4f14f1386ca0bd21ebc45b07ad3c46510800d00162582787c90f0c51396e3068e5a9e1b0afc14f448f90f2123a785c60f0c22249a247c48f16753c260b682c5035d37b63be8dec9e0f14a41be441380ee01c42098a128b6316c43f14f058b5e2ba2781c24d0edd3c0642387d89dff162c2bb8af299571bf41f68caa9dfb19945274efb90a20df277cc8430b1613f427b860b0c0a1ddc24c84730f7a107c2644ef783fa0cda77ac41707760f82779c4d10aee13da778c3c3093a1002777c9430a013bb63f18cbb0dee2c42775c909096d3b9e70885911dcd3ba603b80750e9d0d2e1a586ff0fc9172e106814114450ac6158807b00fe172c3054ee79c22397c1978d76856301ec03f860885570ac41558aba9d3b1e6433c87c29c930acc74748ef84ca3a7206bc50d01ae39245a843d987b223bc43d4ee5932621cc693c2b31a4d3b8e36887489dc305643134edf877a3b7623683e09db73a6c27d4b5d868e2d7276cc3f108193b5e43989349dab3b2420643eb87d6140a06dc10901b6176a769ce9b0ab13b46268858109ed3b3e236855c9d9b12d45234c7b89a2382260ac70907de31ec60a4ecb8c9e197476387c29c0301dc7004ec990da23da763c7990f362a1a762c79913753b0e45389289c630c047184ec1868e1f9a75fce4b16a13af624b84ca9d77375c2ae4ea39d46155a75cc4d904ce1e02758c5691d613ade28680d7896a335406b85de9d6b0994759c6150f013ac6054853c9d5f14f422e85409d5b19d47324eab8f42183426885810f02155c13382650896277a754c031081d3a9e07e808a9d4b3a6c2ae4ea381fa1572750c5df08c6176a74fc1750c993a760b7829e9d37038404080989d330b7445d88e09d2f1bfc1174e9586962cea749c4ad07da1042747c3471d1d3a4623584c69d1f0c1c5ae4e8d940a002c007800d123d36a62b78da89d171e6c5484e89801a2412743c00d12ad39262b98e489d0b1c0458a437d85860df2741c77d0c893a0609c8b4a981f16cc6074e5d8b021f543ec84d11cba0dca73fc7990c9939f653886f714d939ee53786f314e139e657c870115f539de57e86f315f539d609481d49ce72fe45a38bf4841b01c403a819284130824106818a9ce31bdc55a4e6f96121bcc5834e6d956e1bcc55c4bf98b0e2fe2735c61503921ad2734c2ad1489399e007800b0059399601884129cc7099c0454e618d9e12cc3a34e5d86622f3c5b8847b0aba397427d43738fb21f541b985589cbf2d1c3eb4d7d893e35626adce5905b9354e2c087d90faa07f42688d531afa356c076805316e2157472ec0811bad356e0fe84d10b02354c27b84fb0a5611ec1f08053077a356a72dc70f0c85396645289929caf2be437b8afc9a331afc25a8d189cab12d437987469ca7289c5a84e518cee2b1a727c85f11d9393643b8e4b8aca392625885d682c308e41c2411d8326064408e81609c8f08e44d74e45963612d45654e4399fa175a468c8d11242316c16d4e4181e2166271fc52f0f7938f62818e3b99fe335271cce3715ae14245624e378a0e14345604e3590e6264a719cbb9152138c611c82ab07092ee63cd8bb89c5f12942004e2d8472321a715c7a1151938a61a38e2786023752117c22f0e9d38961a58b509c471df415049d393a628d470b8b1c9c4319e43df4e1b8f32386a0f4c13f060608cc0dd81e89c3f0d1c1808e1d984a264c4398dd49c3719fc3de4e1980ee01cc2ef4e179c2216542c98b47179e1f5a70ac15b02b22cf250ecaf70b462ba2475ca1d001e002c00688ea8a17142c2888ad68007000c4784e13819a02aa0f4c6cb03d138463ea87d906622d1a707c26502f1383635e87d491eb122c1fb800311e9382e52082b114b9382670485a90b5e2b9a704cb030b462bd2703c1c50d6d381624c84a30855380e522866915711b9e0e986e69c0312cc2578b50883b1074210876c9bff025c195828a9bfb0ae45204dfb8eee13c41de855c9bf32a243638a849bef03e408a4df5843e088c0994df382e219326f8c6db0d6537be035849f1bdb1aec4d981d49bd719b44b64de98946127c1e64de7893213326f2c10b0bb9378e25184069bc329e46c087e69bbf2c843638b0e9bbb2a2c65d8a889bb31bc434d4dd781fa03026b6c86f144927ce4f98b1b0d8e2c226a5c4b51a95009e253873700ce1722012c027004a0a322e3c61504be1e022e1c5c700d2170a6a3c06500c2172262cc7570eba1aca60cc4d30c261e02289c51315fe14845674bc387be10925c1c3db0849278e28b89e296eb183c32149fd96ea2bea4fdc6690ce62c2a4fcc25f0f02049c14449f785160a4412f814c93eb0acc52049f38d821b3458349f195ee159c57449ef802a04bc22686ba93db27ac2ce84f293d713e407784f293d3098426a878093af172c2bf89d693cf0ef41ee89dc939f004413089ce93cb1914326841b0d29278e2888afe93c3013c06049df805e00b432649dd8d66)) (q (ReplayFast.packedGroup 6 0x245c787827a996f1c5c67140479a1a28d45128807007e012c023860f187635b4459877b0a563ffa023c8071a4228e46868a351a4a28b43ef8a25007e1f5435e87d90ef601fc03e805d00b6011c02f8a29187e1ce43b8864f0d0a285465b894112961e4c34d8a05085e0c8c060855d204616bc4754c678dde319a82dc511144141661318c190f021354015505790da0fb282ac4f31165192e3ba864aa0a71e843c0505180fe01ec2d085a90c062882827c42b1e4210b2826c059115a057a825c34f209603845a1504b85760a2a824c331168d411e3cd8687208b0b143df50438646097417a4f478f3a3d1a820c6bf0d3540fe40787e29dbb2ce476e503d932621cc1c2503b85463e7c15050398026026a81bc1d30d7140c6146828901da40c281ac25d051240ce18f832100a540c60fe8052a05f09a41358976a05b1a045e2502b859600ca814c033084d409e3ca8a5ca04b22244c850238a2a3442810c78b1509407e23e80f100a5407680d85911aee2e8419287d6a0371f643ea8327174140665a383350fb1405e36184310d35233e0b58644869b0d344678876a02b20d4396835d0ffd404e41d8b88a0232824006800b001e25da807c2610c1a1de412f89df04b609746f684710786190c32681770cfa1bb2010c021003e187a806c7a10c8a190c1fd8173005d402e04a809701853cde2688f3718ad3e7608485710bb53cbe3bf87770545322e2168f2f0851218e07680988a9f1bc453744db82aa28943408a290d1628543438a310f761ec432784db1916218a26dc03f0f6a1a1c024804b0dd21bb43ec8199144a1a043dd87b100ba017c6a487ff09b6153c0bf80150256185409486bb1f3a1e022a7c049008e0d6c1b2833689b7017402d8049064609ec0b2825b03aa0a3426d86130056025445944db8d761e041e4808509c6153c26d4c8b8d7a1bbc313894312ba1e446455009851a02146b74c8b94323ed46454025807e20a429182b7021600944ba88731947328c1c35007846e2d42792c05d00b6017c26885030b4623aa002c0051e493ca60028f289e5700147954e5f800a397a70bc0051c2d0e8e00283a286e700141b94e73800a39ca5fac00517e9399e0028e669cbb001472e4eab800a3aaa708c0051c211b9e00286e680c700140314df1800a37c24ebc00513ad0186002806080cb0014032402d800a00b2017c005005d277e00289de9af300146bc4d77800a35da36dc0050db535be0028d6e98ab001462a4ba1800a2e825f1c00517c52f3e0028bce97f700145fd4b59800a2d625bbc00516ed014e002805296a700145a94b47800a2d1a5abc00516ad401607880e505f1400e04c84faa00311ec1f04fff87c213ea7fec6f11a213fee2d787e2923f24643c98fd9123d3d960f78f649ff307d412a4d47800a351a7fbc0e301813d167a289189feb247c3c989189e8b3f6c7a24ff38b162e727f8c0ef0b3213c427684249fdf07b40ea4fed88fa1ba27f5c32d01d61f627f4c0e7075d3f9e07581149fcb03940614fe38f0e25fa7f0c2391a4d3f667ec8fdf9faa255a7eec60d0f3a19327edc25b12ed3f66002802d172a25da7ebc28b051e0b2c0a64fd58f0a2462773c0051dcd3f4e2d485d69fa320cc3ea4fcf898611fa104c15b0412189a773c84b1dcd3f3609f813b16953f2e160834f1b0d3f263cf8c6c9f8f0d6c7e2c2c105393f0e342852d0f793f062968e1a9f7f1a1c3e24f0790a23c1a7aec60d0e4a3d727a3c7210ffd270e41887fe934f16bc65d40258cca1ea2004c3f1000f168c2814005800a002400389a7004a270c15f8f469f731e3c48f49c39386002400380051f713ef6119813f03153e167c281789f7708541d84fb98f0a255a7c2c2231f093ede1b287fe9f6b14a441c87c09f671e7c1504fb18b5e1f9a7d7c831100100964e18007000a00240128f449e1f2d9c7874fad8f16259a7a1c8450f7d00967a180249e131a047844fab8aae3ea625386b29f4f1c9c2df88049f4b085c12a4fa3900a1d5c4004fa184460a9a7cfc22102f13d367a6891e9f3b153c2264f9b82ea0a9a7ccc4010c99230e41e835b0ffd22ae45588c29f2f20dc61d4f9586460a3a7c9c84118753e464268c3a9f1f08e47c6c4b50e9d3e2e1b382f49f1320bc1a04f8783a20bf27c2c21b0d693e0e11283769f0307441b382fc9d03075c17d413d827a3a022d9cc27070d0fb62d983ed0a053dfe2d087fc9efb1a043e14f7b82ee19327bcc70510bd118e1e9846308193dde2c08f7589a213ea7b9c5a50fce14f41a180a705ed236643388d89eb33d644ab4f71851a0e3c1474f6f876e10da1ccc3990c093db63bb87fc981b20d46064f6b8b46335206ac38b01aa0e127b4c8330ff93d9e35e8ca29ecb0b9c0ea4cab8b6632aa7b1c5b710013d8642587d89ebf05a41ab829c9ebb074435a4f5b8f0e255a7acc789123d3d5e07f80fd05f13d562dd8b689ea7214461b4f518472062a7a7c6070f6a180a7a6c78f12cd33c61f88cf099af314c67f8cd69e971b5c3594f498fc6310c66a4f43800a001c0048f431e8f270c7a2c793123d3af62148ebd08593d0e12d89a69e8319143268f3f8cfe100279ec3551076200279dc6cd002d3ce634587c29e6f127c2ae4f358232044c2f780f710013cce40c85a91bc13cc64168cd48dd7013c02686ea9e5f0f1424b84069e5b) (ReplayFast.packedGroup 6 0x19341f4802508c603743744079856228844aa8a31104e1e9425a8b9b0a4200ac51e879d14721b3403c8a1110b6042c15b852512e225cc68b8cfd0e8e177c3778f7e80f31e942048955177a1a540158a3d00fa01e40248a0902da0d6c160906f0352096c1328150977b25545188a390d9a0ac45108827096a2e6c290802b147a1e740238c610a4a25c468b89950e8e1bbc32183e9082200c45008c4d141125560158a3d12aa31d25cdc02b147a19ac3338a351462255641b8ce08e1b2e6c504448785623c9451040dd8ea228f434b879d0c420ac4510806f1332042c11b85df0bc2168424388050e1a0d0c4aa80dd070d2e6e1588a2117362854290803f005628f40258785146a340c6018a111402042c33782b300622ef437787170e4228c425a882d04721d3c4ae889511621e440528193143202340d68bb0977b2e6c50a8785146a300c50080310cde00ac51e8d0314220ac4510852102aa1e74023864d0c8a0fa433c8a31096a20b430d84110b4223e46a4895d14721b346a64b9b82aa282463a8047005628f45cd8a310f3a0ac45108d03180619fc5088a010c8a192441682390cd21bbc39083fb145a2ef435f874912ca21cc6348d2697371e7438b8b9a805731d40158a11172f1e2c3c98b9714712ec627e84f709a60f82506cc37013126ee009809880ff334c3f5402b805601fc459402b98ea00ac5048c031452331c64a407f98ea26ec50a82b11442042c2d48a0900562ec401f86ef10320dec3ef8a0121160acc018866f0c3628c403f8a290e02331c1f88a2d147221d446f889111ee3a3c052840f141a02341e7907f09f501fe3cd803f008e01fc03e805d00b6017c33c877118be190c3228401077605cc269905909e60dd43dc82a08c3719bc01882b3021608e425a85df125a24bc45888f91a2e064c732861b190d26ee63a802b141222cc4dd8c6f1d892ec6158905a937728a46a78d1a8adf07940f3838c81bb037443c402b98ea2824015864f1762300c500866f142a19a4518805f00ba016c350879b056228842d48819057e1f0c3df89bb0a0a21042b78a18976328243cd82b1144200ac2d4864f1032012451486570ca219545008a31142a0b146428d4f210e28640a885071ad621042b7ca39021615bc68389a2805731d45d88347141a0d0c01588b29937054c099402b9412098c3cd80470f021e6c13184d109aa134c662802b05fa04a41534bb194120ac45108819176228a43c28a350b521fac4c689430c4e05543c98c9aa123096c7864bb194122ec45008c0318e92ec65d88c94a11f05340918b94a11b048c0a64bb18562288440c8bb10f0a28d44c78d17007e017402d805f211a283484783230d41423e3ec87db10821af46c28a30a11b282402d805d0fbe0dec169837517e62d52845c05d00b6017c12d86a097630ac45108819176142263688876998f1bdc5188841198d37263798dc91b09421e03e80790366048c0d85085836606c40918150a1071b5c3ea4d239252177a158c2b11a4542062d78c52a0ff017c02584d109aa134c2268b87005541f639b86b4a0f70044060507980623322803c231200d383e1508e0f05392ede3cf8bb699c301fc03e871719c141de1b28bf2a0eb0ddc09482fca0e72e541bb507189ae1e02837c2c11891303e4368bbf181d2d8e26c8b629aa319d4435c031056621aa249c09b051d121e24384930e8d0ac615888431aa141b6225855685630ac46a8506b83aa1aea834c239071933966018a0885633394158506785ea06d434e5065977e1f9a831c3c7080d41860f28384a0bf20cc3ec4047808e354282ec2a703420a8282ac53109f1414605f82fa9a6f1df43ba82c1054134be29884f296f3242c25c4047944a017c02e805b1166012c01f804716f235b430a86131a5d338e5b3898f1345333630385a11a21317e03f807d0092012c6718c5e84eb0bfc13a4b798ef614ac03d84fa91d314ac04e4047807e1dec02e805b00be333450c84f7144a011c4748b78808f1dec01f8ccd143213cc1e08a2509ee017402d805f008e1854697c02b11d302543504047944a28a44748a2d187e011c51e8931905e3252023cd2f14621bc451286bf0ca2012c3bd803f199a286427983c107c223a4023807f00f241443c58cbb147226344c788451286345c5088d371b0a0fa44984d2f91d221043bd803f199a286427b90551a5e2de282ac04b0ef600fc6668a1909e60f046a783e09a5f28e402e805b00be0254690c78f1d1934361e083e499bb196c6444bfd817e1572474c77519ba1f02350c7931d190e3e66987e480f70f041f040478eea201c6908a391a1a28d401f87d90faa011c36b86a1146201ec3e082b114422ff441687ff071e284203dc047144a201c6908a391a1a28d401f87d50dae28c43068a290ca201ec4748d2f144101ee518803f100e01fc03d8a3d17fa1bdc510852d0c0e28547ffc5a12045011e4038d21147200fc3ea80490096011c3744f0f8cb6408a023c8071a4228e46868a35007e1f543bd8775008e1d4c3de8d6d199a28642958d25996e13ea023cd211472343451a8a25100e00fc3ea877b00fe01f43b88685008e415465bc3c12001011e6868a351a4228e40238a3d196e28a403e807f100e1dc43428a1507e2193c3ba87fd0b421ffc512803f0fb21df402e805b0a0a1eec3c98503140a)))) (q (q (ReplayFast.packedGroup 6 0xdce01283729aa700946a94e73804a39ca5fac02517e939760128e5c9c23009470846e7804a1b9a6f8c0251be10036012800c80170094005400f804a003a6bcc0251af135de0128d768db7009436d4d55804a355262ac02518a92e860128ba097c700945f14bcf804a2f3a5fdc02517f52d660128b58847b009411e4b77804a2dda019c025006500d6012803496fb00945be4053804a014a5a9c02516a52d1e0128b4696af00945ab4fe585f60bd407d8fe4a17319ec38c90b787fa191a85ac025140a002c007800d005e191a859c6d70d6d42c601285830afe014a59ac2b7166942be0fc8150a15b18443078956a157009479587d7215307ec1474e87804a003c7434d5f804a16fc2e08d5ea14f1ffc852cc63054d428e3bd8d7b88f611f427d46058dee196c6bd44c98c0a182423a84c8a067009481950a183fa07ec14849058c1e18444825029804a19fc814509f804a2d1c35a509d804a0c9c19282e500a62d64221855a9d1300940078e88a1371e84151481ba136206c40e8afca1372bfc4108b229b67206c40f8ab8895b03fc6d943ef87de12b420850998ef21df43248b75044605da84bc4f709f6149c1f05095804a16242c68052a1271fac669862680ff1bdc03f889ca11715fc2ae50878b461cc283fc0250016003c7ec505b8d721acc10f81d492070094006800b001e240a82cc6b30d6e185481bc21d03a93fbe01285850b0e3cac72f4fdd804a40643ea4fcd9526204c5524fbf804a21147394fb58f1a29927bec7991ef93dfe4a388810a1a16a46294d438f2e350a7b2c2cd109e3efa753c77d0ef63a9a7afc49d07861132799c015088e075a792c7990d021912789c72d10093c2e07381129dab1b045374e9381fe03ec2ac4e8f816e0bea745c70114dd39d65358e678f1629d272ac36d06d63a32729c71d0ff9392607f86069c5310043214df3899218026f7c3e91a0937ae05d808a9b53128c2e44d9f889610026b6c46f089d353e28385a30bad34ce2af855701ca030268dc04d0b3d341e55186cd1539340e32a86511599339656d879514d9153e538854f14d9338631286570ca229522b5cda915ae15ac5734cc782aa08a40d5446b892a11ac2654cc58676157c2ab80e508f2167a660c169053d328e0768340992b0b1417e812902f132461b58c74990b1c9c3fe4c758e521ffa637c5070ca20fc41ea84b51daa314a634c2250e65319e012800d001e002c4b34c63844628160128a0498c30dec799496d856a3182398c52312d91cbe40a8c908c97009407080528c8f192c323459b8e5e01ac39845978b2e013c2cd401f803e3f32630c5231bd5317e3788f0e98bb20647244b5d90322d724f3c3c113cd27be3be89ee98832714729496d856e25b2601c8191c512f7e2868e9291eb0ee447a4bd7894e37ba5dec65b19e12ea63088df29737185481b4b978f2e3ed25aac7211fb928f61608f5e87af0edc1eb4a3984c63c4a51ac7971d1528c610d8e74945b04bc7b24a29824a3fba512c60d1e152886012800d0016003c48e4a19804a0034005800f12f128565d48a11804a002c007800d13bd28260128c40940b00347334a019b3e140a4ccc31d0fb125561f98624927b0bfc4d74025804a2892498c8b1121e063a475ccfd19a92366777898c916721143ea419380620acc0c9486f87921132386c79f04c60d9414f461d8a1a314a26dc0110131121e12d8d6f002240ea231c01301810f4e33a8e54862b25143c042b18f3a1e020d6c12b02ed03760aa8bd681b30f0c6f6406f824a053202dc3230fb5012e46c8314807f074c35a402b82ca0a7a012c02b147a0ac451080251452016c49b893d10da2eac037878b0f221e143c98a39143228d4502803f0fb21e5c06c8a311982353c6b58a15009628045ef851107e200c443784870c3901be0158a3d192a20bc63a405b80b6325202fc9e30bb501761c3838d040e023a02dc8b301ba28c4012802b147a00fc66088310fb20f4c02d81ad009700ac51e804b0f0a1e4c51a8a050f2e2ec414187c080b7009451480dd146222cc1e98a150caa00ac51e8831007e1f5435e8cc10562288402e805b00be187c3c283cf146a01bc26888eb0b8a168c5bd86ef20450f4e1e9852b18e90f4e699868518e9037664a8785146a2d5406cc02b147a00fc41787d50e7628240158a3d0f2e009412d82bf180e1efc5ca84db0d2240ec2958079802201e203ec835182101e60918d6e804b22cc0128c7480930314045404785fe312a012c02b147a1e740128a150cfe14ac49887bc804b1c345cd89551462009451a8047142201246728a0080df13cc6b684fa80930ac4510882d021612d4290806f13320acc01882390c36064445a8bef116222645d588e512ba02947328411135e349c3a8874f01b20f4c0f3820f091d011e0128b97146900961588a2112aa28c425a8b9b005628f43ce882700f200945088c5d106a14944b88d17008e319c3a34047805628f441a86bf145a318c7a34025805628f403c82b1144225545188827096a2e6c290803f0f3a042c15b852512e625d467e88730bbe168401286bd0d7e28b439088050686328a012ca09056228844aa8a31104e12d4085852117360adc292897319fa177c2d0802b147a01e43ce89711a2e1d1c377880506861d441188d4d140217844ba8873132a011c024804b02da) (q (ReplayFast.packedGroup 6 0x129c8cc51bb965646963c28b0ea33301ac776c7db19ca0d3c8c34ce584a221543b7419d962a1e1c56d414584d2051467284d123723cdc17287db016e0bc40ce8011079e193c8e285a1093e16d45cd91cf08421a2c1ef84f700a646ec09a81270f021e6c5478a8b13e62a448cc91a51dd9473e34891b32176473616590daa3672b448d98b24a3970b2c14451c98f162c3a8e3c78b161147160a28ce509a23cdc17280b705e20054008855708760f8402984210d1613dc8dd81490131470e59685a9160147063c5918ea37f16a457c51bd964e16a457e51bb80d607fc12b801b013146e63088b80a36f2c6455a8af914a22c4439791b59c6a3f828d9cb2d163e2c0458b8f7f177946c65938b131636467c8d7c7011a0946ae5938b131a522c6a8cfcb1307e22b328c4cad3164e2c8462f8b18a30709a42ae878105e21e6c0be813299cb05140ce8269002a0d0c32783e506760f8c02884731736105c33f868b231216848d1877b2306467c02d87db0faa054c1718807026605548d491ab19ca46b65838d291609339603f8ce4a3572c4c58d8701212546a658791a78f2629da8d1c55d05ca468a8d2c98d1276187c54251a38fb646868c1919f961a1e44571519da3322c9c4058afca33320244108b02a32b2c9c4068ab8a3132e6c2cd84a8834f16a457f4145a32a3cdc17287db016e0bc4268826923320f7c029917704d24624347814503fe069c81a90baa313462485d519b96622c2a8c4c6110292462231bc6370265466634686950c22059c0998147232f42ec8bb5195833a431c8c9c5b5231646463ed87d5063a2162863d0c72315463e2d48af6a31b1e8c3c0518ba30645da8c4c1330c6e1e0287fcad90f0a2b820cec5bf218e06743cb835504d200448c48f3709a20bc417280b70aae1e0421d84a1024e01ec3fe868b21fd46262df90c706ca461e8c18a8ea30b208c4108ab0a3071e2c3c68ad8a3032c248bfc79115bd431e8be843b218d45f62ad917b85ca1f6a8bac78714c945ce52e878f151d06762df819d05ca156c79b833a833b16fc1b29173188e1a3c346841f033a1084300917522f106762df82691e6e13441ef82f1016e155c02984a1028a1ff40ff8775033a04ca40dc81b164a2ca44138b00a2f3358452e5177a2da2ca28bac14704d20cec662855b0ef60bc414481a10265311e3ce8c46a2e716fc1aa8069002a1fd442d916f0876125419d83e11e6e149c05b91718226180a8b7c55709a20f941f18473082e12a28b6c785161945ae58591698f162ca28b3c32700a5459612e8e9aa2c7319c8b0c78b1231457e23e86b2a2bb097435a86d90db63a3e8198e8ea2b708841bb506d89ae41b28acc15b0e06189a7cac25d1f29455e2688f371ab215728aac5a30a1e140a8a9c721100945463be828ca29f052c148514d81522d2a0b0c829056a05828a5c6110c1e25da8a4c83121cd451e13382651e8945161b685bd1009450e07e826305fa12b40f781d6a28329645928d4b160144fe1328060a27b086c15349c38e3e270a89dc169054d44e61b5836d001d44de27c89eb013144d60b4829ca26317b489851338d060fec59b51318bce13ca897c5bb1ed1449e0988daea16f1cac85b5125a24a449a896ccfd0bbd44ae1a782f6a25305b4160909aa1af085c3b74f018faa435c780512781fe129c112800b001e24ca892c4a701fe08940064bb586b228245da5123957e20a459348a98ee21da40fb825090f722a443d512184b60af4624511f81d2044a88ec25b057a440288dc82b1431442e1828e008ce7148c339910b1fc109560d881af03e6095288cc7271009445e12d82bd19814456026814ca227400427d511183e6094a24bc4970801443e0ba836b053d443642d87fca217309c3d4510986ca2012883cc450bb9401623e8845200a0ebc075805303e20be417a8d8f01ea09ac2bd80c2a00b11f40fb805301ca401417b821304d2094c36b81d6a20b0b341d583ad049203ac02951038d6e1acc09881d49ef31c1c7bc510182da426a87fc06b00d2014c061844921fa095c37281fea1fb1d943ae81fe86530cac1948052a1f711ec02950f7a1ee156287cc4d118ae43de2ab80b70886014a87ac77b0d7626cc51850f3858a00ca6d8c3251b61417e2c5905ea1e31a2c29582c50f8543be15e825b206143b615b8a7aa1d70adc55b4f178c163c5c30050e99e5e059401650e798aa435c8724d138a561a1468950e58fae1f542c98f2aa1c707bc0ec50e18f420dac7894fed865a1de414487d7182207ec7f650df8f3219fc7a14fe1905a3f82694c7011a52320a86ec8451c2d436e0a38288a1b31f643ea90d78dc23caa717c6451c5e19220e7c1cf001943562c58fd0a1a707c43eb50d187be1a52867c77f02920ccc14750cd8e5a1ffa865c2fb01f6030a864c77f012e0a3a18dc31b0632014a863c7db218b0c9c861c32500a543062188b50a17f0c946bc501d908e4072830c5af2045079e0f39060a17b030c02980fb064a071c17a50bb8f1641263c78a6a8cc31c4c38a800a8ca7194c52786611609194e329866d14a100960129048a03f009480f502b804a40aa818c025206140d60129034a033009480c501d804a407280dc025203530360128c0c9dcf00947734005804a0012794c0251e513cae0128f2a9cbf009472f4e17804a385a1d1c0250745) (ReplayFast.packedGroup 6 0x66414452538c3e2b1c5838a4f15ee0f4c5844dfba43a134492990c7058637ec210925e9bf71e6c6fd8d59077a3b7c032868b24c7099c81d525389a2494c33f925ea4a713442ab8d59077a3b7c032868324a6273c8cb52538576465a6fdc4d124d2156a1cbd17722fa22cc90e839710a6498c1bc8225042e49443b79253083e11cc1f090c7176247bc6fd8f5322e53a2e7458a6ca4d347bc27b5263916645dc1cb8f07218d48f615d89ca872f45f4459921d072e0de403585c924a10e5e8bb917d1166487491e926309de17242538499072e431c343884f0ede09341c889f723c5499e380926591b21fb2931d0c724c3213c1be523d89a248f4342925f9dbe155a91ed21d09a248f492dd1ef22ad495e29884f6a2ef45f4459921d028a0dd4152822124a2495c90f9177172a478a8bbc4d122ee496c34690bb08420f6c27b925d812a018a92dd0bb22ae47bc779911d08421a5292cc4172495495e459921d22fa0dd49288217044a01ac15285c924a6431c4268c0723c549563f68ab70e022ad2929c5eb0bda1dba90cd2191d81494645984d100d6493e6ac8556a49b473c4c6524b87761002924cb1f0e022c5a8bec8b3028a455c07d917d0b7e490c923c00f248b002c8b1524386d649068108a8ea30b461455c882515f948f627b920f884214c2902c7851549468e20f8473098d45f6459915701f647bc268855708da0ef490748b3828a0cec45991a122fa1f543fb91a3108648128d1c8b3067646848d18145247a490418e87daa48345f43ea87f723e621647eac5b51fa948f6459833b234245f43ea87f7028a211c902d23d09ae481291fc14f03fd48f619d923ba47613646a3523b8aba02fc6a34f7b8d021e647bd4ccf8f36333a7eac00f00163f54743522da46640428d1c8b30676051491391a2a4271eac3c048b3867647cc0a29213234248b41ba88b321fd48e64088afca46f096c5d65235964e2c0c4138b2aa45b0cec8f9923313c248b42ad52338b7e155c918c4d709b201924f0c00f001627841f25213a4220cec0a2806b00ce489c2ae8557242610848d0922d2462172442587dd07270e4c305523186760514913855d0aae4684916806724260a9487f867f0f36339c917cff70fb543fe87f87910f0e2c2a916c7f70fa947be04091eea457037c0895229964a2af44168b00a44f135c26c8062a44b46745968b25102a2c02911c067243f01ac2e4521387c60f9c00989e0a423107c23983e6a2db013c028833c9d77105c1dd83e2828b051475d921d001a484c90881451d764874006915705ca1f6c26880b704d20d8410b821d044a45b490f9172a4432cb459288171579487e8dc8015243e48848e6869107be014c0a481fea4431a143b7847307c1487e3db87ab13f145b69088ebb22da455a908c1451d764874908800ca43b03fc07d8c56a43708e455952199c6a317290bc78b165948562008ba8a41727cc9058b0ca4234844909c61523f148460338ebb09a200540089157018247bc027920fa3ba0f82904c1cd0265480e1b3836900193aee75d814506764824901520d90124652905cb1f0d7e2c92904c0ff001a0d84903d1a100b645e2902c7db05ca1572901d17d2341480658791e78f222b9275dc0150022479c3bd83e50676013c75d85569c17382c3d451ff8fce1f948de86f7237d47ee3ca8a96a3f3089410e86b4a3eb1e3c52e51e7828a47d420b8421002a0f9419d91f3009e479c0288011001a0304112855b23f215743bb8ba90b9247ec34581531ea60a946038843234147f68e48b2ca3f746843ed87d5108e212c34781471ae947e600880c10ab61fdc3ea91a0a3ef3f8452051f5802a0f8a8f3d1e723e703fc07d855aa3cf00440068a09018208742ae877f026505f61b6836b001905160a2817d23ce108403484d100223cdc8f784f6a3e309948c180970292014a8f7c0e1018147b65368a6914ee29c45318f7f23b147ae250876ea3d32efc5cf51e780d205140be801500220f8402780c11e6d479614591e3a176478658691df8f2629d25fbcb1917ee2b4a8eec42109ed476e49f8d70a3b329b45378bbd14c5475e3ce864d02561e02785cf0b051d47563ca8a72a3a72be454f8ab51c4e29b28e8c79514e144363cf835b221946665e787daa3070ca48b7c2bb051105f60a2806b00d2005400883e506760f8c0278421018205f41bc837522de0df442291a0a2df051403580690676004400a83e5009e03040be837523161f6c1ca87d482fb16fc2ad414582fa3cdc17287db09a2051413480150686193c8cc86850cf20f84028846d08e62e6c8b785570b4216d48c181270f021e6c5488a8f1cf339e48e7c9430f1632628c1c4d10aae19e425386871e6e0b943ed826900d6460c3ba812d239e0d3c00d91729cf326343f387ed101639e28e7c68700d601a41bb82510ede47163db82a299332c1c5828c99158d46660be8f3722db0b943ed90c7a2d63bb63c1916c872f0e6c1cb876e9d0b3a1458e4ce5960e1c04582417d828a00540be868507c505f60a2826900d6005432783e506760f8c0288473173619ec34491990ef645bc86385b5094e15440be8153024a016c17d831719c905f6253806b1dda168413482e3026605540be834f04a21dbc40391bb165e2c746948b14833b189c0ce516f8b7e1c748b751998aba155c17285b50b7e))) (q (q (ReplayFast.packedGroup 6 0x39ac030808b04c2478a731d0b109a20de41128e6b24790e5e1cb90c70d1619fc3cd8e63044a4a141ba8dcd248e0b0c7cf82a29cc71e6c6df8e6b25260dd46338bb521750e5e03480671cc6099430a8e6b072e1e026e6c1c9001a18546e6526f8b021a14863523da5260de27f1c25b2479398e07d8e6300c13f6e0a2829b0ff23c0c1ed90b10b0213c420f842108f23bd47f1835f06ba3f6c393921c9fc742c42c084d11fc64a5c3cb868b24de08943fa836f0f8203ec167855f0b8e1ab44f48060a4df1e5c858858109a239ac3fe87b7253249bc030529986de4a4e8fc927f00c61df42a6808a86130c241838a60a3cb022c0304fe386da0dac7ed872702fa49127edcdbf1cd64912781c33b0052004c26b8ece8ff311e494983e68537051423c8ef50ff213442bb84f109d616048588fe31fb603fc94c85c900d61264253837506f23c0c161879b06fa0e5414d83db248e479214dc07b0f02096c14d864d254342ec8d9529f86520a2a86bc22521ad3f6e7f181450ff242c42c084eb09e215dc23c9299253e0f6c342868b23c64a841648329139e0a4414581491fb54a861528857180d4a7e0a284790ff24a4e2688edf25260f8294ec98d1286326294dd29b1602206455e529b901a202c5585299828a1fe494bc581218d4a560b6864ca527004c7674f03909e3c0a937c9cf22e5490e03583789fc705143fc85811fc603fc2df924324cb003c90ec00b18ce00348b04fe38ff213440a28fe300260ef47674fe38ff213448b18145216216042c1847907c23f8c90e90c70f2e1a14345867f24ca20ec3fe84a10abe339c060526586de095c92387810c2e04b4098812703fe2e5419c524784ca099c032521da2c635640058ecf9d9e157a8b1c06901f635642af4fe3828a1fe42c085830aee13440358067044a0d746ac855f01823f8c3fe8ce70cfe19ec42d4fe38f2e431a3fcc14508f20cec0148d0d07ce004c26b84211d9e46842bd855f01fe1fe487f85c900d60dd41bc8f5b908a0df23fcc4d7002a004c3fb87f90b7e44e43eb8f2b1a613b3e07280fb01810e5e3188736872740cc147414587263d6c26881450fb60c9419382e51d9e014a0a2d26f1eb648741c98fe322c649e41cb81450c9e491c1ed8fad9f5a2462923d21d24f2168426883431dbe491c2ae86ef094e4494178800f0d72248c3069265144149be7ad921d07263f8c8b1836524dd458e7ad84d107260e5c0a28225043a0d848fc9163248e1df405f84431dbe0bec21084f70126014c19292409fc73d6c90e8393072e05148368b6318ae018c48c806505ca1f6c3c58c669eb70e4c1cb8145067647cc5fe8fe322c6491c3fd84a7001e0f8c0328f5b250b1a1433f8736a48f1acc35b877b05e215728b1c2251672018a7f1c5570ab61dec17886b8984f002c743800f1fc5058661381609b9f13646e7800a9dbb03ec03084d90ab10e4e1cb8145250a48741c98edd0fb61f5494483950fee0dd276ec393028a0e5c942921d09a24a248b1801300163cdc25391ef23ba3b728b1c393028a0e5c942921d248e0de41ba84d125260f6c0328d471e0e458a949cedf0aba0304027804d250701ec82d5247872605141cb9285243a13445a292469dbb3b7494183e0a51313442ab85591dbe47bc8ee4393828a0e5c942921d09a201ac112821d042e49fc59c8edd0886018c210841f09ee47bc04a809318ae014c94485c925261a2c0a781ff07263c5c4219268872721441c9529389a213dc04a9291a5164a3e585928d8f2629ca945c7890f0a29aa944c095042e08741ae87f70faa49a40a7868b232d4a1e3c28a84a50b0cec8f9927f250248c42ab8bd7094e3434941c05120b14a0619d89e1001e15741f2877b00a2416a93fc2251c0e416293eccd3173d49ee5b18dfb0aad49e6005849f17fb13645fe4ce984c233a293bc78d151d48363c68ae49f6b48343c78fb4a4eb1cd4508525ba4b62b9273dce7b14ed0e661cd8398a4e72a7c37b8aa2a4e347bc2ad526f8b7e4042936c2dd154949a604a8093067207fc029520d95c61e5453a5195a32a48344118abea4b71424569525595ca2b0456f8adb0c0b0fc43024ffd96422b4c5938ffd1631494e12d82a2a4a32cac58e8acf162a2e7c1f8922d99a6325a8a0d14115a13f565558ab5177a2ae27adcf5b12fd39e618082dc916701ac1b74397828a22cc268921d072e455c05f82e5016e0bbc3ed8dfb0aae39e41a8834f06aa431c7ea91cf8b92351c25384a309320f6c1ee83c100a63dec9098f0323661a4485d91778296472a8b1ceed1d0d39e645984d1072e05148ab80bf1bf6155c2d082e50fb60bbc90e83431cf2458c1bb8f8322b6018c1dd83db0782431c73f864f152245dc54791cf101a263492a517d8e021fb28bbc7e7131a473c547516386ce48b273cc36106ca39e47eac5b5001e458a73cc4d1218e1e6c3c083c11a8d37ee6ac83bd00c90e5e459921d09a20e5c3ed91570faa47bc1ca8ed108423b7c2ab87f70bda487c1ba439791664874268814522fa45dc1cb8dfb06f2494473c90c70a52496a73cd21d1bf6487c1bc4dfba43a0d5c6fd8e791e0e3f5273ccdfb0b420d0c1e7864f24d2108427790c70586494c34091b31cf24722929d225241647f43f3898d131e24ec68b9253026a478c935c25b051949a690e84d124b7496c27b525f972a) (ReplayFast.packedGroup 6 0x4c6635b806b03a94c5e033873725e14bce2ab844909ee4a24979931580ce1cda989c78f14e14c4639481c50d694c3e05d8060a27f099c89f530d8d06370430692df1dbe0f8496b86b32116013c39280fd1b994c2e98591538f3a454a985c60d1b823d1c2e087f316aa1e7435a821b14214b7e3068dc100520f9419d80510d723a8c0e7905aa27744ec96f53098e5a05ac3265307900a4afc2ab530582960a2297ac24507551fe63fc915725ce13da95fc4a11ab1382e0f7828e973b1fe48ab84f70b8247ba330cb9d218e468c64e92f51c164afc344804f00a211b41f192d70aba4bdc7518dd71da2420c33085ed26094bd63bd84d121060cec62c4e0b973a4bd433d8421028a431c8d18c9d0c9e420c5fd87db100e1d5c423930707be3b4479592f725e603b419b84490b4239ac0f7909f0eea1df42e4806702f20a9c4f191bb1bc226346158e0b251d4c1e8d183e5067601442ab8ea3260b487c8815303854e25da980c6b7243e075297fce5905b54bf630a81cf0d694bee30a81c90d714bc605880bb25e2014a97ccabf18d731ac55852f78aae4b9c2ae52f59dbe1a4c3878cd0a5e71564944864b01024bc67358060a5df47bc14751cf822e03ca89ec33b250244f435b518d962e314c5684b9d828a193c8e78b9d09a200a41f1867b218e1f544038847237646340aa92e325db2cbc54652e38efe1ddc153518d965e2c7457f8b150b5234a25ced0c723462e7486391a325b64b8c21092e907ca0cec2ae804f1bae19ec61f8087239e1a240a2918d23464ba419d855d07ca013c6eb801101fa16848dd85c900d605e414e82a90faa2fec3ed880705fe2cbc5528aff15763b04975ce3516b94ba68ab8ed125cf03f48f752e58f0a4b62971d0c723464b6c2d091cf028a193c76f83e107c6157402787db17c6375c3ea8d750102021c4038ed10a0a4b8c972867d0f46339a972c9cf05522a446f0898d18561ea454652e3a5c61a4c15e924703320a72971c7a10f0218bc15352e199a61fb296fca05054d4b763c58b16a5b7155c3fc833aa5b32a741a38ab2a5af3b7c1f084790aad4b56553834715794b4e5508347156d4b3664e90c6a58f1dfc3bb816f054d4b060a08a74a39f431c64e91a38b0200a26e6c00b018130d62bb80288ff3155c944875b80d23562170c7f119cd076e0ed82270c5e1e0214dc29b0dee1bcc588429b96261c0458d4145853630d43fc84d722c60f041dd83bd002a004c966814508f24b1c2bb858309e2160485883db199e0b842678dcd0eb6003c1bb83192346166c8d984a9239e097485d51a3999e1e647bd8781094e4b523adcccf044a088473f86910eb6052c8f1475b872645ca170c29b259a30d426b83c1028a4b1c66790b109e215dc3fc916307760ef400a86872582468c1bb831905c24af40a782c905150b860a292c721620a6c9668c3509ae0f0466787f922c60ef41dd92c10aee468c1bb824d063216042c1801500260b848e7875aa3471a1c10b91a324264af417052c186ce4b049648b7b0936003a963c29b186a1fe426b916307820ef4966814508f20f9c34584d71b9a4b1c8d08ccf1b4a0c941bb87d7259e4af490952c796b246826e6c4d725921e5c9634c35a5a6051423c92cd25a20a6c77a83e507c213442c090b1083e19fc0e58dcd25761df430a8c350a9a0bec942d03323c530d635b8225250a129c61a80649b9b0d9c1b48dbf1b994b56177855ea5a7051423c92cd05360f941f084d109e21604858867f23c609748198393051605243d98c72a57b097495e52d18d0a0f82967c21d042e07fa3adc4d70abe0bc417281ff0ece1d6a740c36104c63a02966c14516734a5c87f47f987820ef426b86b923f22ce4178855f01fe1fe2965c6310f014b261b385bf001d4b1e2af82ef0f014b161319052a587072c35c50fd965e3f6a86bd28715191d6e87e81ff21ae1d6c254800ea5830d9c1b4800f0b7e1c7425452bf8d120f82922c5a915f537366e69244a2c703fc8b151a380d6468c86b52bd84d2053a8f2c77d0c2a479240fc81f16022ca44158abc9b7f16fc3938dbe903f207c55d882515fd207e40e881f15610e4e12e8392a57747e40e592b98d6a1ae42248736a56f2a243608a8a85c30bb417081fe8c0b29dc5388a6d0c0a298a95ac5450d66129c39b52b39f72319a958c2890522098404d4ecf89ae3b3a957c7810b8e098403052ad8f3e34e2767c01308963b3a954d2a925562bf440b8ab0a557205440c8ab8a5532c0c593882d157d4a9e57292a58f2a29da951cb23102a2bfa94cc813101e2ae22bec57d00a5488612d825f04c225da613c063184d46568ca9220a5270afc243526f81de03c4147524380d2490a923c2bd24d547668ec8a70a47b2c7c5688b17177a2c928c1c2250ff945d669d855e9fb7475457047898f1245d2781c25b2305398e09980629b6734846334d0d95fe2c8c4168aba8ce72b7c56b882d1559150e15b8672872f0e5c6d98b2310462aea1cbcabd165220a4592429b828a0a6c1cb80ff0a8a49fc2a18b390ff3129c0074543853605141cb854524fe03fc3fc90b11b9a13c42bb85470a8634342c080ff0b7e4912686c5c906f2351c923808a8ff311e40148d0d002a2f5c00743978536051423c8ef50ff2107c78184d109e2160485883db1fb649bc1cb92971cc601a403380fb250a)) (q (ReplayFast.packedGroup 6 0x3b443fc868b0cfe4bdc07692f3093e014c2d093711522297453c8d8126961e4c4c98b09149e4d5c5595371804e1724735913f20754dbe0ce88ef23461f543da87db1e5611b49b784d125ee3b429b7c19d028a4c665f98f0d94fe30d63c88a8491df06748d088ef23c619fc76f83e1009e11e49ac868109a24c5c27787bb2372272a477c19d2342051447791e30d0a3b7c968804f08f24d6402886871e1a0b2498b84ef0f6230d41464f0d88f2014476f916d262e13bc3dd89f6986b4234786924091df23bc0ce91a109a23e8c61a8edf07c2013c0288479262e1ec42ab855d1d46009c6eb85c900224c64673535d83aa1ada98bc4d125ee13da61ad1e3262e46841ef819d0d160b2419489cf186a13c4858829102923eb261ad1a10842134427b8c3526d94c5e8f18fa311de06742108857180e490261ad1a107be108426884f7012e014c04a88ef1f464bcc6a380271cd523be0ce91a1186a23bc33f8edf24394c360ba829ea43b134429492f71de523be0ce91a10a523bcc61a84d111de1a147dc48ef833a46842948ef3186a13444778fb99dbe4bda477c19d23424dbc4778f0722e523be9b7819d083e46842948ef3186a05147dc809301ce182c30187ab0f6e16d42dc921d00c623bc8b94fb9833a46842948ef3186a4db47d1819d0d164dbc8d083df083e30d42688145262e4c3490e91730a521e6c9ae8fb911de1df481d536fa3420f7c0ce85291de6051404b805326de0b2419488511ea60eac3bc81f305114dbe0ce91a10a523bcc04a809709a230d41ef841f1f463c5c3d5936d262e4c342e3806324394db626892f722ae35649b3c06923dd3ee63cd878104ca099c7dc896699e74c747d58cf2a6bb1edc78b4fa3833a05143cb93671f4619fc76f83e107c6013c23c84d126b24bdc3c084f70c5a4d729b3c19d105e354c01487d49f4705140ce91a126ce10847d18d4326d70b248f153698d5a1e029b3c4d10f2e3b7c1f092d7009e11e484585c10b7e4bdc6eb8dcd09ee339c394935d8f6a1ffa7d1c145033a46847d1935d23c54d9658293638f2629b27d1c4d10f2e1a1496888371f463b7c027908b0ffe17042df871f1b994d76268935d1dbe0f84348804f08f245b4165935925ee0a2a9aec4d10f2e1084345935d26c613c49b08a8ea6c713443fc84f70b8e02544b3535d8d1613443cb935d09e240849b0c25b057e49ac3c0812713954d7e3c58a9ca6bb107c20b842109a21e5c3fc84f71b7e171c04a806300c22fcc808535b8f1e297a914d18524514d663bf855d1d4634ea7b1c79710723d8a9abc8731c614d561a3935395fe2b3c5958513265a30945d38c529a2b37dc5db430f962e2c945808d1515a10c26184830f14bd4d4671a85d8a69f1e848a38780a69b360c53c534b9d8239c43f1534994be3b0453053478bb229829a2c3f114f94d0e5508b1f15f62adc62e8a52a67f1f9c99f92d2a683281414e533f8e024cba99ec78f14d94cee3608748a67313649724ed59daa29c299bcbab12c54cd65488d8114f14cc6552933124a14cce3f18a870e022a22998c34715754cbe54f834715694cb60d38b2aa65716e4995855aa6374c6c3f152f9a5f2176455389a315354cae07a86069f5711247d55329838a09040ff4e63839e398a7d4c4491f514c9e1a385a9153539c67388ab8a64b096c15e82889e17096c785532390c613da990c0e31a754c5e98685b9262e15627dcc26504ce3ee2986c4490b6a155a731c6b518c6398c39b530b98c60a72980c5590aba16fc6ac52ed95f2140456252e58efe1ddc1538a05258e00b20f2c74f03ca1d1a96fc00b016a4c44029430f861e2a4a76cca7d150612d476c4db981c636e296dca7d2503314c5434ed994fa3b64543521b8c0620fc915520f903a319a8cccadb15ae18745604fe98efe37d49134e1981da3fa2613ce19143d21ee2df8c26828721ec0a14f1b9ac22992769d21b149d06760ce89e189a243fa330d11715190b865088ba913bd067686391a30cc206740348ea31ab2110c76f87db179e108420f87d505c221642dc8f1b0ab10b8686391a3033a3a8c19d8edf08423b440348d5908861f6c79585c11da5067686391a3033a0b844f087db0faa4a242f68ef325ee110c7959290a27b4b948d249e1833a0b8486391a30cc205141f2833b25be013c02885570aba1a3c69d80c10b6a004482d877522764bb2170c19d218e468c330814505c21a34347842113c21f6c1ef8ed10faa4a248cc8f2b01da216419b87f10fe607bc84f877d20ba41be9458a8c93c3468c1f2833b009e01442ab855d1a76030498080110b7e4a0482d87290eea44f497642e1833a431c8d18661028a370496f930d0d2a4a2420b930b0b91067686391a325b6067487f92e90bda1f520edc2d11395067686391a325b6168433081450c9e076c346868f08424ba41f2833b009e157406082e10faa339c40388590f4646ec7e2829b0fc605544c6894303390b8606082e10fa9076e86391a30cc205140ed90ff0fb61fe48ab87d501c6108442c8d3b0d2a41bc86b42598f0a2a320edd0c723464b6c33081450b7e35642ae92f703b6483c76841dba4b21e741f283e313c2013c0288683202a1cb469d82591752076a98fc2c705194c76359821f0d714c6e54386f715154c0601483e50676013c028855d1d46375c00880272601) (ReplayFast.packedGroup 6 0x43f41e08d9702f636e433c86850b42193c91787b50f6248742df85c10ffe1c7c007522fa1fa05140b1801309ae0ef41e08d9702f636e433c86850b42193c5ce921da4822fcc6dad1fd217636d26dcc84f23424c5c3dd855d1b72375a0bdd0fd02f6283642087d483d74a6c5968b03104a2afa0bdd1a102c60ef426b855d016e0f7402983c121fa333c7518a0d02f605140f54a0d8b7e1d5c00741eb8b9245cc12e903324260bd40f58f1e82f743f442687d502c643f40bd8a0ca423301c54852098f162aca6dacb1f15a22c5c96a9266941b0ef490e91a08ecf38645064759a0462c120bdc1630b7216d400790fd077a135c2ae80b7028a05ec2f791a1109a004c1ee84f700a6070c089831b141a1de417a417b877a135c2ae80b70b7216d4007884d078205ec908860b0f621e04667825d22e505ee42686790d0e0f0400a852907ba333c305805302f61d9c3ac8db4a32f3fdc97750fd82c60ef426b801321fa431c2ae8ea3245d43363ce90cca3270f6c8d04e9f8f423a7a8c8d33f0fc5448e8918b2b1646205c55d5123a532448a409c81316562aec40c8afe90274644409881115614646581882b157d43f60b183bd09ae157405b90c72186016c87e50c38fb60f7486151718d2a41f63ce93089ffb40cc17a4fab83864e040ff4fa395b21e2c5714f1f8932129c3b74d9789ae3a8c7d5931d001d18de3cb880085cf496c7fe419d9042005a0b1d383033a365c31b816316c6155c96b833b08424c8a0b1c63705ce058c9c1819d1b2e05146be8bfd0aba0ba49bd87d5105e1eac3da87b71086484c6a3812d053e3c7c7864f4d8f2229fa78fc8631da1398e5638b0f19323dfc57b487b96222c845658afb053621567bf85008eaf1e5c41b8d688c6f365c3ed91e285cf058c9c1819d028a18dc1738b630aae156487b887b16de02f40fc87570f2e200440286ad24251d5e23692d1089206747d686151f46398a173c63702c606740a2917105ce0c9c19287d500a620bc421846d24750b9e0a2819d22e21d5c31b8d9705ce21547a642e7828a06748b88f5d028a06748b881632706365c236849f0aa61ac419d8edf0636108433f84f705ce03b478f87808eaf18dc0b19383033a1a1476f83e30aba0bac35b8757000a4dea31bc19d1b2e05146c887db0c6e2d8c7a64637828a06746c886371ebb2ff47d646378aa60bdc1358fac82c741f40a2819d02c618dc8b893831b2e3d728b8cb9b0aa63d627aecf5d0eea1df43588bfd005a4c0a358c77d0aa61ac26c8c2691b2141f66cb87db232d0b9e13582e700c641f27aed17108da3d728b8c55d209b0bac35c4f5da18a465a7acc269241121562e0826b017e3e0493c463782c6365c43d919682c7058c40387d526f5058e8c88637259a3d6408d9383033a365c0a2864f10aa16846be855d1d464dec7ae81810d120f8c3ed8be31e520bac3ab876502c6003424091bb251628cc58e8abb162a49441a4904d1a51058e0b182269ebb4dec0ce938310aa35f42ae80b70c6e365c34987db064a014c1ef90fc90ab4644966819d1eb209a49c1814525ae155c2ac8f5d0842107c95f80bd016e071c17a832503ea0c643b7917110a946466cb91e30fb605140ce8d970c6e3d649669383232635f4751855d23c6166c347826905d64e3c3ba91910b6a00343d1816326fe4d5a9c7c19d270605146cb86371eb24b348c98d7d0aba02dc3468ea323c60c9402983df0d1e09a48c885b5227645e29c6c29b0fc54b36966819d27064c0405b80bd1eb209a431b8d97028a1a3c34691930b7e00340e682f523c60c9402983df22f21e7c89d519384d2464c7ae530787d62cf27aec5570ab211b405b80529eb34e0c0ce8d9724f635f45fe8f588c6f06740a286371b823d74983826903a600349c3c0bd05f94c1e31b860d270606746cb814526f64c1c30687790c621f6c6d886b3064e11b402953079eb24b2e135878090f74e0c0ce938721ed18de9c1819d1b2e21ec33d867d07c63b7c1f0915717fa01440a98f5904d218449bd87db0f020bac31b4ebb9062431a43dd383033a365c0a2887b22ae02f405f8ebb1fbe4c1c34192d7259646448634d9999761bcc6cc538b8946129c32652cb82ce184413485b5001a3e8c0e681a32596089a983c26922ae02dc34a83df00a6464e0e382f5064a478a75dc79d260e16fc92c8fdf0c22003439682e090f74e0c0ce8d9707ca0f8c19d8ebb00a21a0c5fe8ea30aae054c43d8fdf23264e261348fa38c223e8c0b8800c90f71e742df93890efa21ea9c4cfdf0c223e8c31a82e0a70f0c943ed53858ef209a49be487b856209a443d538389a24e0c3bf8777028a4dec3ea87b705423c3201ec30f007a48f29c1c4d11b2e43f29c0c199044d4b069608a58a6ff068c113537d80c601940309274a6f7365c8f15379964a1bcc59653738a0229f2834cb1b156e41a4529520983a60bf26cbc19d028a0974904937308f213c485890331b2e0e4a9bbc78b151d4dce9b98145033a2fcc02d9240a6eb2acc3638ab6a6e7067402d90c6a6e30974308814702ce3e8a904c02924114dbe09a861ea6af00340b78fa2a5e702f42dc855aa41306740a2920900b62fcc8c35209833a016c8c54fa3a4120032477c6b3263a1cda0cec19d1f4623bc8d187d50fb6201c3d587b50f6e2104421884526de35d41f283e109a2))))) (q (q (q (ReplayFast.packedGroup 6 0x42c2874c4d709b243a29f6c1d302654fae07380e90515147628e86589d2315e42618600834f069c8dd476f8ede3a4435b4e8f8db23a3a9f4c14d024e049415a53e78fb21d743ed53e584d20bea9f1c21d05ed4f867818149207532e62ab8cb90ab54f7e0e182f4834f069c40393dda1fe431c998c58118aa420c3ea8ba11aaa038c8ab8f749e23003c7884db586360d441d74763858e052c0d441a78c9e069c34487631b6a2c545678b1d0e024f7486390ff17c6160426887631b6a069c344864f0aae0dcc76f875d2662160462b8f7500b63a6a9eec5a111b2364a9edc701265a1f8a6dac763034e1a243278db50b421e145828b07253b4a746c94db58ec6431c6da878519ca4f6c54e8b2f09a22f8c62b8ab325b20dcc05385d90eba262c3ed88bb05fe0b729edd01b0eba4f6602d928aa7af134427953c9942e0f542094763a18e4f2458593d7251a1b5c01e93bf1fba1d8c91553d78b021e4457053c9a18e1b5c01e8db50faa1d8c91593c8a7ab01dc03985e08057099401553d380ee01c41f88410a773098c1a7831b27714f462848c52a79f052c9928a8ca79b145456753cb863e052c12e8288a78701942274f9d8c26112c4d94e8f88862e6a463c0ef00a50ad613a84430d7109d612e8e8f00a5069e15a8b0b034e1d7413a86e30dc22d643c98a730d273cac3ec4275856a45aa0d3c2b514ae2c54349803d218e4f0c58e8701034e2a9413a87e3132621cc87f858117c61f6c55d8f0105fe2bfc1598b5c84eb4f2c87f41a7856a2c549e18b1d0e02431c01e8a5716161a4c87f858117c6016c7808a73034e050415587e3118e09d25a5cf9d16954f0e863803d056a2c2c34993c321fe16049df928c8dcf185413486e6a70709ac9c147098e120fd431253cb9e024cb2262c36306c23a1a15ac2b5098a1b5c86344c58d260ad487f84c5218e16049e4d3bf251543e685890f8a3bb42c42689391012e47729e3c25d20664ee2262c6d9088613141ef857f08fd4f16039807507153a260058e88890b121431253c38dae110c262858508fd4f06262847ea2cf4ee46d89166a77f3cac3ed53bd921212e29dcc2f705ea02dc9dc49b78c2626da9ddc15b0e16189a9dcc1cb00a54dee5ac90f6a5d7288c4e08b3ca457110c23f4f0189a2149c9bd406f83da01ba15ad28b1dda43fc3c28bfb1e0216048738ce5149e2acc57b875d056a1f6c02d82ff153a4bac2ec4f018af6211c78042758b023dd43ed808d04e903d607a922aa76f2ed45ec4c839626320c58d53b5976a0a829d9c0951ee94ec617f82b307094ebe58d8afb1c8a1d1a9a3d34714bd4eb62688edaa74f253c4c7537389a2160469752b992864dca7c2cf85274e05bc95c53ab81ca157a9d4d3a121623b6a9c8c4d1012e4e429d3c1291f094e9687b855b0efe1aac17d53a385361f9218cc31903e20bd2895c26322554e868588c56a4f349e45b1539f86d2404299fd33f2465394e2df8e52a73b0fc4568539b85de11142af5399897a1dba9cbc32516b149161b18361001941965df9065237e2e7c922505184d641429cac3430fc94e4e22583cd0d6612944775391a16213ea9c7c4d70ab2155c05b843f00a54e0e05f8b631e3a0bdc2af90b10afa03c4237859ea0071344858900296832d040324e8780163a1a9c0c77f05f915f62bc857ca6ff112438986b2a6f715dc27953578a12344243ecf1d216104e609c815910f94cfe2228064a64711140074d1b80a2346a98cd26f09254c2660e82fb043a075a981cb15192e2c726dac58121fd051626b800f017a157a01ecdb5007a051498c925aa603360454852ef8efe152c78e52d195ae12d456052cd82960a320bdc2bf248100f60bd803d0b02051490f92409ffb0e4c12e81ed1ff94af63ca8a68a54307bc35c51d1a3a22b7a94cd1c716494a169898b24a4cf0c6c17c525b9ac24946532879114d549364228bf4a4771e2c7318b04a4732c048c9c78b15ed43f62df85c1219a003a817c80f24713f564138ab896db0c945b64db5a1fe05ee94b803c82c7098c817403d82c6004c26b83bd078243f40bd803d0aad05ee3ed87d50aba3a8c90982e91fed00f60bd8163077a0f046cb90fd09ae004c0a28db51faa16fc2e0800f232600f25cecd8514b100f69808dd7009e17042df8f630f2e0f3c32783e7173a14143da87bb0ffe4334631803d053a40827eacdb502f6058c1de83c11b2e43f40a28fd5234148be16482889fab3f54033806b0b92135c29487f89fab3f548d050918f3642427eacfd5244a16841e083bb002a193c1ed91fd245e1a048d9924d271948be90e86911ef6487e5f991e2a43b129c39a4fd58b6a16e40074db582c6135c87e8fd51b6945de12e87809fab1e5c1e0878104ba478a7d5cfd5156d36d66da8163077a135c751817b0782365c87e921f077a135c2ae80b71d46003c25391a107820eec00a83db07ba333c0298f7b25421a4412e903322ed36e63c58ac69b6b058c26b83bd1d4616d400783c11b2e051487e8f630aba02dc0bd91a107820eec1ed83dd00a636d4340823f0b364a147d54db583861a443cc878105d24af40ff8219042a39fa506c79314dd05ee87e8a0d02c60ef41e08d9702f643f434286870cf2168426b8015002605143278db9243a0f9c027805122da4d646eb814d2602124c6da521d828a058c00984d7077a) (q (ReplayFast.packedGroup 6 0x49aa94ec1231e5d1d4e3a981a10d0e4a748d091e309a248b4547529d83421d4c8d084d10d0e1e2c8f18a85245b1e6c46c51c9824600b2449c3f111253a2e12d93b491b30afc2e3875f84b640ea3a9c80303421d7c42788070ea61a143278e8b154e2cb45689249157a23642ec4e8b8ebe068442788070ea61a1432791c90f162b1c1f88b07245a3a2a3afc8030ebe1d4c0d086850c9e4a745968ad1160249248e183f10a1a34125fbcc3917ed4a7632781a10d0a1d4c3af92898f162c3c5838af71016463c94e4e8b960e4b645cf475f8342468426885770a521804279875f007925867458a76903b33945874753834220dc3cb86371ca61ff438f8753007a468426893ab0afe160c650836d2481200e96e8b048cb319644018b2315fe20b4a1f8aba900719647ed943f1fa908164038803103e504c102941d001a002c0078961103a3a1a82ec4d10b020dca7edc82910562bf27eacfd515613aee4158ab49b132a3c40e8a82967313442bb85568fdf0c1c65f8d890f95068675d87ef167206823f7d28903423aec347815f218e1fbc3bb877f09ae13644ab854920ba2a322a4cb590a921b7c97d47efa18e4a240d0815f0e521c9c7438ebb0d1e1fbc86392890342057c75d868f1fb61ca439392f11d0d1fbe7f787ef0b8e509c987d06d261e1562a13d43715194bc68368e93284e2a327edc5811fb5278665e8a8c834327840af8ebb2512068486392f10ab2513454652f1a5123aec34790c716b24bc419993cea5e34a2453992890f262c2a4a4c94912b1068675d868f2512431c97894390ef61dfc26b84d92876255c7ed943d028e06845a35439a18e4a240af92f115c23aec3478a8d28724752a29c35d06be3a1a466c8cd05b951465518a43197e2a4aa27c4a1089d511e0858afaa88316044db52899d765104a238b39a85e2ce494490fea88f431c0af90ff0f0a16049449447150951363cf944719ce3fdc060944b9afe1f6a459c069116551263cf836b1009511e3cf836d100951160348013088a03042af544383f2038c0295441a18e057c87f928b09a2160497892891fde156483680bb00c21fbc2e3505d8e4e41745a386a30ab602c4071913b0fea1f6282ec7d50fea4172a1fc8351ce550f69df84430d6550ee3bd8b590a9226caa1ccfef0f3e50dc4028b4506da28245e6543796b21f44a1ac14b264950ce55c830114e14bc626885810ab24a2483685570162110c5a392f0a863129425083cd00c950be03480670e6550b641f8bb6a85707f414754298fea04026e3c7271b8d509e89f879f20b9509622489b2a21b1e7c8868804a8472a741838ab2a8432d4c0f7833c9e77002c0068f3b1231507e163814705214a7e163929ea2bf110c8af541d86ba0d7c633541b84920ea2944d289136d5066027847d1971505e31489471102314aa0ac8312661504e38f835d100550461b48061270713649c1540fa75a315aa06c46f0abd4eae62b8f7501f647ba9bfc44926fe4eac5a250f9889243e232cc8310e221b5c32c87fca8170d6c546537f8db64dfaa04ca8f132e29d2461c79f11854f4e51393d31425429e3cf90a6a80f00340078918a7bb0d949edc79f04c6429a981d303158d21f62a3887ca73f004c22753919eea272c1468149216144263cf91089d773aec9ee51dd96d21e7c8ee530398a62c12946cadb0a022b028eec06900d61c741b78802994337340078ca0a0ff0dac3ff4ebb9d76057a7efc5c11b65365e1b386e700c532463cf8c90936f13442ac91ef09f513d629884f491b70d949cf46598cb22d6464e48ab8c26112c6cb47f98efa022a32cc04d0e221dd484f81ef193d14760058976886f01349c8423b8ef20a2a102c35f0b82200a101c4d7136d057e0af91ba834f2d9c68b86fb0c4e08143a4415f834e057c1018b09101e2c2a101c15f100e431c0d387851646205c40a8abb15fe15ec608928c82bf431c0d3868f03021a3432790ff0b0210dc5848b0516161bdc94594050a3a477442c8b0706f60cb43ed86bd0cb226344c5898f1286252c68b8b4f0d3a1d24101811f03c208ec455815e8cb32c1c8c78d928a3b10dc87f84d1034e1a34863858116164a2ca028b051612149c7798f010a3a212c3fc8095007a11ec1ed8ab31fbe1ba415b81c72086145c1a18658886f431c87f81a70d1e0604346864f0a661e143c98b15164629cc37b907f15fe477458e86bf280a21641bd93db131a262c4c789431296345c9819041170a39843a4874709060ee410181e10476236c21b53dba7b62c72a02c58109a21f643ea83231e5611ec23893f3a5ee3dd28eec5811fba216419687db168e1b7c8ee507f8f0a43fc0d3868d218e1e4c539868f0a4e3bcc7808097007a11ec9f986e9029643bc546451da7e63b9c026907f1566477496c82b70a3a2b6246dc8db1189225e44b8b9ea8072d1c2c3940196ae1f629ffc4f727ae3a6c8ab53fd839641429fdc1b517094fe605f8064a7ef0d2470053f58896018a4b7c4a10e6d09d605b896f04e94ac6163832d0b022d642c3814b25614e964258cac834341b402793bf066a0a2414781a1012203847ec855b0c2a1aac099507f8af6013c9df8335009a097405b916704ea4e9410e81d30b6a16e483f53f38af62d1c01e87db0af63f7479587cf098648aa9f8c4cb08493fbe7f78fdca1f326cc87c53efa796) (ReplayFast.packedGroup 6 0x3fc964514584be4732887c79f228932ce3088cb2a1171e7c88740098a1a0022825c4d121153c4e3ce8f129fd7096c825439f873e3faa990c58127ad3f567ed8fd49fd31dec7f45237857648da878c4a308013dbe3cd90f09e6701ac799445b88b63dba80ac79d20290ba61749320a24b1fec892501f83fa407a42ec87910ee2ceca4c885ca93701cc03a838ca9331beca1bc15d0c4d4d1e2d48d92a53b0db46504f85811e0e2270fd25b1e1a468470f8fef29360afc12d8d6f1f0a50dc2ac8557290e110c795828a9c3f496c70f8f0d0f360afc12d8d6f0ab2155c3c094870796185c093828ca3f711c43744e1f9c3e52848d0949929361f442c385611086211440391fb268e29e414d850b25394d1e3cd82bf04b635bc3c0828b187e026a94ecd83132233f454185a90bb6042c53d51fb908621144038b0f16322c9ca138651152250dc94e4e1fa94246842b08843108a201ca4c949b0a164a9c14d934723f6142c95393470f2a387a9a3ca6914c24d1c2d48986a94306847869093a15e496a24ac57b1cc632b43ea81fd212635d424a8336a93f1dcc6e184c6a93b29a4530881914ed526e8d081a10f2e20bc3df949924b63fbc16482bf28a951f6a3e8a70a9334684a4bd46924b55256a4a86630cb62952a4acacd0cba291aa49c78f1659524632d8eeea91f1e5c41d87be9a6b12d469a548da63a28a435c4e1f95ae2ab45728e1f14c9522e71a8c24a91322cc40254438e52404272ac78f1ca942be3cd82bf0f7d17f612781b10366048c8578151076607ec2fe51c9858a29fa797d48705160a348b694429adf096c26c84d71e5e47246b754878102038404d548588fa11d43b9432b865603bc11d48558cc6293a3a9d1c3231906860d0875310aa13446a985810f6a13dc62b84f301c200f45a3936c90ab215492d548395f220b455a54818f262bdaa3fc793156551f6530882d14d151ee54e94798f26297aa3bca6b0d7e29baa3aca6b147e36145305473859e513e29787c0a1d3004c26c944f0abd320e4bf87911231215642a8753034220bc31b8d4928d23fbc63484a119061614a388f2b28e643a49929454a8e71d4c0d08855105e51a47f78d490c6e31a42508c8328e21e5ca32929328a9320e41786370faa35fc64154718b0a2d64795941983f61f5a24ac0e301d235742ad84950c0d4cae3ca8a62a12732b42bd8bf9179e2dc423b932b19713b6671a8c0290ab215492d4b4b9ac229aa43dcae515ae206455648558ea606843278e6310f6424c5a5868b150e51a476c90e910a92d2e43d8b4b150d424e43d81a121261d4a43dc87b25632b6c8bfc7911609398e421857b195a1f54795847108ee4caca0c48559cc64aa442a50e9908a4ac46084ed9a1263fbc7df8807108638e442a8ac7161e463c66f485595221bdc76c8a9510aa2a6a76cc6f71c72360c4c68943251a29f447c83d51db1424ea348a8a9d23210c7f7487b83422d2c165868b0ea651a432790931d2245fc43d88430af643a41b9487b9cc64aa443d941d23cd45fe7488b4b03421d4c849868b1fde201c4218e3922fe2b1c58792d911262bda8bfc75303423fbc421868b0c9e479c8bf8a97152a2a6c2d48c6ea2ff3fbc421880721261bdc8bf85d928df26344a1946d9872189a915d22b277d45fe37b8aab10aa2ac2748c1a10ea651a458481a10ea651a48bf4c83a3e632e25a5c1a10ea651a43488c831516519474892a916953a46421852d195a3a447955465a49a21141648bf9065a30445ac8d8183f64284a328288990736040d0875328d21a448499413255251b464154139086504aa36d469284e424c327929da53a2aa454e8a4315362a8454985a928d708e435f8d98a53b460494e8a490f22293a94ed46b161e4b6494e8af6a8d7479c1a3946b15f6372635f8dc8a8d70d1c94ed1b50bb1460655987911559320e0d0875321263604a34864f15462c9c55c829b0bb226344a18c391905424e12d82bf249a2114608847d206207ec5ac4d8183421d4ca348fef1f7e201c3db884323023e145a5ca79150629ec5208a8516962a4437b85a91df12d2e542864f0da21b3c5488a7f134a281c37b8d810bb216a428390931a0a26440ac83f319fa2d2a7c2d46904b648b43bd84d909ae3e147ec86dd253a40c2a34c84110d22d6486c47538ea6200aa33c78b16095196041809aa3b729c45348a6323b2476c537546380162462a30cb250dee2cb2a2fcb090dee2c3a98ac0692629517623e86ec8ea71d4c8f1545b80c201940318ca0a8ab1e5ca2a545989da0a42966d3b304c2025496690b0a8af080ca228404a8ab18dc3fe88b318d1350e1648d42a7e300bc03293f08ea71d4c920542785361bc45905289857e1e6c81d475384b606843cd91a109a21d4c9448781284e1b9401e8437289a185c0968b94a89b511489c8bf2a84f096c3cd84d10b8e48b460c868b25ae509c3da84f9012a50fe0168b94a84f1e6c31b87fd0e4e501a944c25b057e1e6c26894270dca00f4a1e92890a5643c427984f9180e15fc42b91f120754a26a1386e5007a50f43279289236550f62688577287314a4279542784b60afc3cd84d10b8e48b460c868b25ae3eb49d980952162052c935541d972a2fcc0aa834324fa2d3aa09c52d180d501e1b68c6317293e167c28b94a76b002ca0352f190762eda96ec135011a))) (q (q (ReplayFast.packedGroup 6 0x365c5b9946519e637a6a5294dc99e7365c006920329712dce4178fee856b240c92d82b50ef6184c30a82752341231e037814d03f24142256c2cb2982513a13ac25d064609d49fe8db1005a018c030907284eb2d6402d86dd04e90ad6481925b056a46840e9801104ba0c8c821914505f602dc5a3849325764fa215ac90324b60974a1f94e7056a12b4147948705f630740e581d106ee33cc03480611dba1cdc048915f00a512b6819831f088633cc7d684d9017e2dcc2af8fa911dd0ad6481825d056a053403781fb03f24aec17a42b592060974165814b19e63eb426c80bf16e60ad44638fa90b9223bc256844320652dce376945d16e5231e05f84d904ba43dc9c1855f05c6110c463828a99e7112c26b8cf30dda517423d906d1d4637a42e44cf389ae112c6799393263a4ad466254e784ba50fc1918fef29ce3e5414487af290e1e048388c0b09b2489c0308376a9cf0974a1f94e7029a07ec95d8db0a9cf0c8c12e82cb02960a2c5ac805b290e1b7413a8c0b09ae489c76e8376a87f1e6c75c9071287d50462e09410a9cb2c5c5928ad1177a2c7aa71cbbd15555386a4391d6a9bf08e46cc4f8d8a9a0be246bc65b1f1917562b0838507160bfc2ea88d70fb55376502800f2022058c63654db9e3a075aa6bc4b529ad53663cd8263053d535e803874e8ea7215c3a993f1151d352e1f88d4aa9ab17041b48800a9a720dc8238a82a9a320dc8238a8ea7ef20b4156810b0bbe1d141c6838b06160c349fb54cf8e9234b41c64107820e176aa64c98d12ba24b4a6485dea99b1b4462054cb8da23802a64c7eb06fe1d3a67ac79b04c632a25dec6f1096a2ef432d8cf49f93098c7e454c79a9a1d1c3788a52a98b08c43a453978faa4e5c3eb4f8186d252e26cbcd9704d602fc7c054b9817a3d64a52546386ce480c1b4800f28c5529603385c12822525e22581449b2f1ca40e88d970c26112c35d54658b7e3e9c2248727170e48c4919855f1a36517417886b6a8a7346ca2e5427858a0a8264ac79b04c60a8464a82a6a7a30a8415382c502f14ac63f387e306861bbc37350718c2641c27ddce1f0b7216d4a1382c910a21e6c77d825b176a0a7c2f78fbb26810b9e1738a5f122a514c53c4915a6be2a9a173d2b124b6387c2db85a1122a4684a34857b10861f543ec8fdd1afe3cac23b82e705364f44a29c8430af61f647958b711fba387c2dc879b057e35bca5653d1a6021fb44c6888527a229f42968f1685cf2c3c593865105ce504c5484ef9951e203453d49159c3e16dc2d08aad15ca2b641a391a128d215ec42187d515be1af440b86f7122a3be41f88a49295e2b0241ec83d28ca394c6af94532949519641e88011ca6514a481d0ff1d1a240a60fcc1f0fcd3a36746925aa84f51948c34e8da8ca4682481ce1f1ac2240c5368e8d244635cc5f98a869d1b2b6c5368e1f0f2e16fc2e08a21150e0dac84882230ffe20bc3c68b169207387c6b08e8d14be29e493b8e1f0b7e1704a4b8902a4ef488c6b98bf29d1b3584a5c8f0d1c3e49dc9118d731d1a4aa42d09427298a2fcc53b8a6914c228fc1a391b52691531674692771c3e488c6b9942725522fcc9118d73058a168453b8a61068e0a740aa807f1695509e5f98a70a3ef47dc53d5277a84e49da88bc36b222d509e3cb882f186a496ca138fef04b60afc2438d6f28e21e049b087d9187e03b404d5427905e1e5ca1354c395062a2c4168a7aa9830b2c34587bea4ef387c2e085bf24ee1e3453a8c67292f0dac5f951358fee44d49a04e8d9c3e3a34a4b92231ae63ed45f992769d1b387c2df85c1298251a474694a714b953067da8e1f0b7e170493b94bfa94e28145ca54a78f2e0daca5354b99c3e358453294b9244635cc5f98a7ea97b055484854bba15e29faa5cce1f0f2e16fc2e094a129722b8c4178a7f06d6424411187fea9731e2c56c54b786d629faa5ac2cd0d161f12a59c0b501e552c632d8500a95f4fc453f45fd859a17f47b24d018ee234043b553f18f364fc263ac35d18e952b62ae8ce71fed52ae161835b268152a63cb835d294d5286005800f2941529e41b94a58e3e1ffaa51c00b001e003449154a1801a25faa4cc6f115b9509e162944f27e31a2c82253d78026005413653ad88ee132a8ffc7df23fd4b7e94d92de9b8f02ec6e353618f364d8266bc01119ad186e290861a8747210c1d152e984d64ba268ac5811a29150e4138542a00b03fc80247d38fa636929c2c6550a01479630991e4a61b1cec9864cb38f4232ca7f5c3211fd54be642388691aee4362429c7210f2e20e43fe85b70c1a16ec3ff80ff141239fc508821d0d7647e42388f5e81af208406b45fd90a617f23f7c8230fdd09d613a8052a5bf1f7c97c51db8c42476a449c50d1125486601193f0a17b202c90c4dc79b8e4b7a66bd0bd018d186e416861a874714a41d145198a32335a984c5812759069e32881a6a5d31df49c251d784ba4c2268ad2e926410e9e1d38d14a28718448eb500580ce450a3e9c7d320090f4e40a83d2a15701448554f1984ba3c6279dc00f1e754dfe2df937ea3bb20c48ee4b41a4622d029ddc65727753ff60288ffca6db13c49b64edd81fe3b728f2c77b23c94ce626b9338a133005484c4d4f8ac6353a630c2d318c1365e3948d968ec709243b1530d8c42509a964c7a126193b3e767906ca39b) (ReplayFast.packedGroup 6 0x283454594712351539e3c98b0ea8e31bcc78d94712972463ca7346e796c61c8c83686e700c915562aa91a0a903192432182230e694fa63c68c668aab387c2aa93878c1a4e1c2c28b4d19054e1e70f8b63190541361fd90988aab15547f4d51b1c3d39de39a8f7a9b0f1bcc56e4b6f9cee2c0a2aacd871c3e1e645b18b6f0aaa19fc826877f09ae4df46b087350afa3fa417a83252086054a6b0c64502e204a49c390b48aab387c3cc8b6f16c6361c26694810efe135c20083e326fa544439a8d610afa3fa42aa94a520864fa2a88c7991cfe0b840949386a903546470f537ba90229a26c3ce1f0d0254446c3877b0c1e184430693710b0a468c2658b4d005e008c213537196c6155c93d802f004611ac2134d87aa22387c34087991b0e2d6497787811f1a4ba41fd95170c9205ac0a24f8d8b0a43145ac8587168e072c7c64d879c3e361c340879916c62dbc82684d726fa059c322873500ce4dc48bc504d8f02155c2ac951525d12dbe5b7877f22ce1b7422187db209a156a5b7c78126f62dbc36f87da9b0f0b146c355119c3e54443068c83169a16145b14c838c22183c64155119c3e5444a8dcb5925de54669628f0caa2f2d641e1854d0c862db439a42f3968e0bcaa88c6810f322d8ca8884d70aae1564a8ac3c3017a544e3248c630c85544634087990802237493e54f789ae0054836927aa807128424e8642a70319142528648a4fb100401686489d1b1e449da4e1f856a09042db89271c3d33061b4836729b90b9e1628cc084830ad412082e69b973a341454241856a49f44288dcb048214b477d9240923b3e0c48e8376a4fb0ad493e93812482210c2bd83230fb14e3e32e8cbea70349f415a82412826468297ac43f08fd49f615a824124fa3ed2959ca7b102e2a2a93ec52d108615ec3ec8327218a130c78b4be78f3653da5e3c26b178d090615a824105cd21565f38855158d28365068b06a4a316d42dc86a08bfb1a1c01a85fc8483090415a901d23413eee12e8c1d05ea02dc05f806f0925215642a8b048d431a849da4d618afa4e042ac491d842e1dc22becb63039a070c9c7806284830ad412082e79ac20b9c7dd92508af31e2c5534241856a49f42da85b9123a21442f792b30bd215e42be9011048236d2959c2b524fa16d42dc891d0bde21444cc92409ebb0b3497a45ef90a23bec1a782c30bde0ec4a6c82152681247615a927d0b6a24742a3857b0afa490413194031e39247678691a11eba49f42d0918905360ad42dc85b510861f643ea83270646431423884771e2e141448e913b292a4acc6889364a5672b3440b8aaaa277098c3cd82c519ea2824150491d864616848c482630f360ad42dc85b5123a157417282a722760554a4a91ad141a34a49b14f5d84c61e6c15a927d0b6a41c4a1f940325661ac430a8f5ca87f210c95d491d89ae136499c8343248a2472959c2b524fa16e42da8263199e3ae483892b2a5e700d40d952e58f36490293ec2b5124f4bcc8d049238f222c3a48ec9271246005c48e893307e2196c93e52b38efe4b949228361287e4acaa87c06700d2525a979c8430af632b49cb8999064e431423b8b710c0e4bcc08954ad8fb20cbc8fd94aca513091c1ab9288aa1b013c02686ec813b02749f14b51939228ac5a8550b9382288c5a85509859a213c34387be8fa721143e98998a7c74f8c17d47698ee61da410c8250aa0f261c3f355059082540e9cb901b0b0e2e82a80c6c714dd3ace1348eb2a9ff21048234473885610a423984caa57b4af456b54f3a9e62adaa7ec79115ed53e6a7c8b94a9f72a547c78a42a9f328245f94a05940a0952a7bc2c51e715256a4a8b1314a219d456454f583ae0be26b6c55f1ada1562a79cafb288e39142ef54f195662bdc5848b07158e042c25a8c42a9df155c2548585099d338614d9333131a263c4a18d1719c22ad4a76d4e1162153ae55a8d29156d419e35e87cf20cd53a657d8b1b1596186c52954e797e22bdc5848b07158e293c65d8cf71f1d33061318361198149f693e8c96a9c32c4c52894df8d7e3612a5cc79314b952963ed847f218951c63c88ab2a8d351dc5385465950a2a2435f8a8a9887177c6218d92813b03b404e544f951229ec54594df1481500e1b0836324c94ff60fc8152a7d307ec0a95393843206c298ec1fd06814aeea019396a56b00b41514f8d9f1a4b0a944c3b1075603a408a4e8d80de521c17d4ddb9bb601ba15ace8d0569268e587945f1345457e1aa883b063a26642c29069a20a1f4a7d1cbb915113a3e3cd8b738586313a15ad25b16e60ad2283c797106e35aa256cab7288e41a215ac90324b60ad4256850723412e763788a888a0f0974191882f0fae1f646bf8b5928e207c48288492895b0ad492d92a90a0e48e47d184ad23fa482c14d85a90fc6263c68b878d157a2c345ce8b248ea700442c38b590292124a283cf0d0a0e496c4818323057e1e6c6b789f88a0f3a3c8d044ad9f4648e442b92a9095a1e6c2838a910b524c6a283c507131a22143c68752a1ef2bdc57e8afb1b922932747c90324b60ad474790f71e19457614d87eaa1ef09749444e8f92060c8c12e82cb23960a2c0a594e099e7097430a81d319e64574389800d017a0bec7479032a0e707ac3f14fa986c62fca679c71503a2457215ad25b056a2dcea3491a0856b240c92d82b50f2e)) (q (ReplayFast.packedGroup 6 0xf8c70f82e90c1a1844307877d05da1e642e492231a8e128c25380bf24f2191c2f88177059a2e247a183951a36546204ec3e31c3e0ba4308877d0ef60bb42da88510bde2e248a580bf118e002c045801b01390f8e70f82e907c616e4641863b05da488c93c82e90efa387c3068c830c220bb4911862f172a1e647da8b59064a41446d791c5272d18ee70f82e90b7217ce64180bf0c1a18443be82ed24460ddc2f845b985da16d470f83e30d02193c174877d0b4216e405f800b27c64684421857b218a178e5b88bfc8b7318443078a25120a005c499891912f208e435f88171b310f8e17685b91b5216e470f82e90c1a1844307877d05da1e641f1806b094e019432380bf24f217c41bb816d052e231c3df88570fa253622dcce1f05d21834308860f05da16d419d840107c70f8c50494530c8d0f8e1f190b50c8e018c10d8bc687c7487410f8bc700c50cee70f879905da0ba42f585e30b6a1834308860f0efa14b43de87c310860cec31d802f216a02fc5fe93e31afa113c216902b1ba10cee215842300460cec5fe42e99c3e1e6417483e30cf254145d28fb48ab7019c030826b0be1154661e800c848f1c6c1238c011b4e17cc6da43e385da0f8c70f80ff017a0ba43738b431f690f8e17482ed1c3e16e41f184d709b215446a3855b0b9115462a884d70efe387c2da885122c22e2491386a100360c5c03782fa87c7387c17485b91f7e0f8a2dcc2e905da387c3cc91a10dce125c1a783510a8e49d490e940d09463dec2a542e9a5de0ba22a5c4a3094e190a174c2ed1c3e1e6483a92cb05d2005413491b90aa2458403380ff1eb21cd46b08f3f2a210ba670f87990a964b2c17682e909ae4df4a1f8d4685d3387c3cc854b259641d417685a1199e0ba403385b9017a03fc03092a918261cd45d38f7b0cfe0fa44b3920098273e346094ba78a96333c176907505d216e49548e1f0f324b2c03085a129020fa41fd83c31c723a8c2b0896716062c9c71e8ad292cf38e45d342e985da0ba4a1f85c885d3387c176879925961e049be85c9108615ec65690c505d210fc2ae454ba0ea0bb470f87990a961dfc26b855112ce458403380ff05fa3d6409487351e8145863cc800d039a0bf42c382250cfe48524b3c54b09b2135c8b08966a9b709a48dc538b8436087c73f45f1a9b60bf210ac219042a19122f5c5eb0be21ef22f3c21b043e19122f1c5e30bce1ef283ac2ed1c3e1e64035938b0946129c321868120ea1e0466781aca0eb01ac034877f246215440b99074aa33075c828551794e254563c98b089b0f361c56f54ef959a1bcc56549279cde2c3a176c92705d9458626b84d922c127764ef844b13b92d3605f8b4d16c50bb697782ec9ba7374c6ae8dd1809e37422a5ce1f07c72d047da42ed9c3e0bb4035854b0ef6183c308860d00ca02fc5b1855f08de0f8c2cfcd1b0b3e075c078905087c70bb42a5877b1c3e18443078065017e157c24e84a116c611bc306877d00d601a41f1879916b243148288daf03da36949cb837729b218bc8e254d98c8e0a5c144925aa94b1afc52a455b8892156a9cdc6f31ced152e2a591a08ab71c8c5c3454ba73609a470f87990f02156c24b854b2819156e1f1939b1c3e1e64134878105da01ac034837702e64e04a38855b05ca152c8e287d88ab750342ad547189421274659540d84d216145ac90c5274f071c17d539b87c60bb470f879924624b2c3c0939b00c92d36a068b4c85db0bb48d0538789ae13647dd4587aa2628245be864485db387c9c383e31c3e1e6496582ed002a09a492291b90b0e514c9d386810cfe10041708e7f06a602f409492a905f60c8ca8a53a787c6387c17682692372161ca2987990c8a28241a980bd274d514e1128734a74f387c1f182ed04d246e42c39245068604a417d90c50b0a156c2178a91150a4aa45458a89213b1bcc35f8e778d364e9c3f2458784d242742a481d30fb60bec05b8b4685db1e64965945305da1dfc26b922726fa00b40308fbf257647141bb42ed8f324b2ca298781199e0bbc2ac855f0b0e0bb49be83c31cee0894179c2211cfd0bb61768fbf05e6427c0308f82a597136496554538f323eec26b87811b820bbc2c3855f05e60f0ca4043e387c64bbea8291a0a5d3183c903c6111f593fa608c81009f7700b401786489b83155c2ac80bd2a260f0c0174b3f87fe2cfa1f1ce1f07c61b9c8d04b4184ba2e02373c7d30aab21145c44497908a26621f1ce1f0aaa0f8c3be860f0c22019405f938316c63c745ac43e38aaa01ac0348e1f0f320f8c33f83fd142a126c24b86e727062d0400a88dd005240a25a0d231198a2d02373cfe9092f155470f879900d601a41f1867f142a126c1fe8b63092e01944cd88dd20520f9423d920687cf52e454243e38aaa0f8c8d08e1f0dce01ac03487990b0a2d641f392ef0f0209a413592e928620ffc99194ee8dcf37047c6945287c7155424b83e32341125e035806909ae4c8c2ab43e39c3e15543738b6325d201941f19517092e1274a52855b28e20c8c8a28fbaa8e31af41f492a928e2193c34086392a321f643db94d91522513e54185a9289d51c63cc938102ce05cc5488e39255251c48de8ba78a062e9c6ee5471a8e22a22a8bcb630aaa019470f88dd2a2e0c8c7dd5519864a0bac64d55178aaa2d8c70f86e700ca266c46e92a92a2b) (ReplayFast.packedGroup 6 0x24fe26887970b8e0e642e087fb06de087449f897713eb3b7c17886b692ef080c9d98062927f42c42a289d709da1adc3be81fb28551dbe3cb82ef11fa1704729876f0eae53723b7c79705de1c443ff88fd0b82394c998876f06d649923b7c2ef11fa16dc68987970e221ffc7299331073231d410e82170ede1b6c178843723c50bc676f8cb70d750bbe1cc879709a227d4034806b0b7e394c31b87fd20ba2df4377849b0942155c2af90b10aee24fc1b282ef05ca0bc490587811a4235849148e9b190614ac4bb94e51601358616593ca9a434174372825703fe049c30b80331a4214ac5c14d21900648a49058a8f292a348261ecab9187a2ada690ca7d2326346e5a48b1b177a2a2a49fc9f50b7e41741cc87971ca613443fe84a10aae15dc91486ef28aa068485787bd0f7e14ac162949512ee2c9455e8a5915a22c0491e893f1f1d27d63cb89f51a361ccc3fe87ff0b8234843cb94dc9a430e645048d5306de319c5ca8e549a37344c99889f51a36411c3cb8d2110021ffc2d085c10dde2884a518e890a2a0fc43318d049a430db463394bf1a4134c61b787fb01f6157c6b68013002a0f2c6984c758f2e2dec3ff85c106dd27d663a89f52662529c9204d1ba6624902687c7cb0f16508a662ccb7007931d62688577287a16dc92749f58f2e27d43ff836b06ce31d46a9879709a230fc3c089e9010635846414cad800a4c82641c7bd09a23b446a584f893eb1bbc112821f13ea2f1c90f8c75a4822f1e2688581280a1f64002886309f527d63cb8399178e354c61f89e91d7227d46568bb78a561a2c3de49f59aa60b3c3e0852b245229e45478a8b15121b0461e830713ea2eda61ecab529c62ac25dbd49515121b045db8a5115f22ad411c810b299d2ede544949515064ae44ae8d7114f90e6641d8399176e2fb62df8c46976f20ec1cc87671752346c808476786ba43321cccc83073230f441d87970ece16fc79e8bb70ffa06843938bdd1b4d1d9e3b38bed175220ec3cb800b18ea30fa4bbd33d0f1e476a3b3cba910761e5c26887670b7e3cf46d4476792ee2fb46418399187a2ea441d87971a3640441ae8cc50ffe00cc10c90631b6a14ac23987671a1d36d63488bdd1959320e41d915f1cb925de5f686150c26019468d8976873315dc29485b71ec60e645cb4bed975220ec3cb84d10f022fb40088269190600342df8da98ffa12846994c838f2e20ec5d48bed190613443c082691aa6097c1328011187a0d747b187ff043236a470c8098990731d400685bf19092fb63cb84d10f022ea441d8c83010e2fb46da85bf1e6e1ff42bf90e89b6b13443cb883b1752320c3c0808717da09ac6a980831d7227a40098c3d001635b41ae85b70ffe08646d4cd0f1b4f1ef46b0c52b1959343e2688d0f1a971b9401e4d0f89f613e47f38d0e97db31d400585bf17d9320e5d4879709a2320c2df8065088a3cf46994c838f2e2ea441d8d1b190631d48084d478a2219746a54d1b975220ec3cb835b05864c2c3ff4c839752320c1668b9720223316166883b0f2e0d747ae824510020ec40748df699071e5c2688781187a2ea441d901106ba018c7b18c830d222f74136915f195b2a3c54293630f26476a641c3db0a56350c89b4c3d975220ec3cb8e5329525424006800f00161b9c4bb8c138f2e0d6c1618e0e8dcf19e43734ba9907617041af8636974f09845c048cf8e4a233a5a1c4012a2525fe0b682c52135259e42187bc892b210c24a4933952a2a8c33a8a42923b500c1e1951292334684748925a920b1c9435d48c78abe155c0729444813b387c3cc801b013a01a42e08369017a535479e91531ec620bc463826905ee374c1908fe8918f02f41b485c100ce01a4a0885f109ae09742ac8dd31a3653d2373c717216918ee1b2899a8be716fca6e45efa9d22ada2cfcabd14b22b4430d8b008877005400684010e5a2ea204ec01b013a387c2df85eb06ce433441791a087c71844134800d24061cb46b042ed8e5a018c1fd8b74813b027400d8e1f0b7210ec176859f07c600322cfce1f013a10ec00d85b90b3e183c316897f00ca35249f4459f813a10ec70f801b0b72167c2f5ce8d2941167e00d8e1f0e5648c40328b3f1a92331221dce1f003616e400884d9017e2d8c005855f0e56112421d8d490b3d16e61b38f1285db0bb40068e1f00360f8e3958d4923410bb600d8e1f0f320ba4307897f00c6019474642e99f76084c2c38f13001d084e39583ff0c85027600d8f631c3e16dc41c8c470f32330200dce1f05da0ba430786110c1a006c05e80ff0ab5006e70f801b0cf20274109833b909e2ee2109c213013a006ca828e1f0cf20ba430686110c1e1df417685c92446351c2518499094e02fc93c86470be2346c0b682511d02091e80f876c8427027470f801b0cf20ba430782ed0b6a21342f790af06764944200871b02ea191a04ece1f003619e4174861105da1e6404e8213109e54243de85c9244614bc0bb90b88427027470f85f305d1027670f801b0cf20bb43cc884d013a2e941239250813b387c3cc82ed003619e42f5884d0b6a247404e800b178e084c600409d9c3e452c174401b9c3e0ba430686110c1e1df43cc83e300360d3c16192c9256a02fc2f8401b9c3e16e4340809d07c60ba430686110c1e0bb49118d47118e006c7da924d063a36bc82845b9813a)))) (q (q (ReplayFast.packedGroup 6 0x32fc76643399302345c91486e52416095c19c8da7002a18443778e288edf1e5c1cc80a102fa370426889b70b0615fc3b74dc18e5652223b7c79719421cb478987fd04421ed432385870c1e10023abc797106e3882100c399014200d42df85c1140a16841338b9702fa1e5c2688bf104021f0499084f3100e482c2b08a8b040736cc687820313062ac44758aaa8407343c54189811306345c67e82030472321c53e42018732028401a85bf0b8228143cb843b0b42099c5cb8757086e273c6eb8da900c60804417940484030284307872d040214140be83990f2e13446e087b5219a088473f83c30edd370630784d1123a1dbe2ae85612162077c53d922924162a2c3b78db38b3e2c323b7cd0f1506260c67e80010bb6175c0848e008eaf17cc3b742678142099c2df85c11b661d5c3734db384ce0e6405080350b7e170450284d129b62e5c6d98b41139e183c0318da89b6717042df80a107321e5c2688db304d602fc005808b27c61cb41b380930ffe3c747c44db389a20284a6d83991b520d9c2f990cc9b5317042df85a11ae24ed450c8f111d1236cca514a058f2e1a043df88370fe628140b58f25080b191c30790f085d31c5c5bd426782fa00d413382e909a202842028b41139e452a202c4050be720bc8f14405814216e43cb8bed29aa1a82174c0a10b722e5c1cc879709a21a043df883704aa059c202802d05d2183c10985831b811016268826b017e2d8c276808a85d300b430782e906d202f47f44267814213447be932104ce2d044e792e884cf4c848b9817d81421e5c2688db502fa18343908b5f1d72333c4ef844b1bda26cc64894a7216220bc4f393f282fb05f405084d104ce3b7c20285f30b7e17049258da9009e15fc82593171b9a1ee45be4da987c201ec6b8872d1d3d17ce76f87971a424b5c30788c722721e0440082950f6e1922202cedf09a202846da8797199e183c03d92d70afe16fc2e08bfd00c65372133c2bf058a13440508db5073250f420282670f722fb45be85f30b4217046b8800b14323c4474494a3276a1b9c6d945f381422df45f6879709a236a44008051009a4a72133c4d1014236d40a78797264213cc27c91370afe3a6c13385f30b7e17040058dbf86d63e6a2f9c013073213446b690e900d62dec0ee82570dca49a2202c2bf01421e5c1b28263080a1ee45f694d516fa5372202c4d1264213cc89b887d270505f626880a1080a2e5c6da83990f2e05f476f936d0be613ac2ab8ea3246636fc92587bf2a261fdc71145f39d3a1f0c7688d4a82fb13440508405006a2e5c6da83990f2e17cc0be85bf0b8236fc3df87f70fe64d040ba8e83259136fe2e085bf0b421a0433c87b516fa35c450c8f111d12528c9da800b1b67186c00b4b7d86d643320bec4d1014236d41cc879721c205f43df882f106e1b9460482570672096c21b89cf289a4ad219cc3391b6636a22f9c0a10f2e13443e18b7d0be616fc2e094f9226d36d613291b89b67077491f4da797e230fe3a494750f263b4a604c16d04a905f605087970f6a2fb440087fd227205f41b6940700163fd25bec0a10f2e13443e189eb0be644dc12d944d23724ad22f9c2671d7218bc15144058f2e3022101ca4d1e62291a050c5f3014220bc3cb84d104063dbc61f88d923c5100e79084728407080c050882f0be60afc8f14203987e13443cb85f31d6a02844178837080616fc3f98da7080a236410189e71b7d080e1018dbe88071e5c05088370be613444178c3f1b6636d43e18eb516fa100c46c8da9009a515c6dfd2631fe9100e3cb80a1106e17cc268882f1b6636d43e18b7d1d6a100c12d92cd18324ad25bec4d125ae13ac8364403873217cc3cb80a1106e13444178db31b6a00d441c8da900a201342679457080636fc6e98b7d227e0a826e9c36d06d628126dac6911b4e06826d9c3651b2e3acc7d38de89b5313449d44c0986ca302261fc0a1105e30fc8f14da78b7e170489a4c3f8be61e5c268825b057e1e0461f8b95025a00b41e5903b02d20f0421b8d71289a4fbc2ab4d718b7e17040074d2187764b5a641c4d10b7e1c9c22490f90abe184c9fc4c23802600541368c1896fb20140d089771f4e12842af8ce71a6525de5028c63272508fe0e2823f044d17ce05082ef905e4902149c52b184502863cb82ef014217cc6a9829319220b143df81a10b7e170493245f38f2e17cc177493f99fe177a149cd530526478a3b7cd5323c50a4e6a980a10ede0bbc1cc879709a2171ca6082cb11061f045cb864f034248a42df85c1080a24fc3ff86ef0e52319c510800b001e528c7888f3b1692005a050c2ef0f2e0284648829329aa0d944bb429389a21e5c17780a1245a32446a9829310023e9c7ef42938f2e48b4648836d16fa1ff40d087270f7e002c14993691a652df61b685bf1b6502863cb82ef014217ce6cb94d50be625de7d394dc8be7365ca6a89770be61ff24bbc727198102863cb80a10a5216dc0d087bc814302846a9917281430bbc3cb8977006602824bbc8010ffe3e9c2e094428143134417787970b8e354c3b78399116625dc29587bd034217043fd836f043a028427984f713ce4972050d0b10afe15144eb84cb0d6e1df48318425203e07ec0504977873222cc202876f05de0e643cb84d10d221ef449f87fd1d9e1ca496b836f27564abc07d84ed23c9) (q (ReplayFast.packedGroup 6 0x17042df94dd004616dc2688367219a34bc858857f0b02151c0e1926710b500be3ce84d1005e3b7c0a285bf0b820e642a8924b0e2e544c85a8b7500f6018c05f904a828b16e496b8edf042605121ccc02f0f3a008c2df85c11afa0f8c92595130c1e32dc4c08bfd00c642d43f987d5218d0ce627090c684271e743078212805f00bc1cc85b9004613442bb8bd30aae2d8c05e93230672113c863883316e10ce63ce83388733008c9b982f88673500c308933e85f3008c86340a18a6244da017c79d004616fc2e085b7005e1c5c19c90b50fee02840be42f3963a2c2c3638b28848f19ac3368a46814342c42bf85470386090c263824705f100be2e085bf0f3a028401794dd0e5a05d4202864481430284100c0230b6e05f62688d2e81430d543ce85bf0b820f8c858857f0a8e21f4933877d04d6070c6b8927c805f16dc011937300461e742df85c107c616dc42d83390e5a35c428e40238f2e05f429580a10cfe1ef441784d1004618343908b5f0c8619141fd812b005a27a48f14023805e02840be8ec50cfe0e643cb82f300461cac6e090b7052e2012011c2f302fa0284268852b0f2e19fc3de882f1a26482c0178839100e3b141cc820107b64db46b684f7014e158401180bb0016438478983430ede2a3c687935f12f60c1c46640238a56134433f80232372097c8f142f382fa0284268852b0f2e19fc3de882f1a2600bc41c8ec5073216fc2e087f3216a08041ed82f300c618448dc812b0c890bce29584d10cfe3b14100936d09ee151c17987f989fe478a3b7d20915790bce33f8ec50ff242d432289e902d60b3a100c52b09a213cc2bf84cb085a40ac8f1402f8f2e05f429580a10cfe1ef441c8d131d8a1344a6d82f3040216e401780690e560ff485b8a1522122dd40bb877d26e201940cf80bf085213c4045402f89a22d34011c76f07b6008c01784728edf1344279857f2432132c1fd842284030bcc26880a129b61e5c0be852b0cfe1ef42df85c10fee1fcc85a82ed04d602fc43e915709e505f605083990f2e13440be82010c1a1c8417989eb0b7e17043b78a1124964e2c17886b493d71c84306879722a63704767840116aa190c8a182211ef51dbe10082f3014213445af87210c1a1e5c2df85c113ae10ec50884fb25ee020c9fa42f3814213445af87210c1a1e5c7598d9704d6320c4ef8d71292d080e2df85c1168508060be80a107321e5c3b782f30ede080c100817d01421e5c2688d3513d6348496b8013002a183c3c09099059609b24f5c201040634d43b78edf02fa02841cc87970b7e17049259513130201ec8ab9317009e1ee46e6872d06dd1dbe050876f1f2e080c76f820101421e5c2688d3513d616e496b860f042605124f5c201040634d43b784d10142536c76f87970b7e1704925898117fa27aa69ac7b7007a001437249eb8f2e1ef4a8987f30c1e00b432349818afe160403d86e5007a544a3b7c0a1040608043cb87b90f762fb4a6a800506721cb4932420382fa02841cc87970ede080c179c8370cf21c5c1b7420389a20bcc279857f09f227ac3b7820102fa02841cc8797040637044c091371d36004c6b6498189a209e404a87812372183ca2d420389a20bcc279856126421dbca1e820102fa02841cc87970b4216fc2e082030d020b2c3de91370fe6004c005840102d6191a101ca8b2452482c5f8820285e71dbca1e820102fa02841cc87970a0a1ee43dd8bed1aa6482c9148a8b06de1bbc39682f30ac240442e093ab0c6d0dbe5f687fd0ffe17041b78221080a161a179c2f3151d1dbe05087970ede20dc72986790e2e535419c476f89a21dbc4c084f907324c84100817d014234d46b3c2cb23c5352e08483869a6b536c1678b41012a183c7d64981814216e410087970f722fb4a6a905d24c91dbe100817d0ede13442798547216213e405094db287a0e643cb89810d020b2c3de91370fee2816135887c93030b3c13c8095063e4f8c6d4476f8b8216fc26880a129b650f41cc87970f721eec19c872d0ff608f400595130efa36a443e85f105963b6a19ccd6721690bbe12e8393063e07b417d4201840202843ab8b9702fa0e643cb84d11dbe0ce42758ea305de155c2df876f0f7e354c6a5476f8eae00d450285a1105e2a2c8108db285df13441008edf01421d5c19c84eb1d4600d45cb839929b649ec9198a0524960bba19cc7970f821f0c4178d4a85df134405094db1dbe0e643cb84eb17fa36a4396836700c643f43da8b74840302840be879704021a0417787be85e7343c4c089831a2e33f41798ab115662aac3338c8885e72a0c69a8a7c84cf0f0c5ba420181421d5c100826702fa0e643cb84d106721f043e1932109e627ac403920b151615842bf8a7b151e0e6468789811a2e02843ab8bf10f2e0e640be8dc1172e1344541878f14ba273c1798da700ce1e5c40280fb1ada157c00a860f07863dea179c79708763284699945b0e5a3c4c30783c305e50ce605087570402099c0be879706724eac17788008673099c050875704021dbc0338bf10f2e0e640be8dc1172e13442b0858109da482c9148a8b14f60ce43da86370ffa03ec377855f085e374c52c8b1f161a32fc6f4c9492081374e5f88d0f1302345c4a78cbf275e2dfc5274339951e2a2c914920b17e2343c54189811a2e0ce49c8877d035a19146d3c6ef0e8e) (ReplayFast.packedGroup 6 0x8c5c590c699cf2c7c5928dd9162d2e2e0e682b102ea13442c0855928822e2c4ab879f250d2e2e2688581276651043ce862d0f02096c9434b43893a0f0c6b64957a85e03ec40242b180460ac40ba90c700462d0c546457d86ce4f7a158c2b11dd90bb62be8f8a856305d45a19286839b008c948417580460ac458582ed02ea35f401783df07b6255c01182b10b82455c0e6936d218e19869df8d7f0dd234ec5f4417580460ac4585817505db16048b4417592ae00bc15880231abe13449d984f31eea05d417692f708d6119c64190c70046357ca0287f70fe21982176c023161645a412e80231abe0d9c821940504361fc45c541758f3a1cb417690ad02ea27924abc02305624a3a0bac1751519073658585c10b7e2ff44ab81cd218a45a25c5c2a71519116e1eb8b8b08b50ac61588c1b8b020be2210c79d169a306a176c79d05d90ac62e085bf056200bc011928b084209849d9809507be455c05a8053218e2fa69df8f2b215110862108eec944304c43c04421a51628842e0802f280a34543f88ce707b6455c210841500c62fa421d4ce789a24a2ca0287f10fee28847ba92f7250e096c153878102de0f2c01644678786378a230c46708c2175a176c68302d60bb43088644998b0fec1e64c838d1e00cc2134a218b8216fc5108200969b183c30880629443008c86393d906ce1b946bf8a2104ba410ca02821b0fe20a9c9434a2186ce17042df802f14422d3422790c517fa07340314b4d89a20f7c23893090ab9288600983db20064c245b6497b8eea4dfa017c02f0aa2008c94b8023005e25ea466c0bd0401231e54a93851539197e73584d100d6112446380650d6e37b404a8a291c1510363938449170e320a0bed38515ed00be011817d005e431c187c8351c2d00be2db817d004600bc403881f0b02420c4f5402f804610140174201a9ba1e7c808402f804616dc289802f0b4205f41008acf1abe2bfc58a8abb16460fc432d84b5061e10341e7937310b63244546430f896a26544978c708403008c2db85130b4200bc466830f0ac20802187c02f02fa16fc2e080230b6e144c466885b14422d3432f85a109a234bc1e78783231a3b241874b4da946324453e4a219442324454348cd82fa13442c088cd0faa1f645a380e301da157476f8f76919b05f417585b70046233429889be919b1604298931685d71fc43f987f70b0217042688d9724f23acc6b88f450f02459c35886dd0d6e157417587da82fb05f446685518aa20be259fcb3f16212d0e26885810aae156405b8a0522120d9482192bf2611092e125814b03652cfe5659385160d23360119297004613440be88cc940b0bac5bb87da93bb20d482e43999abe0ce69078f1082fb05f4a0a802322d605f4a0a8eec839b09a400681cd24060bd2100c783162e2b441f8833882fb008c94b817d0b8200bc011820122ae431c1cc843b0fe21f543ec940509eb35fc77b443b99ce3fdca258dd687c707f48fd4399906a39720bec023252e008c2db83990fe227740be43998046431c011802f09ea0e643be843b04020f0430b81cd05ea16dc8218f29100e4a2c1f149eb9faa343221dc5c10b7e35c4006861687c72c745918b0b0d7e10ea1ccc02309ea0e643f983e313bb431c4ebcf290fb113d62df836728c61e146af43998046431c3ff83e322ae02dc6be8bfd100e008c01785b709a21e041cc90c304ba1af4945843b959e2c7457f8b23177a2c521f1c023218e16dc0119372848712d434d820392921d1a05dc0bb1ad900be26883e3005e15dc2db8bd3168a41b48a980fb080228245aa402f87c61c84306802f0f3a134410191530ffa3b3c96b824326fe10045aa86431412088433e875d01f60db435a93a1039205da121d15327561c843ce87fd22a6183401190b10b0250942dc885b06be2842101c3e30e421834017879d004616fc2e0814513ae090c21d84f5040510ee390860d0876112c2008b551412086c7a3875d0d6910ee306890518b208747a342438f3a16fc2e0843b07c6183439089d7028a00bc01184d113d610041218013089627742ae804f1bad27ae3ce91712a2526063388ac692f71344466c5571dbe34ba31cc667161518b6307861100c10f8e011929707c516e63ce872d1e2614763fe835d10b50f8e01183e30a3a431c2a8c83320b9147601190c7004613441f185571dbe4dca27ac4d10c1e24745ba92f7077613d2202d415218d0f8e0119297004616dc01784d104024db492b4339964a2c046778ad085631e149da424389a243c41dd83c325ee3dda017c79d005e18343908d97028a43e48a98369142105163ce85bf0b822842050c09505dd00be050802f00460ce2017c02f01421e7426885bf0b8210ec0a290b10a8a090ca6e8367140a018a121c7170c1e47346b88be50386090c3ae8227007a18e41e641458f3a17042df85b7005e028438b802309a205145088cc51a5d051601184d11ad21d7401e8d2e8143051401784d1014200f476f8caf0dc902860178023028a16e426880a10aee2f4c2ab8b63017a4c8c15840a18046028494b8023028a00bc26885570ab22d8c158d0c70f3a0e6415886110c5a4f0c402847122f50e661348f44814305142dc802309a2004c00a860f167e003c1b480bd0be2097405041458b7e00bc0118695028a496401e8cc5200241f46b841458f3a))) (q (q (ReplayFast.packedGroup 6 0x201c006881b047e1c443fe8f6d12f60812006c00b005e201c32c85bf0b8239cc1b9400b805e201c0118017039a387c5f68201001617045d482e92451002e005800f001a3c44373819d18cd08064038767219a1cb41108217245219e42dc41cd802e00bc403881b103e08043cf83e306de394c0e6423f805e16fc2e08398840300bc11f8017805e201c011820107c60c6470f8bed16fa1b9c005800f001a3c4400b882d2956286218cc20108022fec0178201080232f42df879f100e0d6c3ff83190b961cca200c02f100e0f8c3cf89eb1ca60dbc1b943e38f3e17046b2436f8e3e154a100c02f100e008c2338e1f17da08045d490152021080601788070046119c70f8bed0f2e08041f186791f260ba438b836f0b8231d43ff8a09042e300420c864687c7530c01743198b8216fc01790151ae23a1c005800d1e22209c5fd801685c320ac53d420187c60c642df85c105c208021f1c023013a00bc403950313d50dce743911b1e2108f63408882820301a47f48101009e03ac6ae420387861002017c02f00464682017c23d005e008c2338e1f0a8e3524390882f188e18dc27082030efe135c26c806111ba0f8c2c2851d2346132c81483728a3b2d64199875286e7008c2338e1f0a8e20bc31b823d06da2ea410184d909ae018401788dd0f2e51ca101c54708ce20bc31b823d01f60db45d4802f0046387c6a487210dde311c2708797013a14741b991631a62157c5ac842f08d60ccc3eb86bd040653048144203986a2b7456f8ad906722b043338203208108f601184671c3e151c4178c470a3a17aa017c02308ce1e5c2a38c0d105e18dc70f8d490e4208f41b680fb005e311c26b840114fe0d0c37784e1168a2a0a1f1c7d50fb20f8c8f94b4594f62a2c54294650f2a2974a608a411b0a2d0e6968fe0942302f46b649fb8c4a2b6a4eecad7155a389c53249b7824605fa4c0c16d1f8d252630889ca907b1e7c623883d10010c6641a8355063a20043eb877906322d644cc48cd8f3e2b7c7d78b69107b0db4a5040d581aa38023f8c1ed03ad08de11b86c50e911e26362885c8eb71afc37a81bd197e25245c2422f8dea08ba356c54314a519b636282350e9119ae3c28b08883718e4591841b161118e64fd8efd14ad0cfe19f8b23161219ac566433f867e18e4567451d80461474176433f8cca2602176c02323160cfc01189030cda151c35691d504ba0c8c17646ad8f0e19b601194b700462b842a3806700d61e2453f879f2892096c85242ed85da15f45ac4661860621e219fc33f0a8e3c4c1b5878715190cfe2a3833f1e25151e01185bf0b82151c2f5465f8c1a1a0446743b18046387c30687970e5217042df8221043a161c5aa86bb0cfe367a19fc36b004629fa074c3ab07620c6c19481fd01d20cfa2e5c2e1106a0d742e085bf0f3e154c99c8c6304320a745fa8bf9074e52b480f83ae85c320d41ae831d05c21f622dccc3b0c8e340420c8c008aa71e7c83f45519c062aca2a3c4670046147670f851d24b613d461a451d8046119c70f8f1b14fe13d615f825b2115119e01190fe8843401c64344058f2629a219cd2d115bd0bae3ec84f50fa90b865ac854716d90ac656f8ac119e22b6a11fcd89151902ee00980ba839b0ce441e40bb817632820bac16d216d00be5a1855e8047008c202802e822f1e7c1b5816f04ca0a9a060ca030b9627fa017c02f0b6e1542017c175005e134406083df039a119c1588261012a045c17582e1047e37ac0058dcf0e4e197c858423f805e03041ef81cd056205d4233811705c2008c39484210eea08fa170c51d0dd9045e00884d10b024c3c08b42b1804600bc06083db02ea1344158806105c2435a158c0c1039a119c2dc8023005e05d41ed83df0aa60ac47768e868b7305d401783db07be154c15884d100ce365c394806325fa097c37681fd03f6465c14784f10ab1154e01184d10b0227749df8f2b168e3f6404b825f05c20a3c145814705a1119e0e6802f01820f7c0ba84d10b7e17042338261012a002c394808b0aa602d40298e070a3b07f40fd8ce8822f02542c0830f277e3cac08b94b3168d119e0e6802f01820f6c0ba8023218e13447f78fd90fe2171a210cdc726224e82175cd9705d5106e3368a54881b2c2457b8a4f1da626bc55942b189a2103415840c19836030217cd3b50f0a3a1a175c40d1f02002a170c79f1d690ac603484491a6508fe28e8804818308fc0ba802309a22d148368559056210dc9d980c1119a26dc03085c70f3e435a060c0671b2e0302158d40f047f0be42e085bf02ea00bc01184d10b024c847bb82b125ee112c22182e1047e10dc5a393be847f119c2358c8320de1e7c1878eb501061e0435686a70fb61f540768863066e1fdc0058169047d020e0418f4485c31e745af860d0e42020c7a28a1105c2106c21042b185d64aea0bac02f09a205d42bb85b70a4e2f4c2ab82b11ab201a425f921b0c010ac60ba8f01005d05d6017802302ea0ac40e6875b0b720f7c585866122d116e601182b102ea16e45c5879f252e33ba2dcc1cd086e1d6c1588175004613443ce8b8b04b61e0485685b90b024eca5c5c023151a1d6e011802f171605d415881cd07be431c330d36d09a216042ac85570eb619822dcc023221a1e7c26885b90e56183c31e8d6d054e03ec6e64cef89a215644ab89b69717) (ReplayFast.packedGroup 6 0x16c35e800505960a2c18c80950dba11ec4bc84f30a5630f2002c845108621048c0858100b61af4268880704ba374c3dc80050a56273c5a389791879374e2c0805b108a0c8c990847b1b9e0c6266ac323108a210c558882f157e210455c9181100e16946f18cd51556374c2958deb17ce29ea6e9c845105e2afc4208ab9100e097465d87e30fce374c55b8e7106862e0495887990cfe302c04484d31f7537ae2d2825d131622f429e8a7b014e0afc5ca8bf305f63b140948f9e9bc709746efc92b125222f45df8f729baf38142394dd3957232ec3f18ab70c1a39c26e7c2bf14f5373671783c50c91371e41782c907c60cb46a1807d1b8e14b43484dc79b8e0eb431b80eb1bed371e1af835d1fce0ecc0fb82529b83042c29085e09b672b1c35f8aca9b47368c56c4da98d7a1f6a4bdc6f1271d0ec64198fd107621f5a32cc97b0cb1369e5a387da9b3f209c26f42f98d420be24bdcb5712f5365e1ad829c97a31a1c5e8481b8a56206a6cac58b21051a863508d89a9f240426b8d05f0b1607f47e84bc389862f0a6b2c58b09ed34ee69d87c09abf23e44428bdf260d357616581009a8b0fc47bf899e9a771f0c3438856936f26dc0d945898b123652263cd01098e22a269ac07d07c634ce6bf85b89a630d0ca5e4d218f162bca68ac77d20660e4c32582fb27c61aa48934d0f88f20a3c93784f10b31182630086091a1b03ac0894cfb8f3613fa678c8510a5a52d2677d01f01e2184c23c83bd2542014a673ca1b001628ea671c5a90b462a440058a8081a30424068838c9947390c4c84ca1950e2a4440a86f70b4a1f8a4b3c9671a8d235e11c865b096a00c408585e1125a24bc45888f91a2e3324208862311ad307e37b865b183d324e27987d50fb211ec5e74c7f8b5e337a60fcce30a012dfe2948ef2898f131c02882508cc330cc0058c1a8a9b01342ce4545860a1982152c09d1c11099ea238ab6820331fc8d0810118fe2a3c810810199de31fc47892390f3219e45d28c7f0ede1e6433c8ba511e200b474e875718fe1efc4038ec5139e04041338e090a0a0a9466c8929177e307a152c25b14b62ffc56982b3021600c42ed892d112a24c496e80a484cf2a4454185051c1229ec13388850a060fa44c390730dde452c3214267925a3362080ce9d0cf21e643df88070a0a31fc3ab88f1174a040413386ef054a183c673825d04b6426499a83e915221f944c68885150616a428142a5939e481c76289cf0f323eec71781732481099e26889cf0f32099c1528fbb04be46e2133c4d10f3200543078b750c8a0eec1ff843704ce16fc673825d22e9099e033817704b631d427693908203273c76286790f32040413382a5280638a2152c6110c5a2d3403290b482033b1476f8437085e134474e86790f3231fc3ab88f1174a1bbc38c871b0e1e324c65182a516fe02347ba854d0afe15140808ca099473b1476f825d272213b46514b7f96fe2a42649c6ef1d8a3b7c21784d104b64e440468c93172a18f45a04ce789a22e02649d1fd16ff141496f898d1316264c44a894b10e64d0c6498b7f15ee2acc5278c5d1539324e52c8b01157a324c5684c75a3e62fca016cc75057e339c67889cf19f618b412d909b02e600b42698b8099f731d415f8ce719e2273c33c879904b653e4151871902e600b41ff8b7499e331d4677c25b12fd339e4788c75057e31fc2b5809d0eae19e43cc8ba524ee19e4478856118ea1e6415f825b18fe15ac04e8ba51e5e35bc2ac4ca389a209745c0914b27663b7c5fe497984ba2e048dc860f12f131d62b0924110824362633c2fb05ea03ec7c14c3b952620345534c359bf22a3a619cddf1659306e5748af30d8e2bb2606cae90f222b52478c6790f3221343de8529215e3c32476c3070f9512463438bc483cb23b4478885f008a12440f24c019e3a328c17b4bf9950616945404bed932621cc5d44bd395122a2c53d8a790de61fa25d4ca8314ba29ec6018a7886ff0a6c5428b8b0fc61f941bf8ab10b4a2aba5c5c98d131e250c68b862516262be45648b11096a1afc3a3437f95162a245408a7d28ca2a0c2d284b51b320dfc8834b6d84d24e9a5a2c3c724252866982805294133b442c08ea493df1b3c844497b8fb21b7c6bb496791ee21b400448538a52259a40dc84f1865041e2b4810683c315a45c281e11c011d9e57e8af919f62c0a3a9cad915d2158c57b456b8ad62bcc580856315c51b9e42186598fae1f541928d768bd7407c87245cb8f321a043df45c5836206bc12481508b831df43bf83cc8b7f171400585c88b7311f42cc45b796462c545a78b1c82bf002c0af424582d609140d845478652453c029451d828e05940d74495845a0d1469344678936129c3044005886e025c02780051e561ee41454461859237fa22dc2bf152110062e68e090a310f8e19688450fad0f6642187d70faa0ec62c78f2a87330dcc7be8e1e86e70b14548431984ba0a2c81a809703f6014a176cc550eaa1f6a11fc7790efa4a52110c12f0efa27bc35a84710d7508163f994288403116c67341cda05e48d20cec46107b1008e548800b8046002c2338e1f10a602742db8495234105160fb81fd075d00be3ce8d44802f1ca4a24400f8f3e0d94400400d8f3a1cb43fe400b804600bc403800b001a387c3cb8f470e4218343fe83b102890036176800b005e)) (q (ReplayFast.packedGroup 6 0x1884024877709a613541498063078a0b2403283f9080735e427390ce87f30b243bb82930066134426a80050fb21f6c3db8b471916025c20180690192473a1e2c77705162f2404b84e71b4e0192048c2c9179101969548a91150a2a2c54486510d7e513a024c621000a012404b806500d204548f7809080cb18840248097078a014404a84cb07f2018c0328289260a07ec01987d7209e2d145c140658c42012404a8097078a014426583f900c640ac032904f078e1ecc3c043f9802a45140a4840700660a24212842b09e21edc3ec40918c42012404b83c5012a0014035809100c64514019814905120b24954825708b616042788e0907f21f5c0ff87af14410fe631086bd0dbe2a145488ce11b1a0fe222dd2a90c421f643ed8f370f6e1af436f8e09150a2a446708da107f318846f0829b131e345c54586510e8d0f166bc80530fb6028623d84f281230014921806b0c42012404b83db07f24c842798e090ac235e40328289260a44440fd803307521f5c2148b832552193c3d584ab18322a2c5428a83261a2a449a69107131e099c68b86bf298e29ea032c3db000a0b2481592a908522e0c32787b709561f5c72f86bd15164c345488cf926990126002828b051e3b4427b84f9205635e42ca83db215605243db8063080601a40244005864609746e78843108a20bc42080650022004c0028621078a024426a809505163f5c15f902b0f6e1ee402884f901420f8405c840300d60dda048c3c50686373c002827500ca0044420882f1086201c12e832308b6521c042809105f625e43548053168e016c2b0846f08ea2ff43c086af04ba188470485c30a163c347d48b9529f2055425483e9139e140c4898917110a22f45b3898d0c5618a43b3873d181a3dcc5934bfd8f363c324bcc25d06460bec8eb804d0d5301440f8859900b5116e13a80650022373c421825d06463f5c028804d0b322fa2036c2bf051500166e78843105e09d40328841108a09741918005078a0d0c0368b0f23ce025422d828a84eb019400980111b9e20bc422801b09a237ac5b18bfd276609d46be43c580ca004412e8323181602047fe8fd680db382440386a900da2e540aa83c480db142c541806d15011aa60098011100e097426a809519d20a2c7eb82cb057e1ee402881fb03da0bbc27b8c67014e02e42b0837700d6113435b90f715122a2c397898b132622f44398fe10a7a292a1e2c25d0a160f145738afd15ee2be47d8898d11622a0c15f911d0512293409a82390cd20acc0c543c584ba01b45758a81057e44746e5828880db3ec44c8899319fa21cc0368adf15b60dfe7f08a7f223a2922036c56319b101966e78841105e210c403825d0646019402d806d013a0dfc144828b0136521c6bf82fb183a1aa435281d30d5601bc1a180631e1a0d8c89d8ccf078a2e542e184a902aa05b425589cf16322bac56d897915f1273e7049201139e2bbc57e8adf12f325e47d849cf8dee01fc3f58ad915ee2ba44bcc99119fa353a1bfcdcf00da0274032805b108220bc4228843100e097419182cb057e40ac3db87b90f5e0dfc1478493290e013c0268d7f05f64f8c68a86a503a605dc3c0864500c60efc6458a911c124c6c4c68885150a1e448cc437f84ba0c8c0fd806f029a410c17d8c67187a005409380fb009e35fc1bb86bb00d61132036c37f00ca016c6e7884104ba0c8c6b0806d1bf2346c4bc80530dd2025c0e98fd692f3373c23d8477264225e401989cf0f6e10b268dcdcf00b61af4420882f1086201c70186e908f64c8427989791c121dec3bb84d3139e1edc5f88cfb1c5e4624543829b14fa346c5414e03968e1b7404b8bb09bf30974191821b025236bc7eb8dd3812e2d1a036cdcf10822114036825d06461ee43da852b05120c6401a812500de1b740eb821b036135866e7800506fe019402d86bd108220bc4228843100e0974191904305f60d0c07d8d6105160c6480586dd08e211ec26885572642168491185c90a0a1ed43d6852b06ee487425189f9256a2e545ba81551ba62c0c5938b2116322ef45694dd385364574832898d1252250c6f18dd329e1378e5898af9194a2b226e9cd030c4d358612e82fb01f60afc81587b70f721ebc633837722b601ac9d68b4d0ef6134c2688645209e402c80084fc969b13cc27b847b0c950dfe032805b1b9e21044178845108609741918051009a07c46b0831920860bec61e8033057e1edc3dc87af017a134499083770f0201ec0358b4d080501966e78841105e2114421880704ba0c8c2b08deb1fca374c6bc85951ac2164c0e581ed038e00cc144828f1a1e018c15f87b90f5e139c032878100d200141e3860f099610945428e09150e53a4541837f164e2b4c35f8bbc86ff21549a2837e9ba74c6409281ed1ba6026c7eb4dcf86461f646f18dcf001637ae2c0801a9bc70c8c3eb87d908fa09740088dd31cbe014c78c80812155374e02680ef1fad373e19187d70fb211f412e8fe503e235e4029931901de04947eb406584ba030c9f183771839018e032806300c21a8261ec25d064630f266ac79115d100164229181000a2abc66a856100b625e46e789cf84ba0c8c144828b139e01bc04b8c3da196410a4bcc25d06460b2c8a2930505160c6404a80970dba3c64061806701f6075c82140058646211442188412302201c12e858109a2) (ReplayFast.packedGroup 6 0x4d84307860d24ee521c6b68bf31c0f01a403583749c0b2afc11c810b0a361cec2e692a915ea38242ed892b126a22f4439853d135e0b5c7f044019c3e1004701c56315e937e671d80089247248c5728f6f1521248e952892327e22a42491c2cb108621044918ae51d8a0a4c7b7852b16321ddc3bc80490fa230b47954b37966e44026efc843105e2b5c2d28ae48d471a8c56b4bd58f6a3f746ef8bd51cbd377e79585930a5d1ec63d88ddf150936066c087429bbf14a47a647b18d0214a43da8d8904b6387c3d886870c9e0b2c2828bf305460d0c0cc91cb1e56163c7ee92010536377c3f6898d110a250c98187912519377e2d78c0c9bb7096c165832d24bd36263d886870596372c2dd85bd222e36226e5c3d90f624bc47b48801280e1c9c24d8d7f1e6a3d3c80f81118b1e044268acdb915a1165e04e85971b961f4441788071a2a00142b08e090a164a9c6ef8795155a2b5c56a810b1bb629fa6efc50b14d2299c530810b14ba376e2ed82631bbd0dde17d82f501f60dda6e7c6f71ff5372e6e5809d0b2e001415294ff204d372e04e8597054a53fc53f4d8d959a20b455542a59b1a53f46c6809d0b2e00146e582a50f321a0471f4dcba7e2409a152c09d1b1a0a9468a8597000a1584995879115662c24582882d0a3136866bf87d69b1b36348e485ca9b1b0a9468a8673295e0ce45608ad70ac22b6c53f809d15aa1e6c16287c10a0a175c6bdc92d110a00226b0c95f0bad0a962d0809d0b2e0014152800f22f1346e4168d1a9a9f29c4534947d14c2298c68dc4b51b81345604e8597000a21146d2847d063a44141a7917886370c6c42290688b07160c70f40938126247a686c31d05e92ed68368b63123d1d7e3cd875e92ef4fac08a442383a64f9212ac25500ce25da113c3fb07b6108a0b8c2f902e2073c392822696ab18440b88df50c89180628b93cc8b1b025c2c684f6884b35dc3008fdd0faa11dc3744029805217942124a1983f605324efc54b2a25274e3bf900892f31834390897916a926b6306806b0e4641aa086c60d08e23d7c08646ed83f61bb248ec95f0e991bae5878af70b4a2ba2010c02113811a8e19c85d68c630d4c17a45478e461c9417c44d786a60be21ffc0671bb50de6321943129010bc632293810e69092626c84d7123d05ae5408563150504466bf8d810dd103a601290ff01bf1e64340824a804b0b1c012806108f611c423b847d02d6037c370807d065a0a240a3891f0c1e134c66283cd09e600d41ff80e90492091417c81111a5e1e64125c84517b9044642581111c920eb2124c50507d20b1c19682890d02068c29893a510960eac1a18a910492092c578880f15dd092e2d78503110a26343f6824b13a609863798b228497203c5454249951a2d140cac78515d105ae04a84d509f503a63d08bb52241037e01290c712fe4902030c2c71bfe0ca450c4025858e1df43bc825f04c206547dd802501d2018423d86eb0a8e09fc06f406181d20654012877904c2097c3be8fbb0efe0b1c372824f00c211c423e8cc509f609fc979406181d2065401286e5049e1bac3bc826104be1df47dd877f058e0ca4029824b006a0fec6628643123a1d5403040e9832a00943bc826104be1df47dd877f058e2f8c7a182f101d21ba40fd816a81d31dfc3be847108fa3314074416b8dd209240d981ab006a05ac1fd8cc50c86500c39a800b08a10bc6163847b1afe1ba40fd80de832b096c34090d681d31dfc608884b1a5d01861d980f701d10096012827f04be1de43bf8097168e025430682c71f76037c0308053049206cc01a83fb198a0436351864281bf11ec1ed8053006a26b2030c7790c1a233c3bf805108e2403c1e68cc50c8200d40d740258c1a018408681950ef2233c0128d7b01bd0656163828b253e407c23d84fa821b1ddc3bf84d509a64c7c0a38fba81bf0b1c850929f0dda1c3c807402580c20b1c850860d168e009436e8d79175a0a4411d941f06321dfc1308f45145213ec1ed83bb05e21924391819518c6043407980fb0751018616390a11a1a037c030830f168e009436e8d79246e0a44079831903460ea407d837880c3343433e82c721421834a2e86ed13be11ec391863109f60be44f4877f09a64c7c0a380609a1b1a0c33e82c721421834035872502d63434a2e86ed08f613ec3bb84d31f313436850860d004a1b746bc8bad04761dfc3268ef509f5037e33e86830d02343416382f90e46277c5a38025073e2eb406f941f183a09847a284471bd9277e33e82c721421834a2e86ed201e11ec98f84fb028e1ddc26a84d313bd343616390a1022204345a3854728ba11ec674c53109f902c6058855c936f1a1c8238035136e06c238cc71b0e320be25dcc83b1771338657b86691499322e57486691495321697b91650ab92ff615f8a84970734343004b458b5e222c7d84a21823e2e124e7cabf00162aba0bac36b06da05d417c497994621aea3d9d0b127e51ebe2c587d8841f1f8c10787e68a1f143c2ed47ab85f216ec64247678f2e371c5ee473d8b5e4d5a357c5af235d1aa67fd8a908c572a2c5428651150d164652982c51511116e1b682f887f31f642c88e5e878b1e4c5744065a9322b7a024c621000a01243cb882f1a860a4c3eb87d9006611f46bc90ab09ce13c43c080630996418c212406391661ffc25388008093)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277456f823915b601fc0328c7906862b646d18d271a5a361263cc82f17ab18dc3ff8823a85e1b9e25385be8563277456f888b10720ac44118ae324b642bca098690856320e456d888b1492277456f865d00fe2b74373897b12ba250c15889fa8dcf277456f807f1b4507864458a4913ba2b7c556823915b6197403f80651c3e2b5456e8ae5102e07844ae898d12f64cec65d85d90d7a2b8c2d286e683c3277456f8aad15ca205c4458a4904722b6c32e807f1c3e2b5456e89b5128645640f089fb0a0a0ac456b85a5197636644c886c519fa169440b810b18862e9e0838e00856314b415846e795ae1b9c54b41e183c227764ee8841234127764ee8a7f13f7301c92d49dd94fe01fc56e8e1f15aa14144458a4915b62774560866307e21abc5728797234214bc466c73b1eaa0dbc17c85bd11992776342909314fd222e53f91a124b6387c56d807f15ba1e6ca7f8adf1b4607848578c0729822b044458ae51b122b5c69a86731779233e68d810b0a6a177a445c79b24b64684a7f81e1298242bc56d8ad915be194444588171bb62ab2445cac100fe2b6c0328e1f1ce62b52118ccf71975078656d8ad915be194403f8da300ca468492d8005152e387c56a8add136a285c403882f108a210c6ef8ae5155a4d2c56b8d99190e262c11888bd12962e140f08c5a89671694621407f80fe4682249ccfb14fd0ce63cb88390f790cae1d683b3042e094a03fc07f0926496c7958fdd1cbe12cc249807f24b63f747958e5f01d603bc3eb86df026a0ce4164832b13ee0ecc0d188828673124c03f925b1e561f5c36b8adf15b23f7472f83f90dbe222c560866706721af45568673119e29246a6895d116221aa467c49300fe496c79587d707f23f7472f86df111603bc165823b11062f543e0488b81de222a44fc0ef05920caca6089f69117496ca578e7113ed1a8e33f94ba896749bc12d8a7e8927201c4178841108a210c5728adf155a124c25986ef0dee2b6c30687990cfe190c1f4925b15ae16a40028a970a16222c76044b390862b5c4228aad10822b7c4178ae5100e26d450b84b30d7a2d1c0658ad924b6001454b85d9131a263c4c989431a2e21cc1bf8adb0ca212143a48e61200d12ce4228aad105e2b9442188070966233c00d8a970bb21a8c44f48cf896620bc572880715aa377c3f1925b0d47264c439884315ae210456f8845105e00141bf8ad90ca22b6a259c84315ae2114556884115be20bc572880700fe26d450b86a3095e12cc92d8005277e2a5c2b085d9131a262c4c78993128622f468b887315b20dfc70f8adb13f62b546ef8eb1119e0ee48038ee310b90dfe5728aad152e0d1c1bf48cf9bbe14ea351c845155a20bc5728843100e01fc351925a913f2ab41a385d9132621cc4ee46a395ae00149df8a970ac217644c88cfd0a163f4a249c843108201fc560833918f2496c2498ad50d46124c56a882f15ca2114556807f108631e492d8005152e0d1c795884115be2b0456c866706722b5c40386bd190e1bbc4678a49113e3532467c6df000a1e643068681119e451432181d5270e1aec5d383c31fb1321e67c85d88d47001454b884315ae2114556882f15ca201c9df85610d461bbc2ec899119fa3702351cb590c1a50ec7ce8e6b174e247a249c07f1c6e377c420884306722b0456b8845155a2b7c4178ae5100e2b6492d8667000a3cac54b8ec1131e264468b8cfd0d4615843ed86bd190e1d1c37e84929c6f210c71b8ad698f321045608adf105e2b944038e1f15b62b5443dc6f70cb639ca249cac115ae2b7c4da8a170d46392c2b4900680ff3a0c92d8a7f23421b741ec83e3000a01fc2498adb00a231e443d882f19222dc485791030e221a4243dcac115ae2ab454b8ae510f634e61a3889298f3468436e8c79000a096c3c083d907c62ab454b807f0926387ca7f86731a721b74028882f16e2251482d4c79a3421b741ec83e3155a001454b807f092601443bd922d29fe19cc69c8c79105e11bc64891030e4e501c5f94d3995ca0d1c92a407fa3421b742498e1f15aa2b6c69c87750ef62b6492d800507c60f6454b8aad14fe48b4a7f94c115be19cc4178ddf15ca0d1c03f8155179934e674184932342496c36e83e3155a001454b8ad91c3e2b5456d8d39291a2dc4403882f1082377c5728adf068e01fc0aa8e5c9a73496c74482cb13a634e453f4e898926496c9498a7e9d0f16f417c4e838f3629fa73fc5a50a7640943f14e738a02334c7fd4e5d972a29fa249d1a10dba1e643068051009e496c00283e3152e2ab4249846f088210f42218b710fb62b54403882f05fe377c5728ec1068e262c45d82db036a427c39282f9255e1dfc4a2891f010a39741468e71857e29fa72ec14d223a29fa249c6dd07c62ab40028a9707b21834028804f20b6523435c86b30022097c24981b50dde1c8417f8ae510f60d1c97f87e491a722244694e55802a18447174e53a9fe524a39ac7c30f821a1442b401d803a029238ac7130e2a0be2252c0111962403425287348df3210c3ea44858ca21be424287469c431e647104e4984ba0bea721c77b1c7f1ad425086b89c7b127435d4d698ffa1ffc6b480ff05f138e628185a3150138a61b08f869c33431442085932035382e39d85cd157e4aa47c74d6d94b629dc0028aa90f3213742e68a91057e096c7028d6f0f02) (q (ReplayFast.packedGroup 6 0x2a120abc1e10f22026c563925b2342055c0f0879101362b1c92d824102bb07843c88af70d461cec284892724b646840028a9d160e037c5598b0f13ba262c4a5850b117a26344a1899325b2205c51189c1160a387c57486eb0ea6405c5248eb118b614f443b843508660ac434e914d10be1d040ae82108a1307843c880df01362b1c92d91a10d461cec0058797105e530408881570ea606dc17f83818fb216e43eb42418cfe20f20dbcab315ee20b439d840d0a36042c4738cfd143a176a0abd4131509044619a8da081bf07843c8809b158e496c8d086a30e76055c08880df161d055e422832d1c220f8c72f86df113d037e0f0879124b6468404d8ac713062c1442282c90d461cec5838fed049630dc327852d15ee2054a0e8a84813707843c8925b23421a8c39d840901be201c0ab8ab305920cb40db8b0f102a2bdc7738fed049630dc3d88a8504b648dc5ec828906ae44441d9839f0bf2026c3ee8011143106de8d0925b03c21e440ab8ab308121a8c39d81111a863b9c297415783c21e4435180df102e2c3c416815715ed037e0f085090812496c8d086a30e761e4406f8b0f00161e5c4178ae9036e2bdc50e8753096a14642eb917f125a24ac497823d110a22f468b8a4f17e2140c29d83e9085e09045598d4d11161af4377869919a22c1a120d1a124b60014351873b02220f8c36f8978836f07843c880df161e055e92d91a1105e1e5c0f084090d461cec3c88bfd0f821efc3d88691150a2df41f68dca81bf102492d91a1000a1a8c39d81e10f221f7c06f815715d209043cc81b71086398c48c83d9047a168458386bd17e23b4c6cc41b7a34207843c8815724b6001406f92d915661a8c2848cab153a288c4e08af7231e12d46128b2f131a262c4c78991132615b42b888851176345c67e887307d6177c80380ad06060e04a8586ff0ba902b616e82db015a22844518865036e219a0abc1e10f22496c8d0800501be4b6435185091956102429985af18fe3ec4582898d131626444c98885117a252c67e83eb02ae2bdc3a98f6a82af21cc3cc81e10f22496c8d0800525b22acc351873b108608f45278bf11da64ec48d0884303c21e4492d8005153a288c4e086a30e760fe45838e6f202e142c6cc86bd0fba158429e8c5b01524534a8581570421037e0f085090f22496c8d086a30e760b24196884517ea2ba463f8b050f32037c61b8c87150a096c5ec8b9505120d5c0b9911114320ecc2fc87dc990f10242974bf5908a0cb43ef824117ea4e947df80df0d7a2bdc58383d3149d2d3e7ee83f9203e0f62597cca31d812b8e1b885a9001629da570c5a30a312b7e812853c9493158c2d29191204a14ea4fdc10b1555277640b85d88d4707843c886a31611261e4c385a315dd261e00591bc93070b2486f4911a15e2a2a3c3d2ab1572261c76046a383c21e443c38b0b2342496c35186850f221e1c5858841107b42bc542478995664b6440c95068d471e24351852e8f1307843c891a10f0e2c2c42089fb15091a8e8d092f924b519ce3ea8e410fad166691b8a8c8ad74d54552450b8d8a06ec34e42b1a02e189429d8c5b091610d4158416182c21ea2249cae50dee4be456f437f801620cc2cc42b18f121a720f0cb2f00ff468457081e100fe2b7c15888f124b50ac692d8ae103c201fc56f8f9310821a8c297407f83c21cec158837f15ca01fc403867314fe2df441e83ed8b763a1a03fd25b07da0dfc5728ae100fe20e4a5d407f95c201fc54b8005234101fe56b83ed06fe2b940058ad505622ab40f08ae100fe2b74085849315821a8c4178ae30ad61b04476898319fa142c4884493881214bc24943ed86fe2b941588aad03c22b8433f86811582468456c8a4907da1bbc6a485a113ba186c56b49dd95c207843cc837f15ca20bc3ff8d4901fe44bca5b82f887db2b8403f864f03c22b641588aad0d02292492d8da30cfe2b043cc8d8512ba22c415980311992055453f82bf24a50dfe1588aad03c22b8403f8add0de6205c1f6898f1a2e0dfc3408ad91b46361452449b58cce1d1a445c6751f1d0dfe92d91a107da264c43982b115c21f7c0f080052976210c1bf8ad687db0ac4556881715c201fc56e86f30bb232ec54b809d1b750ac6570807f15ba1cec1588ae50de607843cc89b5142e468456c925b1b46211400282c9065a037c5ee8c37152e437c524864f0a0a2b041e98ad7274a2b542d7803111161fb44c6898b11f222144a583d107da2e140df81bd1679222e3cc834317b229fa1e9c72f19ee0f4a158cae100fe044600591a124b634d4164832d00fa04441f141e195c201fc4ee81e105623a0c4458ae514fe0d6c63c91a0911701fc56d89dd00ca2b744458a4915be0ac456b88150cba387c56a85a51976263c68b866d1a5229fc0aa8b4f108a2e547da4b4f80fe2b7440a85a5197626344a1870912aa262c4a59017132233f44da8a1706fa1414386c10710b90ac692d89dd00fe468442882c9056214b47f687c085630ac45728e1f15aa16bc4ee8adf15b601fc56e8c5f15810ac644589dd05623ed48c3835b17e50ac6428876724b5078653f8ae1111629244ee8adf155a08e456d865d00fe019470f8add03c20ac43398c871f6a2b8c2b582bf0d824cec3f7895d152e250c3868155169d321e57089dd155a0784158867305622b5c3cd888b1492) (ReplayFast.packedGroup 6 0x2a221bcc09d1086201c13a858109a202ec0058379164e2c241e187b50a561eb413591bd01323ddc8ab8edf017a155c91185bf243a128c44f8b130536467c9c68d0317150f0e2c083c286f3027442182750b0202ec1bc8f77013209ae2c0801104d5026604c886328950de604e85e30f5a14ac3da850506f2210c4038581092e09d426880bb0016455c05f80bd1dbe155c2d092230b7e4874251889f271a264467e8870913f536c5ba891e90e347b46f1879329e1178e2c0827507850de613a858109a24ffc005809d1086160426880bb0f6a14ac3d68ad30bc62c64a6d83788bc7002c04e88431606201c5de86bf161d172658d8b2116222b2c722829b0b52196c77794c8878713449ff437984d6247c307878106aa0eec6fd94f71d46277a1aac91f0c1e13440058f7706f20f0c642426b89a2002c05f826b16c63cdc91185c91d2617c204ec00b1bd602743ec90c50bc62f1a006c637188e003446d431b905e26646d2835508fa0c6a432c26306ca003c3ff84a7285e429a2eac15327fa506224dca6f14c229c42fc8a6a88cf119c24d8b828993175407b84c890831dfc4bf483d907a0abc734483d94c20acc51f45d58992175408947ed905a2aba3c4cb25157a2c0468d8ad08ee71c9c39482f88ed72bdc57d86bf15f91d661758d330eb11d067018ae48b2f16946c944b188664302249c60d1e8e1c8401780ff0b7e018c5eb84a319650e0e05d852907461f021b8d2a91c2e2c6c40a8afa817702ec1b7cbe301350cc64b090228257148454d40bb81760cc404d40bb81762a74a3c88410ed2439c54b40bb8f121dcc3cd876906e202ec34286790c9e21040958ad515b63c6c603852f119a124c8308ae482570dc43b5812b045b0f14533412b8ed602ec33c936501761a1c33c87890ed621043b9879b0d0a193c1f8812b06de315417f85970e821364240871d23ba1ffc2d083430a2a314c4898917123622f44ca8b6710e64f4c3f68a6b149e2acc57b8031055e042c7588411070612c411682332a151fb61f886290f2628fc4d0803107a238523a0c58f06da1bbc7ff8fae8b2f3d5422d8596825702ec34386790f121dac42083710d0a193c8d485af0256162c8419023103a1e4c4b0412b8a2a4204442898d02564b643a047b187e2505a3c4c76901761a144208ac121ce1c623b9c3e71082439c786476b9082439a3b4c4dd01351d663eb8d750ce51c6e5238c5314a11c6656385f58f26298a1b8c0bb0cf221049988e1e8663210470c8c54825738243c98a3f140626845338a6914be2984a4e8a6326920904018866f131a262c4c8822d046623e445e8cfd17be3ac475f40bb8136210438c87bd0f7e02ec5d0812b0fb20cc417f90d920364cc429483710e364b642fa87538f2629822fac34728f111d6557834715310dc62fa88410256436438c87bf01762e843ec83310f7a0b3c294852b26621b8c1b88a1d161e2b1c1b7825108ea131c377871710aa1d621b8d33106e2292c5268a5b148e168c1b7825108ea131c377871710aa408c5284371a66243643c98a7714d20dc4531836f0cde094423a84c70dde1c5c8118a6c8e371c6c3a987930e832bdc3a08ab28ea71f7c533949d1f611d0640c8c248e370aa44c988730e361e4c57b8a9d18062aca38dca6914be2d745304719908204ac86c879b07cd022e045891e8dd714ac04d462d97522a422fac8410256436482383e68b2f270c1f68fae8b1f1ffc07f87fc89b30be42df871f16f511d66e28b68874303fc3ff412b81761b8c6bc809a817721043ea80bb0b26026a05dc0bb10821f543eb80f100a63cac5e790c503ea04ac14ac58b013504ae420876b0dde1e6c3cb9335025638242c78a3484db1e4c542412b8f32210499882b4817711d442087d50fae03c43df87bd0742014c7958bcf218a07d43b9876b1b8617d4377949f0a56106433982b51cb61c6c32480bb02561e049c388dd19620b3a095c295025609b205dc00b00223ae426c80bb02ee4cd42d089230b1f2fb43f6447590821f543eb80f10eea1dec3de83a100a63cac86281f50ee61dac6e185f5293e14ac47484190ce60ad472d87190e3618b475380ba874321043df80f100a252142c7859308ea0e843b485971ad60cda351c529013517e640b8dc881c309741918f9505f602040708c3c803719a435f8cbf12b6252c820842f0f0a25645df87930fbe29cc52f8a5d0d46299c00d85f909a2333c1e091e31976468c63e46a38cd216bca3545f98fbe006ca1e872f26f51756264804f01d637ca2dcc067251115c63d082a08adb2a6c1a390f68a330d14181910a8a13183482944e78136139c3ed42d58472042c378897b299e256c4b2894b10e61a7416a8fe08563096c8b74241868e3b945ed41e190e2346a0dbc25b1519057670085d68137026c87f4157860a02a416e409ba342496c0ab809b01bf210c5a7409b82ae07843c880df01362b1c92d91a1000a1a8c57b815d1c3e1d4c0db8b0f0dd61e4428d8788836f1e5c4178fdd298206dc17f87d71cbe1b7c0778bfd13ed05760f0879101362b1c92d91a102ba2c3c417824082bb07843c88af724b6146c0ab860d2342037c0028a85057e096c5c08d6f231e1d4c3c4415783c21e4406f8ab324b646840028a9d0d461cec2848b0f124e4b644ee899310e6055c4218af702ba3f845278211a23a))) (q (q (ReplayFast.packedGroup 6 0x19c44228e1715421afc6448a950a560df453c46719552169454f8aa30dee20543f1898d128634cc54e8a930ce2338c4634d338ed22a5a680d47b057e29e2643cc87154d33e6421838299c73dbc53c4cdd94de29e2651c79f1945334675185be813b4efc915804f088602724f7c85f13dd331e54e9205153a32e64178578987748b404c467195461bdc61d8a430cd208e41bd89a90fc626344c789911286345c67e93bb28a21d3c08394ca896f1d243a68671096d328e41987ab19220fb44004c3b86f630ec7e68817190f02ec5514c859e8e1e7445988cd005d19965428665151508c61188c8898ff20bc6db462f8c5e05cc63cc0c70f0131d658084b51649315641694d686630cc453640d5905a03524dac9b51659314e41694fa90d752544354c4f905a389a120c81904812cbe40c8b2e988f02ec63c48d7905a235a5a4c65b16911ece26887b292f302ec6e3495781fa255a3adc6690eb5218e390897882bf218c0af4c3d8efe32121ccc00b073128262688a0897b720645ed451f8a3e367a2adc0b90ab5222e416888a9233092493d43a381760e8a2a4c54912312ff62688d6e97eb098c7144bed8e4233420e6c7a5039915262a48248923f44cc8a344d59f7e0262063c4d3018d025604a891e816702cc48f40b98172247a05fc0bf123d021e043891e8113022448f4085810a247a063c4d5123d0206040891e8027004c06340c38026030a064c0130191004600880c697bf00440614bd980220322435ca5115922c4c4358ab497a70acc7a848d78566235a233c83308ce3da200bc06b00ce16fc00b4bc795e6168c5804bbd95ea2bbc5758ae715861bdc66e4b8b97162b425d4c5a3096a3dac2ef856715812e2e3c78a6297072c945968b1715e621ec5684b7d8fc64d2c9394b63962e2bcca308e7315a12b06580810b157929be41d837c9493322465f8aaa8f5732441b687aa946b22149404a25859220ec1954a1590721e5c31b87ff0e520fb24f4c9e91832247a4fcc8851c7127de5898a9f15d6294455a8af9047209024b0c3b312c20eb24efc7a11d723ad448f49ad889226b24e1c12b152926d637b8b0115a23dfca5840b5816a247a4d9c2f90e4628524d1c47d075a0eac07581f700a5261e2e6898692f318344d9897881d30cb407487d693331dd43be82a3025a40ea4b0c2172221246626985931af21b7c97d81c91c861132474c8dd064a2d5c6bc87d491bb1f642ca8e5e919b03fc2c3486384021a4239ac52b0e69178e7298a9084771a1c1668f65109e093c29589b700d63402100c86301360264005920b0dca2374100864f0d1600f4a1e9239253247f414d8d15191225645df88cc840302646b3809923c6026410090af2481080610091450016026404d85e30dca215c11d8bc505264904646825b02960a2c03090b109de025448f843f25ea31d46f38c4f24e108ee8a284d10ef21eb411d8061012a15fc5f5891e8bc7026c29487c30f36178a46ec00b100e48948ca8529287a0b3401e87c491b733ec54742018136080429480990dca50f401e92e51ace1f0a100c0990402478a40ec7c3059a215a100c2010132002c912886324720bfc905809b05961e2c5848b0f160e207458289a3183e262c563897d129614ac34587cb0d361f142b0842f10ae0c5c98b48cd8b524e32100c09900164894431920b165a2c7c5868b25162e1944100813523c60b2c8d991c30d1634a46638d9884030264431800b013613742998b25161a2c5c3288b1f165a48e490591b308121cbc4c6898b1276250c4a5861f0e120802431c09b0132002c3cc868110c614ac29480351142357444182cb10ae0e7492043558efa34f41aa439d98a20e7489048a39caa1712450c09923c51dc634082c50ee1227e1568a7a90e3338c5414863813210ec8f147719e1231440f98150833719140cd87708bc7026492045c986661eec3da8d808adb0ecc1d580f71fcd133655f8b0314b638b4569443b8f3240b21bcc2c51ef9026604c809a86ab183c308891e84eb013c6bf93be813b13346f38069197102662c084d1013a0de47bb92f70ada1f6c23880bb04ea3a6c21d809884eb02ec1bc93210a5602746a987b50b0215b43ed84d11eee4bdc23886e903f61ee435e842f0f5a141413a8843108a201c00593b3206227e46468355266a2a445418a8b273617222b6c379264214ac01a858109a202747bb92f71aa61eb43dc87b504ea210c42288070176002c3e783c30bc64ecc9df827d087e1e0448f812d237206bc5ca8a91150e15b45428a8b1a8a29f22f1c58109a24bdc74d80991aea10ee79b939e878703b40fc8287066d0de604e8d5326da3b443d6852b0b02455c26880bb1dbe3a8c2ab843b0b02134404e936d1da214ac76f85571aa6210c75185bf108a002c70385a122ae1eb43dc87b5014e0f3c05d854b0efa32dc03d82a10fb60bfc6ba9151026a2a24005933515222f4c5428a8b131622ec4c6893b0d7e187c33382dd152909d604e8d531086211440380bb00162ae455b8abf156239b413a936d1da214ac555872f096a263c68b8ab30d7e26d213ac09d1aa6211405d800b157e39b44218ab1156e2ae42c084d11eee4bdc397842f1316252c8208ab2813b160424b809d04ea09aea3f8a60813b0274421837915f6002c403827509a202ec1e185050a5609ac2e48a25199e) (ReplayFast.packedGroup 6 0x1e4c3994a9ba9721cca54cc7fd0aa60fb254bc8390f2e0f9c54991e2952b1e2c58f4a93a25e163c2a982f893a71e4c51f47338e6642ec5a588c31619272e41c8365001e16f42dd93da8e671a8c41c8c07150915e600288390d461e5c7a98c0700c60f6405d83ed0ffa132421285790dbe1cca042cb811396274c0429115207127ce360897a93df42bc54449df8a5a1a2c19c49ad8d02313248ac60d199e031c5cd947111ff49144cd48b7997e1f1667b8ffa8d8f40843cd8f070676206ca84864f0cf248ec330c679109e0b0c2dc8c12897b213429487c487231f1c3c182f313e60e4447f878d122a30d4342852b19f642ea1c8c7c70722431a01ec03d28790e463e38c350d8e12f49ba87c70a2a26b41c888250cc2306c08586708cc31f1c4d683910cc212f49ba88250f1e22dc15f825b0f361b1c1f8800b1866297c4e1c78b160d19862d485a30cc126b63c788b713e621343518c06897b26b43e38c350f8e270c17982c913e6213c35e879b208e12f45d145fd99e217f24e1c7c71dd9140637785008d8f270c363400d906e1e6400684991ad1270e3e389c31869271e33e816d0c8d270e3e390c713e624cc4d6c78f116d26a648f91008d8f2c143638b1092670afc080439192662bda194c32907224e62499c6c715f5245656e86c715b123fe56586c7158d0d5e1ab835905f122dea808a6a897b0d5c1ac82f9109e3884930879b04b6228c8478c8d1ee23c0c2438391097a13b427791eb08fd228e3cd810104b601449f0489b8eee50e2423c7751c451f260a4828e88cb175c2ed846518ed16ae4238d948af3210c7e045759e8e0d6c249402d805a026a2b9c5291f2108be30689de805b00b4a3d41f98a522f82016ca790af200b40fc84e9076907e62bc82bf1d8a00d4080825b0f320a2c93581f9196a271c340823d224231441ce8fa4805b15e4117802d196a031c1da84fa805b15e415f8ec5152a04045518529153612d4282825b005a13b4145926b05fe07e48588d7915322a9c2d188210bae24ac4be8d070f9508be1178578876b096c3cc8db50f020d363078094845f33ec12d87990c5e2e52016c02d0ed22a5c2948a7928f6301c42189148257171c04a402d82562a8c05d8aa70af200b49ad412b95361da454b85610af21e641178aa9076a04ac2b98565154e2a6426880990c1a0d3436f8a791d6a4d3c4d6906d089633421a6c769152e15e43cc8a9b045e2aa41da812b0ae62a9c2b28a9909a2026430687810ac20d321dac769152e15842bc8799019615d42b48aa71532134404c860d168e1e041a6c8ab228e29e2117ca9b0ed22a5c2b0857900162a642b38aa7105e1f5435e85a303ca2a541178a9300fa51ea117c50d096a15e4643810b0bbe24bc53c8d17033a290c16285ca833b19d46a6412b8ed22a5c2bc812b152616ac5538845033a07962958e1a833b04ac54987690b562a9c4228a9b09aa2a642d285611c222a840f28a43102a1cec4d48a0b152a24cc4e184b5006208bc7328411076a0f4c39786bf0d8a264467e819c845f1bcc54c85a5102a26a450588f711f22efc4ae87eb0cda08bc1a645ab82562a4c2d587c70ed22a5c2bc936b1d8916ae0f28a4314f22a543b48a971536159c54c84d10ac215e43cc85ab154218344ef8eb520da112c5eb8cd08b571b041e941e582562a4c3b48a970af21e64166868117123b1401a8a79073a05b4451412b8ed22a5c0958a9503ca29e2138cd9b0a0507962bc8ec5057e51ea095c12b0ed216ac54d84b508120dec40a873b0af21e6401a89c30216079434085a90bbe29e449482c5177e3024397865f1541079625a8409102a1cec4d48a0b148624cc6298d4d00621bfc13888ff082227bc0f28dac84e30acc01882390216226c45b8873014a35444d7856f04e21f24025412b953612d440a896319fa04ac08585a90bbd16ae54d85ab096a102440a89c30216415c69149ef8cce12d48038c550ea21bfc4f74a9f923e25fa50ac56315c11eae3cd87ab1429297e6c9898d1286243c61846718ace33722bcca9f153a34cc338857914f232e46638aa31ede2a5432a82c5172e2a6c0058a990f2e168c004902318be246c3778aa110e61e2c3ff8aa706860d6c46e85eb15260bfc52f8c871ba9331e41b90468af334cc338857915362454461c8390f2e0e0a2bcc67100162a6466380bb154e159c6998d13152a15e454985cd11862a7c4e18ce3821633762d18d090011331e521867100162a6454f8aa3198e259c54a4cc78ce2331c699852b0ce21e5c67145eb91ba17ac7ee45798ce234cc2bc8a950a5633722bcca9f0ce215e45518a430016259c54c45798af22a72461ca9f153a290c32b867100162a646998d6f0a5214ac54d8a95190e168c4b38a9320462a8c37788c314f135be4038a79180e51ea643c825105a321a338ca9d0ce215e605d85789a87250c70a86289a7b488c6b982a09a030b1469d467195522a8c9af8aa70ce22a6454f8a791a6613446a9884315362a746a28a951ede30eca3c4671a6be2a9c33885051a02144454d4d019a66162c4218d010eee359427987d90faa03b40fe90fa8ce34d7c5538671153634043cd8a789a0334cc421852919c734043e04c939086162c29487771925231e4218f5305923fb2338caa9153e4d7c5538aa30dee2a743288d330b4a20543f1898f1a2e)) (q (ReplayFast.packedGroup 6 0x16613d829b0f32026c36c80591cda21143ef89270d0204ec3798a8905863c1c08e413b84f60a6c3ef86d90f32026c02c8e6d0d02235c493884515160b0c08ec4c90f2639ea02cc09b0db209ec3ef892708ce1bcc02c88430a522a2c3c98c071cf5016613d84670de62a2c13d84670de61f7c5b7810b053619fca7785210db202643c485a506f64aa43408a55056600c451789cd0e0a1c1c04d84dd10be223402c88b517de22c444c8cfd11ca08cc0838e4b135e0074185887680b309ec23387070de61c1451786d901321e2414d868114aa19fca7780310566148402c88ad0b4a1f7c4e689270c42193c08e82331abe04ec3c9818f187239ea119c92d131a08ca233c27b01361b643ef892708ce2bec42185290f2639ec6038a8888cf09ec14d868106f61b6404c867f0fbe249c2e6872c8467169429088190466119c0838e4c8f132bbc3798aec8e5b2bb42d285ee84f7101413d872d150d1d664178029013225e41658d3500fa10841f1472d880a2e7454545f595722adc3788ab480cb019456d45c993fa20b46f186f129e5154e3968acc84f71b643c486ef18fe1e5c417858f1a92101434080290b7e09ec1f344219af2407c210427b80d61e5c4178029000a044413d80631bee1f643eb8a25059210860fb856c880b1e2437787970db220bc2c7855305f2120463f8365005a35241ad85a100520264327840527e21a0416287590f8214142e490e50d7a17d40aa819921de115c461872d13fa1ec44e28a2715d62ad4a418de3125624bc45e8d171d621082461cacd0f622c4a2fac25b0f2e32a22e4c5f5090d101636c86ef18fe0d946a4882f06b60d0c2d08029080a172446188ea8ba7245c48d8885132a21cc46884110ba6389a4b0d12d11cd23ae0168ab316122bdc5638a6b05d6313c416856111d6239a461cd490f2e20bc2c7855305f2128c0148c070a5e1a441da8cb3018d172633f8487960a2c1c3788b08880b1b64377882f0f2e101433f85f5057e301c088852b0b92423c24345f58f26153a202cd490f2e20bc2c7855305f2128c63f8365005a0d6c1a180290c9e1a446598759018e0ed417585610bea230c202879328d1230e52a8a45149a28fc68d8ed7189d1016202879314e110163a9823903c210123acc82f005202642978c070eb11e2636c892715221e248f388430a52301c8d3478995222c9c39989270cfe2b4c34087990db2026457a8b6f0e3f168c5938a5b0c362afc42282c3234e132612d8ba309920d644bb46d98e3e1b6400589270f164de238fc6d900161e2236cc71f0db2230c586896126f1272e29085a31d6e3afa4e1cb0d12c31e4ca0448c38db2230c85d89972041235e7838a8a907314a47a946d98db200a441c93790db200a4461c78b124d20e60148789952a249a36cc6d90e3f270c58f46d9a5321c7c36c86810c9e1bd491c813f827e173e52c848f8f16293a09fd229241620e44ea8a3715e62c345688abd096a06744ae8963116223e467e859f1aa21e242e7813f0ad215942479140907320e42b388ab8f162ba241cd209047207846dc47fb847207823d5c52111ad1cce9868b188e3f1c7c35894670de2270a396cac90de22b2a38fc29b15162c9c3cb86ef0e3e1b6456686b105362c9c0148afd0a42002c5778567162648a46718ab88db31b6494c471f86b620ec3ff46d98cfe1ac44e1867f0d621bc4a3346b1962e2c943788b1e807b14a401e87c2876b0ed49b046a789a21e6c75a86a704c618248388581216202fc59281cb05f61e3c18f8e748d4f1a9c2c092988d4f13443cd8eb50d4e3064309906d08962f5c7518c3d16fe16fa353c4d10f36451c3c086b10d4e4c5c97b852b1eea428c1f046b18d621be494c46b189a208bc3cd8eb516121e4c94c8a71187602541498f770cb31344117879b1d6a002c76f83e125ae0144013922326b918263cd826320e21822305d461162d1826268879b199e3ad45da80bf17ea157479b82f91dba1ac22f2c8430cb116c65298e451d5a2b2a2bcc6f320811326196896105110e5e190839688cf217c7bc85b0883f3a6c60044078f0a2aca19cc5a30b52273a190c7c7232a00a48c242959b9e334c44e427989a24f1c67984430db215fc2ae88ab017d01b612d806c844b1e6404d85290f82210c8f1421f8f1e2c7a014c839152e089439683ed0f2e087c01486a31ea61cac47884c91001089610f88390f2e1a8c3e082cb0672301c01487330d2202ec9bb421f883e478a014ca97107208941f687290e3e119c01485e523c60a54175402990721e5c35187c108ce2a5c11283ed043e1cb43fd85bb0b7a002c13c85792056097417a82fd20660c8488f80c30986182c203802884f32a842338a97044a0fb410f82230ff61ccc4618e6710721e5c35187c10672097417a831f05020c8484a82791e2d15e641c87970d461f044ef846713960b3a233c6a314de1e5c7a98a9a844b1a8c3cb82251ea629bc54d4225952e2a9c11286a310721e5c3e08fc31c36277c304857908ce1eac16744678d461e5c634942f08cd182635188390f2e2a9c5548cc106d212fc3044aa990721e5c3518e1b1f862a5c553873315521eac9bb4aa998d2478c60388b2954f20e431b45e590721a8c2f24a9790721a8c54b85e5980e1ccc3c58a8f083f230c04d42798bca107c27e84f304f21dec09980c69543) (ReplayFast.packedGroup 6 0x2c8402c92a91c161e4c4ad896314ee252c67e8005170a410401681bb037a10cc4e540d780b2035c0bb8923006a2a4416281b987d6314410c8c0882ef2c0c5938a5b152205dc0638cb5235105de0bb8ad30a5633ec8d44177957e19d4705813f8b22258a06bc8451c650166023802901ae2a4403280590f1e29dc3518cfa80cb035c023802900b22cb44218a91215e46a2023c177008e1f1c6b38065037204fa0bac175058a247c624417780ca04fc023817701363b1415f90ba82ef011c0bb80d700b22a4453d813723e905de0bb9021008d05de023837b0f8e04fc03280d700b205dc42b81e5215e4a9a0bbc13f00ca01640bb836b06da0be485b829703733b1404d417780ca04fc377805900661e643ff880502ee1df43cc82a7108e18fc3dc8dd682ef1e6437786430c8a0fec0b991470f02031c04d4047827e019402c86ef02ee011c0dc809b1d8a084e15f91e0833f05d4890404781ae067c0bb813f00ca1e64023805916de2cb44918bbb04262b943a087951ad9084e032813f1d8a0afc185419f8016026459641778dde0164032813f0f322a3c2a98d49023a31fc417852b01fe1efc2df806b0946152c85b8213093218440bb9013033e018c21382a51e4e0f920cec7991a92233463f413f808e08d42a7813f0dde0164032819d151e04fc81043138a1a2ea2188c3551681067600587991a92047463f882f0b420d0c07f85bf00d6152c031877d0c2200140ce42718a0a355c1388aae833b2a0c2828a8114ba067449a8a7b14fa09c64168ca4833b21cc53d8a7d105a042c6ea84b505fe177c3eb87d9125636bc2b088bd19da0bea09fc09b0a9e002c11a8065008e0164377803507d606e4914813f158a2b2c55589b11426291c5618ad10dea144408582390566168c36085670bb624ac49a897d117a21cc3e5853b06260c44258413f8dde0164032854f037248e411a86ef00b201942a781b9006a0fac0ce8047046a291433a8ab70dea153c005813e83731e646a48c7f105e0dac07f87bf05f20a5c2518646833b148402384b50dde0164032803507d6002c416810b033a292c2d185df125a24d4442887303721dec1da8a3f23c631fc1a18365189e00b20dcc00b1496168c3cc8270833b011c4168521096a01943cc80590dde08e401882b303721dec2c8896311ce0674693920b068631fa2c8c2b3006219d40858521096a22645d58cfd014a399468d808d11f506e633a8643037219122a7c23500ca1e6406b805915a62dbc2a785530b2242bc42b809915ea1c7c587459181ae539c73d41b987d205540dc455381ae2a422a7c0d7046a019402c86ef006a2a441f5c7991e1226b40b682c518a21df414f81f31f4909ee2518d48846b01943cc80d700b208d413d83eb14ee092c90b44678efa1844307809512910fae09b8bb914b909ee587813714d508d606b805904de1e4c5878bb907cd08ce55b8acb1a362bea0dcc411175e332208ec82f0f79019602381b90de2035c399811d0d621e5c02c882f0f7a1efc119852b00ca2a243ca82bf0a9d08ce02380d70e6600a40dc86f100162bb408e86b10f2e016441787bf13fa154c4b385908373035c0238733023a1e5c02c86b1105e1bbc6a487bf0b1e00a40dc8233000a0afc03185be8467035c0238733023a1ac441787970466219454342338a9e035c023873300521bbc02c811d0d621e5c41781b9290617d43de850518fe0d0c6a485a123a61e544738adb19fa14ac2e441b98f2e2eec543411d8f16121a023c0d700b22c6c59380470dde0474942404781ae2c9c0058aef00522bf43778059163604745928567026e0e5c55c810b151633ec28285a30bb624ac4be88bd0a7614f434c80a711da1f2c0238aa28277029c04541378592523a08ec82f12221e5c41787bd0a0a31fc1a18d490b421efc2c7802915fa002c5778a2f139a29c42df8a8b09460d6c1b28297058a2ae4016864714aa0c0458991d10a562b348cf9495001200c42e940d781ae2a2c3ef811d1cf61f7c13d41219db22f6a08ec0d7023a2c9404c87890fbe0a6c3cc80590276214c5b785a5177639b458d87050e0e28bc4e6800519f600b4282852b17b61e1ca77898d132615a42b2888507d6217c59d911d172a218443b8a5502aa06e409b81208277016414d879901ae04745928bbb01321e243ef8d87027600148578cfb005a210c2828b6f0ac616943c3413b8fbe39ec3ca8d86823b471c06bc09b00b20a6c3cc86f301ae2bec29487c30fbe047458f878f027639ea10fc60f0c22025206bc7df0de6047458f80d70f1e39ea06bc6f3043e39b414d8059046600d43cc8bdd0592035c529839d151108ce02c829b0f32087c73682c90dd61f0a06bc1810de6047458f8a2b13921bf437f94ef0cea00c4119899511f2257411a892f0b52035a11ac675046a1b4c64742338de63914a77805905361e643ef821f1cda0b243e185050dde16c420883e90c862dd43be86111292249c04a83d51b0d087e2e686f3023a1f7c02c837b10ae087c4f78e7a843f1bcc10f811d8de60a6c3cc80590dde047404d8a8904660b147b789ad02da00d43be8611035e06c414f877102963e92119c0590de6026408e809b05361e6442987df16de2a243c485a5046614ac67d830b9cf609ee3c9892684671bcc73694e91cdd04ee15f8a88823b1bcc02c88451f45)))) (q (q (ReplayFast.packedGroup 6 0x37426f8a2f01be28cc413880f06b9037e1cb87990f8903761cb878514661e643e28a0f05660e5c3c28a330f321f1450784df145e19a403a807307aa001406f8a0b143e03741c5949b068e0bfc3f08ce681bb0e5c306807500e2238c47288b11a2e064406e8ee88fc301d403b87e10d7a1d444ae88b1041a04d432c47e1800a282c03980770fb61f5c2b0882f004e16941a385dd1dae4f123e2cbbb140d137e05d84138f0a28ca1cbc181072e1be42a98a3308263b9c06f883c88271be41cb82a909be18343e28a03140e096c3c08bfd08260cb486e83e3108a48dc1c080ef20311f1615783968df300e401d805500ae00dc351950a8c7f284c28285292791104e1598a0e872f00e401d805500ae00dca858553146619fc50983970c7e104c351c78b146d19666468a068827037c209463f872e06042a98a330cfe284c33c8a2f0c9e183450180c1116225743c78a3708263b9c1fc8a0f0c7e00a440b80268c7f01d403b8ee90ea21bbc35e86b50df207bc6bb44138a42287a1cbc0390076015402b80372a160e5c1eac79314050e5e2a98a330cfe284c33c8a2f09be00e401d805500ae00dca85864f00ea01c403b863f02aa064445a8bef11622eac67e88e512ba104c1ea8a170cb228dc3668751191e0e5c41c8a1e8cb301d403990dd0bd6283c403882f10860e2c7748c270fc2009a31fc5531466178e5ca8a068b9317ac3c88a1687f3210c1fc4553807200ec02a8057006e1e14a85435d94760d7450f44df8f42281a1ccc25b140d0dce6d58aee861736ac579423ba44201820bbc5270eee30ba06bc053212a30b204ec8430f7d009e04d8027013a210c8fe409d8aa6009e04e823b06162c3c58c809b02ee035c11d809d242e248c86e8ad306e60e6426893211dbe155c2ae9317004e02dc5c385c9017d0dce581850d157e042c26f4177813a05dc2f18a7682ef027434381770477027432c8a770bc602741b9823a849f23a46a9423b84761e6404e80d70cbe026c295824f0d0200d431f4659849e027411d86810f32026c29580350596357406b865f0c7f3024548424f8476026c12786a314ed093e11d8799013a0b343408f43292508ee04d852b006a027432c82cd0c7e213c1278bd10476088c4db463f8cb218fc04d46598cb246a226fc4df16051966581809b157e042c58c852b15a614148fe80bb0cb2137e57a8e09001233fc26f4659813647f405d80d70bd61eb42958005073213442e38a9104b6306404a806d1eea1f3c32c47af90ae08f23c4c3cf09f90d7641f879d0e420d723c3c9d116790d763ff87fd06ba0fb23a0c79f15311cce573882115dd152e2a588cc8e5b3244609471f87e2297a389c82110121c3e51d8029143d1c2e3bb84f68db3212c70b439980160e6454846d387b626ec27c45f7983202521ccc6d3001602741628e1f07322a7c2e585f70a5d1b4e0058b0f0b02485a363c249123235f42ae46b1865a0ac494345d39d4616fc2ab454f89ee13e467783e0899b50043ea40b1849203c407680b10896022a257c0150c2a0f62230c5810fb50e3e9dd870b06920e3a214c11107010ca61f48428810316546bc832504c6072c60c836d19860bec7218615010213e204ed1a9013a0ca454882bf12663b1426680d68803096c826922086532a44194809d0a9e1e6c15f8401165a1cd4906440186522c3c05d80d7245a296c55f80bb164e08e4002802d0a9e4aa458c8b031476276420084d118f6031c57a811b0a22042c159840f020e177c75084af0412238c7f08519135d08262888657116222144a1800707e62cf400f8208881f14444968935110a21cc00384951e591006002802d01762c9c2a78b0314b62b9470f87411c090ca6548809d17e6096c3cd82c9054640ec03c81230a5632341ca8c36813b296ca738a77013a2ffc3588a910652100447b4329a9ce29dc52d8ad30a9e02745ff86b116322a4412d8b030592026c23083f1006214346a38411081e2c9c25583cf0176213c2e98b2d17e61b1c1ab86db0e260ca4451806d00a613b421e847e8d634804351c2c9020218fe06b90dd23f9027604e91fc88032e3c5fb409d957e539c53b854f16062b4c52d80bb000a2c9c06b92a9161e186c704809d08022a44266c60d010902765698a5b16062c9c55f8b0f0c36168433a8c7b0b0213342ab86bd1dbe02722fac70f0d6913365698b0314b62afc09f84cc8ba7498454845c9968e430a200c40115c916c62d881ea8803100458c45b181764aa226fcb03164e4aa426f454f8a9e2c9c42692010aa714a4908854f14ee2c9c05d94928a9f2c3c39d80d70f162cb44218b4f234d021615f825b196a0212213c1ef0d6d0f9607d8bde87b31ad435c84a108990eae3e2874e873f32b470f436d85ea0d8c1b082f886170de454842a58526026a06bd1fd161e035c8d342358b16210c44d87af07b211ec79540d78ed22b9406b8529108648420bbccfb1521035e3b491fd01ae2c645728059164e02640bb8a5b15ea2c0c4b38ad30a56539c53b8005046a3d6c048832d0ef2012211ac02d16062c9c32e8b21157e4aa41598b0f0d7e0b520bbc92315a6382478740d795ca1e6406b8681161e08d40bb40f7908a0b2419683ab076603dc1cf8114846b21143c98a7705921324548417796062c9c06b867f15a62c3c3408a5b0c9e026457a8a3b13b2) (q (ReplayFast.packedGroup 6 0x2a0c2b3810b0a22176c4fc892c80e31e64321827b0339015e0288a3080ab098c4bf403b9562542457e40399cea0a4c68a40378df2154c51980771436026c04c824f1086287c0c38ce7017628bc03a80550072015c01b803b00e6310406089ff0a22309c503892f00e23dbc32d8a1280ef026c03a80550072015c01b803b00e631042a98a33018227fc03b8a3b0f2e00a44178a1f176e14445098d7b031101de04d8553146602ec517807500aa00e402b8037007601cc62080c113fe21ec5098f6f140d01d602a803900ae00dc01d80731882154c5198075146e02ec517883f141e01dc51d8815143e3b9c5a880c113fe33c450984d5143616bc62f4077818227fc2a98a3300ea28dc05d8a2f107e283c166880700e6015c02a803b006e00e4a47950b0cb2280c2e4875880eb154c51980c113fe17d43898a0f145e0b343438075143e202ca478a3a80eb154c51980c113fe17d45078713145e1a1c16684bd013501ce2a98a33018227fc3cc868100e6201c441807500ee28dc2fa8713141e17f4517407780e6201c0c88553146603044ff80bb171228bc40b8a0e80eb01cc0c887df018227fc2a98a330d021e6450f85b110160b347a18a3680e7064406089ff0aa628cc34087990326280c5e2850500ea287c03983432242281a03ac553146603044ff81931406357451787990d022f1404e8a3700ea015c02a803b006e01dc01c852d1426542c36686670c7e4cdc3a84193813a0d72039c07300ee061c6de8c24813b03044ff85531466064c7be85050d021e6404e8a1f00e601dc0c385df125a221428183e9166e281a0c9c0c113fe154c0c98a32832303044ff855314661a043cc8a3b032228dc41787bf03270b1450341919476154c51981910eae064a0c8c553146603044ff82cb0321064e6738553146628ec0148a1f0ace28bc0c98397041a154c51980c113fe1a04762803507d6281a0c9c1930aa628cc0148a1f018227fc03a805700aa00ec01b807700721bbc3908b510d821d344b18cfd27aa14147be420d9476154c51980c1202627fa0c9c553146600a450f80c113fe064c8098a0e8327154c519883f104a1f820c6c77b1b9902ce05980528313287c2d18c26830f168c2d48ce680e3345c4ca8ee90dde03044ff807100ee1bcc37b8a2b144e05b43d0860d0c9a31341f486830822284a06cc0d9228d037612d832d22dd0306511841300aa00e402b8037007603746208189146e02ec51780c11426061c50b8e1f1436064c507883f031a28ec0148a15143d06360c48a37017628bc0c98a0f107e06320c9c189146e030406e80bb0302281c3cd86911775061e0c38a1f0a52064c77d8a068327062451b8187143e210c06e8529073e286c02a803900ae00dc01d8c41017628bc0148a3b0dee197403a8077141e20fc1d54187831228dc05d8a2f030e064c67341878182284c02a803900ae00dc01d80dd1882062451b80bb12ce28ba060c0dd031228dc05d8a2f0302061c50f820d147620bc060882d141e1d9c38740c1831228dc1068a3b105e002c6738187143e015401c8057006e00ec06e8c41017628bc32e807500e601dc06086ef00b231fc6a485a10732285c2b189ab0d7a1f5c339805116e21adc17190588733062451b820d1476030405d8059105e015c02a803b006e00e42f583d52a1503060c48a37041a28ec4178ce7030e287c02a803900ae00dc01d80dd188202ec517865d03023ba44ae8963116233f45038399142e14ac6038a6f107a03021ccc07300ee146c2b185e0841b061c50f8189146e02ec5178193902a063651180550072015c01b803b01ba31040c48a37017628bc37b865d1dd225645df895d128622740aa8a0707aa4e5484841878a5a00a451d8189146e210c06e839f1436015401c8057006e00ec62080bb145e1bdc32e807500ee0eac40b8a0f06fa281a06ec70f073203720a0c3db09e5037601c803b00aa015c01b950b0826037401c803b00aa015c01b950b09be04d40a081870cd228bc05d86a2830f00e402b803b00aa00dc5a8807500ee0834458895d0f1628dc05d8a2f00b21afc3a541418f3200e402b803b00aa00dc06e8b512a16137c09a818100ea01dc15481410c9e19e433f8a2f00b2284c35f86590e96280c4ae88b10f161e4451b8a170132286c0c387c10a52064c50784c9140d061e03a8807105e210c51d8a1f0b4a36620a0c2a90f3200e401d805500ae00dca8580dd0f7e1f0c40387c50a0a287c0a088b519fa309c3c58a37013220bc50d85a51475050615480390076015402b80372a1606343348187145e05040808a02831b137c09a818100ea01c40c68155111a18442f1814e911b1e649c082af0566280c50393b7141d1f8651b80bb145d1f161598851141d137e26f870f940619663c98a228beb2094406870e89bf1be42a98a330f8a037405d87e1145e283c2fa82b312ca21cc26f86588f8b1f145178713146e1f84507883f902e20b438747e1865a48ba3e2c799017619e44788ba5146e287c4128a0e8beb00e402b803b00aa00dc5a8873b00b201d403b874d0d7e288a26fc2ff065a526c50740dd81ba1be21cbc78d142d062602b8055007600dc01c878b2a1505060a0807500e20abc0c4435d8f1e28da0c8c78f1405037e30685f481bb288c26f8a2f01ba037c5078829105a205c3878a3281bf) (ReplayFast.packedGroup 6 0x1f7c3c28a9d00221af45848927101e32ec4c5894b0d3a06f40df92ea8a3f1f7c3c286bd13824a2c0ca809b012e2d1c5d08b071612249c21a8433101e32ec4c5894b0d3a104e0de81bf0bf90d4e1ae841305be06f41d9408f9022065421884330f0a2a744e08ab325b20adc0858bdb131a262c4c88993185622ec67e88730f52176c2ef8387071614dc18185450e8a0b7c460890b037a023c33b84b88023065429987850f4a004404d8f05143a43548dd40118f0a4a2c04d87db065a2acc3ea8807277e016c3d2842f00222a1496c91bb1066327457b8b0916620adc0e1892d06a62b1c085851e86a70f7c23f84ab18e1070e3d28c2b0f520226599911d0c7100460ca853300221e14945809b0fb60cb455982ff0faa201c02d8a9d138210bc0448b0f1d820d4c4c58537117622f416d81b506562c1c35c80870ef61df43098161812a022a044c7852516026c3ed832d15660bfc3ea8807277e20cc64e8af7161202243bb877f018e2cc415b8161150a0af40b282a282c31e94527863902c102263c287a5085e026c04483df158e0cfc08582b70b661492044c09b09e611fc28284ab02160adc4b08386810f185435c40118f0a4a2c3ed832d066a0bfc3ea880700b61e9405380c50022004c044806701fa03ec043835323762a14956879f108e201415382bd0c7a05e20cac785085e026c77681c3032a002c268858108c2155c3ea855d05fe168440380a725162c3c02d832d06a72a7455992d905ba39647604261868e356a0e1ceed0f0a0984574809b09a210bc2c0855d0aae1684005878525162c3ca0287cf03861b8c3708bfb17420bb45a6864b156610dc05b8a9d1d8226346158a850a0a096c147828b05520af43d48a19048e194c20a8cb28387026c94594050f0a002c587842f0b0213442ab85a10f4a2c240e180510dba11ec86b8b07124e1ecc898825b197621644c5834f1296419a0e1c78501364a2ca02800b09a210bc2c0855d0f4a070c42c86b103f6192c18fd2371509070e04d94050f9e13442c08ea30aba155c3d285b50bda0be498b8b4d038609741b690d684c3026c4038195280a4a2a0fec0bf0d8d04c602c8260817b098c09882f88163134403380bd016200540fe831f04ba17c407f8c570abe16041e587810092431a18fc1fd0162005405e91e30b02026462b900521ad07f605884d12a1e112c3098ea32162072c96181fd1ead04c61b185f0816302f40058163026202c462b93a10b023c740e5835300ea0c7c8f140b18262058c26880ff10fa02c4751413182c602f403484d1142203fc17e855b02621c4c02487808e2713440b18069142203fc43e8ea3089e013c05e855b22ae13ec26d80bd1816431a130c261163902c605e82f71e3a110c7ac80b100a51a8e15182a102aa1a8a37dc6fb29891c3e57f932d0b46002c578470d8032241a37cc6f71e9101c61dc848b008a01c2379c30d1a951a8e1a1863e8cb32c2405d8b0c8c9b0ecc1ae44bd8d0e0b2c25e462d8c5a292c5288a5510f6291a31fd2e10c4d18b652a880914b100de01b87868c5700dc386440f806e103a2fec0371679082601b820888cb00dc23245f5806e393a258c0370961178e01b8d428a8b00dc2a240ad806e02b209ec0370279050e01b81428b9300dc42e4553806e401a296c0372299146e01b8f78809700dc025401f806e007a26fc0371e5910a601b8e94882700dc7124411806e23421eac03716750ef601b8886876700dc42f4019806e00621cfc03710cd0e6601b887e808b00dc0224397806e21e21aec03710ed0ce601b8e14865700dc62d42e18b024efc6e98ed084db0ce45584235a75e2c4432d8aca8173334c9c240498f2e009c3cd87990eee3b1c1708a8f01762a2c37b832b005a08d470f84d5013202e42c0824f0326360c3d6899326424c5c43983bd04da01244df92d684db135431642358f2e009c763879b05c22a3c05d8a8b0dee1e645408235256620545418c931dce29fc542862b0e7a29f429688c7297108d63cd8a8529721e6c1708a8f04da2a0c11a809a84db1e6c1708a8f01761e5c0138a810b5e1e6498d898d110a3b1c2e6800914fa09b452e809b00931e6c1708a8f01763b1c3bc8777009214ac1998f2b1af230b2024c52b00910cae3cd82e1151e00141f3431587be11fa170c79b204109ee2bb8e1e848f091c7288a4e841b03ec5ec419d813606740c481490246097c84a820d04f6448c82f90d506463cac14083c308f60b843bb84fa85c30a8c86b427b841a4be40c4420da18e06760c48123028e00a4013819d041a2e5477c420d8052009c40380bb041a1a4485792b2841b02ec014802728264aca0cec1890052009c4788cb52565066e6c68ac4831306240918b9503272a0c53d882d104a2a2c05d8a8e8313064c409879f0311064e12f8127100e27ac40f881321ce002c18a419195f23aec58a418995060b84546418780160cb441a842881830cb41958743076607dc19540b99c3e14a4421839e815f0afc3bf87770ef6021481d409d95c629a203bc1d3039602e4057844100a501d6033806906da0dda039caef01762bc2038c9070871003603986810c1a1c8403889ad202600a43cc880724523214710800d033501ce340860d0e4201c44d68a8f0e4218344d6800b150200a43408721202618344d687990c860fa4005887114f6))) (q (q (ReplayFast.packedGroup 6 0x3ff2177c09b16da0bbc063809501bf183c662408980220b7c0dc809b096e162c387848d0fbe204c57f8d7903be02b431c8b230b2a2e842c08af10ac210bc5858a570cde2b3c0698f2b0c9e195c58a8401157618644e884f11a1e01bc06f8b1d08620224552904305de0d0c0538adf18490226760898b117a252c758832b01120d7225bc2df013610bc00881b9015a18e45918b0b14ae19bc56780d31e56195c58a864f096e1f6c200809b0dc62e8404b828f029a423430882ed0136191c32284150e1512de32781b91616295c3378acf0cae2c5420086391646026c3ed86e31742025c14784fb211a1dec3bb82ed0c89034e2c986e107be4f02056c01105be06e4246842f013612dc17f83231e560cd455284570b2602b4069833f07be149c2618f170f9e11fa069d2f905bd02b60088abb068e1f7c4e88aff10261c3c4f1810b184a26344c58991110a22ec67e850305ba176c1dc853701a602b225bc01105be06e4585851f00220b7c2928acf0caa12dc58a4525802210bc04d8525151a096c15e9305051635e404b84ef17424f04029452581361494546854584b60af49828d790fb5149604d86e3174235e404b84f7018e051c864451f8372147a246c2df0022026c0dc848d0c722f8c591448d83721234424851f966612de88e8a8c891b06e404d80e917c62cca241caff0b4216946578af088bb117433489da88bb295432b8b128373193c024824b013602ec22e84830a56340c5f88035059612343338b1303722a2a246cac9037229f2241c45d0c9e012405d8bc519f62a2c3348a4088bb193c22e8cfb15091176327804904962acc04d885315ee1f1c32c882d000a00b405d85050a562b1c5f884b51106042c4178b0f0b5236f476042df85be116e3c58a85218e478c327809b19f614ac22d885512662fc222dc78b0136193c67d852b158e00d42948505215e201c15f82791612196c582839d037109e63c58af704b60afc024809b1aba54242838b0515662c3c1f8810b231e224c52f867106864b64583827915d110a63d080c702e6063209dc92b117a04ec29e442580222a321ffc77702ce031a1c5cde508b2120c326431f863e2b121a9caab0cea2ae218fc66315f10b7e0088b2905be2c5c024809b23c62c3432886550cae4a645688a590a56124216fc0111652026c8f18b0d05be14ac568866f0cce29646ae929885bf478c32788da85630de4547416782ce3952008c7830f0a004458642998f421912115c36b08b5084608f85fc83f70ecc77541e394b62f6c52141c3813606fe41a8bb30fae06562c98bce82bb10c4285832b0a6e0d4a047c48d09163412022c0ed066d00463c2809b0022162c57b8045156620ac59881950a66287494585931e56158404782b7125a24ac4948a85117a2efc12d815d22922c3c7b98bdb153905760e18b08808b026c008858b0f0a2cc40ca8533143a2bdc6bc81df2516164c2b089c10f4a0114584882703c62c3c0ae81bf1509078e41a8b9103f6037454241bf84b601845278639190105764b48973177e33f4107810702b9023e57b8b3119b1022628d869c808b1e1404d80110b164a2c6bc85931e560934424856d05762a12008c0112516065429987850f4a026c02285a11e0a28748dd8d7125f201f482f8833084a3cac19a84770c0e3cd43cf8a84808b1e14008928b032a14cc04d804501122a141918feb246e44ac1a782b1168e402c1ff904281130114945832304ba1e1400881950f4a10bc04d808923762a143cf8a3906ca0a8415382bd1b3a086c0638daf16be05e2044c08f0f0a2acc94583230fb2201c3c28b0925161e9454281030fc6263461580891669040e3ef809b0dde517c7378b87160a183406392c4811f4a2c19187d904ba1e14299809b0dc61b845d088310dae0bb497c875d0ec20c6404b8b0f160e2cc42e18393150a0af450c806f211a049c821836d053212a49c083e9160a194c3574045a5161e143d2809b008a46ec03e8ab3011e201c41490e71611023e3c2928b0f4a01148dd807d0022065404d808f0fb217ac873869302220bfc583845708ee10cc3c28b0915661e948dd8a9d1382145c54282b703c62bdc08181be83c71e7c04d87411e2e3cd42938607158e44941f68c5f219a2c120dfc92111c6042c75885530719023e3c2928b0f4a01148dd807d00221af4419883115ee2cc404781038f0a2c24559928b150a0adc0e1408f8f0a2c245598a9d11c624b4638808f0f0a2acc4e0873f056e042c1c585190719023e3c28a9d032a2484758895d125a2c240478ab313824a2c3d2810308b2154c3a48b33042218e2081c5d70e9a15942a9408f8f0a2acc24584830a0622144968c70808b1e1454e80110d7a2704945851f011e2c1c7ee86d7168e201c3e78b09037e26344c788851a2e040c0f18045091a122c24185030f4e1d1a0f1c3b91a39040e3c2928b00222a7428f808f160e3f7440381bf132233f44c588bd131a30ac36b8b090f9e2d1c0ca87a50136117475780a701e6040c2878af71dce17fc0878ab30b1a2a1478580c7166a051c31c41bf8fce0c7c96c40458196065421c890712022354022890908523ec44c5898f132222ec68b8cfd037e0b7c0f182dc837f029c29b80f30032040c37f822b0a1e12da047c7852516026c0df8be325f22bdc598808e837f065421984350d2e) (ReplayFast.packedGroup 6 0x12540ae847302f61efc080809b0a5600d4294802509de091442b92411b6a0e747f1424582f6040404d852b006a04dc92084f518120ed2012c09b000614ac01a847302ba04042728025026e490427a8c08804b11cc0018101092a1efc04d852902ba215c012831706210096001809b0a5210bc24a847309ca14ac0b380350f7e04040ae8857048a009421b8e09073a009c94c88070a0a022401682550c1e183404a80592416377427d898d1316263c2b0893b117a252c68b802120424ebc54082f1161909560138781244217041f48503110a26346ee8d1f04a910de080809b040210dc30686b922ee27a49ac8a29145a5162272c15d08e6000c04d83b5248111ce0ae91e288031c8c35d427394b21e3c51f4255804e48943f1415d84e605741f341b994e21e4c32c41ad93a6293a0aec003000a125413981b90136214c05d842f02ba00cc272852b03ca100408e8255100e2e040138e09035a18346ee8473131a0fa444285030a222a0a272c09b092a000c429815d04e6092c2724551896a358464441ad813601a40d6877d0c22183c3068095011603142ca8274835b01ac3c081ad27010956002809b0b0202642ab855f0c1a171c5eb415d800600140dc80bb092a10bc04d829302ce09540ae85810402155c3068bd682bb000c05d849501360a4c1258255090200141398883105e009c4038bc50a0a00b44298089002238242a88de115062a143778723131a262c4c8893b117622f44a58cfd151609c4a798eb10d7e2e14010815c84ab000c24a8883105e009c403809b052600d45e282cb0496001413981b910a602ec044842f0abe38242a88de1150a09544c6863d0c8224ec3c092210b820f3c1ee84ef09d63cac9df82910d7a4dba2afc5810ba515460138505005a004404d8e091bc22a0c542898d1316264444288bb117a252c67e8a8b04e23ac4281800107d2122c321860d00b253cc0ae8b8484e706e4001809b04e644741da452594d629c45308a3f14c6299c2d2861a84e7026c0018495037236d428f885326f62eec05d8089085e09cc5358a7114c251f45718a3f0c3608e4531852b023a28240138a67048200b4962860d00b251dc45b451f8ee23dbc01a42738136214c9bd87c70f2619645dd8ab3105a02ec52784e90a562b1c2c888b511ce3544139840c89d32eec3e386591da6293c04d803310a64dec2888ab3105a02ec044842f023a28240138e0915d20904016810307561f8c25584b5131a2b1c4428a008373026c24a800310a61dec06381b9196a10a40b98cb10a56079432283e9023a201c377802718f61f8c4c688850a060ffe288937a8373125400181b904960f9a0dcc09b000606e429583ff092a214c272c0bb096f2a0c5428a7b15162904438861b14f906e604d84950006214c05d811d0f7a009c63d8807108a06e425b8005266a37844c98873150647dc54544b7896e06e604d80c702ce2f14a5c81b8896f1ef44228d4080070044001928e883310a49a740038136431c00186110c1e025420c92370849106600880030c1a2c74308809b0c1e02543be877b218e2c2c55d83b7884a447452b813b0b26428c1db805b154904ee04d80951e560a3c0a68a1921562fa423088070ac2162c5788aff0e1e278c09d43b78ef6026c2c990a309f613dc87283df0a624be44198b2316560d1c2fc42f186562e12143c011036d000e00881b7218e1254008809b0f02031c00182871e560a3c86484e700a607c41788132850f004404d84950f02031c14382f182e62a32143c051013612543c080c700062d5425b84d109a6004421790c7161604cc71780d305e21b7414381d909c63e52178c0d30b2643943ed805b08fe0cb487184c317da2162143c09b164619241f486450dde06d402886dd08ee2c740ec82f1085a2e14191905f006625349928aff13c627e2001c4b7013612543c084d3018e431c0a38123029219247178d79000613f404b82870066014c27384770859000e20483e90136031c0a48d79002210bc28284190a4e1c3c28189131272000c23f93be8007026c0638011026a046c58589d10112137435e861f07ae0edc00144b78022026c24a878109a22bc426980c7218e2c2c04483cf09d2139486784b7026a048c3228e2f0dde0f7c79593bf0d260bb435e86e9100e187c390893716562efc7fd44b7813613a400890c7051e3cac1ef84291519125600880491c55123604d8d790fa21f221c5c32d1ec104ee09d8cd886a74b3c9ef434d809216fc17c91830c6d0bbe48e85de85bf300c01640ad86a62912044c2df002210bc044928f01760bbc024864f01362fc429587bd108a1544403811d004e02b43e386590f8629ac4298af7138228241678ae9143a0484288802d02063fec4c8899319fa21cc9fb42ef8c9e012405687c70cb206e4563865b160a059c01a8771150906e604d852b17ce2a12056c09b01761e4c53886670cd2298c51f852b17ce2972044c2df0c9e004404d81b901122cac8a48b23067e2ccc31c819f1519022616f81b900222c2c4e8864f085e026c3ef848d157602b452b86390cae19bc5918b15159e100406984b70ac216042ca8d790b162bc40ef8aff10261c3c04482ef154a3b044c58991132622f467e88731d6212541c542ef80222bc4795842f01360bbc0538cd70a7a031c45e898b184a2a341a192c5069a)) (q (ReplayFast.packedGroup 6 0x1bc44bd895b12ca252c4398b85036a0acc72382d505fe28e455241958efa1dd452b90c701363ad4309809509f6065417f8f2b1c8e0f7c4738591159d06563ed8a19051d017e0088abb218e026c2c5805f229227ac54680110136431c8a48b230b162bfc2c98f2b0ac2295c0228af10216065438785db125624d445e88730a7a391c7f080a705ae312c5524195a18e026c2c589e280bf004404d90c70b162bfc2c98f2b0ac22aec0ae877d008a2bc42178b2b1026120c10e810b00bd05760088a57218e0114578809b084a096c9568781165616bc0ae85610b26162c7958aff13c6065455d88130216176c10ec92b125222f45df8f731d822a920cac09b218e162c2c989e300224ab4595804515e216bc0018b15011210bc5f1923723e22c8c27880950dee37bc1e6415d80222cac0228af10b5e2c2c8638003162a2744044809b02ba2f8c1c58c111646278c40386f7011e341414a83b9067105760088b2b218e01145788003162a022404d8abb018a2c8c89186f71ce622dc56786bd21ca4efc0bb8858818b004455d8b2b008a2bc42d78b0b218e000c58a808925f2278c409808f071e03140ac81210dae2c7421a80368243431c97c80111656000c58a842f01364efc02d80d30ad50316008804515e216bc8638003162a0224217809b0f6234a45678b1d01a61b5c9df408380a21532022d0c70022002c595809b09a2000c21785810aae16849479405100e011412e805b1e462d1c5d08b1d0536435c9c6898b1296419c1a784c50b6a2162022c09b00224a3ca028807085e13442c085570b421574053800b16562a9402287db05fe0cb455d82611d81011604d84d10b0210bc97b8011251e50142ab813b0bda002c02286d70b322162022c09b00224a3ca0287cf0d7a13442c0842f25ee13ec1e78557100e2c2c2d0800b1656000c58a8089163a364c4c6893b0c3e04d40db828e80070044062928f018a000c04d91e3008a1ed4081822d01060f9a081c24f0131020e0628003217619e40dc867f0e32026c022852926f612d4041826b105a1ed434081ad23c60124299815d11d215d401381030a49011606280030cfe19e4340808304d6478c024842f008a08943e0937b100e20bc013812107cd040e3c98239011210bc1d58103005a4b647188e3517b504860d690bb0372478c04d8a090a4a08b43c985a5158e12d42908121021600b42ef8103125e345c44540458106031400186790d0219fc3db8045059e1dfc04d91e3195a08b48a3826307464dec0ae88dd1aea153c07689ba808b000c062809b23c61edc656822d010619e4340867f0092065431783a326f6057430688dd11d2142463c93fd1aea04cc0e48549008a2ec20aec1ad217606e48f18059141a057435e8db30d7e1f5c55982ff105a222c0f0cd2d1c8d05760d6808902ba1e4c5638ab31da612d4290810b105a078429a82ee82bb29ac531815d14c1065606283e6810703148f1808302f73d6c1f340838106000c062804901361eec1f3862f0545020e0018679018a478c04d90dd108a06346bf804907064dec340867f0efa1dfc04187bb07ce4d3c4dd842109f61f641ee8bce8107026c8f190dd1eb605ec9eb8082831b026c3eb81950fa9020e3bf809b200235fc27c84db010505ee04d91e321ba06b485d81b91b4a0c6c35e802714fa0f4c54440c58006026c062817b0f6a1a042948245031a490487281f781ee30440fb8d78841b1c846f640878d7a021c905418d813605ec0018681018a091433c87b50cfe063492041dd84be18443c0417b80222744062850504de000c31080890136431c3e38b0b03ba1dec3bb877f018e1344271811b15e210943179237157607f452b817b081219ec2938b2313ca2bfc38789eb04721bbc10689171236221468b8873125a1d3c7308cbf1fc226bc08386d10a32012a106c8f50a0507f60a3924683bb026c0ee821f092a0a1c3c041dd8022431c585809b084a1e8412d92370a121e0455d8b1d0c22183c1db417b8a624be434a4161812a13da09dc09b0b024c5a062c01102f610bc12a800301362a343d0825b0c5e447415382a305762aec0ee81fd027603ec06291ef1da104ee04d813b0ef6031c0998285050205246bc93e70fb613f43ec869508f6105c02986e910c603cc4828375021e216209dc09b0f0218443078160818b026c07d820d018a0324063804f027507f61a1801102f6295c12d842f04aa2c2c0018323098a39241b28363165607f410e8b230bf22c74178c60d0801087604d900b21ce4f9c2c98595091a030c063813a83fb026c268858126424b1428486110c1e07f20eec01102f60aec55d834314ae10bc12a8b0b0006026c037821d03ba0c8c7ca8365012e2cac1788d7927ce369c59185f916390bc6191809b03e2071c27380950c1e4b120eec06f04b61e8404d82f1051e025c188805303e2139c28487810c220772188c09b00a2164c6d381d885e30a0c79590e30b2617ac30684fd18b2434212ad0c702f7000c340817b01360914920417b809205ec3e080030d02026c33f86790122210c25b8245876a32d4063417b800619e4340867f0f6e0b2415f817b031b012404d8383096d057630d85350ff500968ca80292451000e001815d08e6009467d9240804b11cc0ae8003092a026c295817b004a1dfc063818d09c6048c14640258006) (ReplayFast.packedGroup 6 0x1c6440a8230836f21140fb419d806e0264704802701760164001808925524e344c6894319323eac9768793032a4764002802d033a1afc59f419d811238249c6898d12863264976898f1a2e39844c588bd12762ef49d780210e9210cc7588552832b2b3429091b08243408c56640e1809200a4623882f01760d34634858e80bf10444a1805f0a7a234c73c4037802200dc947405f886210d4044852d015212c43819436806f004404d90c7006e2c8c8a48be31576439c403805f0fa21f3c090405f8022431c01b8b2300be06dc546809b057a50d41458d79012e01165d087da806f017c86380110136067487280371af21f449e740378022431c01b819d00be10bc04d93bf008a2b3c1ef847f151a12ec12d82bd0f3e08ac1504045802200dc0228af101c22bfc0018b150412431c0ce81c3157614840ca419d81c200dc02f90c701360674163807d106a10820cec01100be431c04d819d1af2407c9e741a7860a02a474c8386833b004455d819d01c200dc104805f1616431c0228af10006026c0fd83db07be4884795801115762bfc38789e3151a0af43cf81a7051507ee0088abb15fe026c38789e3151a1e7c0d381fd03c3031c27d41a78d7a026c04b8b4700222c5458e86f1086210d45468089011e1cec4e881a7020e154c5e6874902aa25744a185b6834f004458a8b1d0de21cec4e88089125a24ac49789431296069c2db82111709067600880e115fe08240228af100062c545678513032b35ec0a1c4b5119d038601b805f218e00440018b150112026c2c5905f106643540ca8f2b066a17ac23d8477163a078437884f3033a14142938775043900de1048011008a2bc40018b1501122cac37b8e730022431c01b809b0b9a000c58a8b2b04122c2c0228af1011210bc56781430d7a1bdc7fd898d131e250c070899e8287162c9df83df1f9d03862458d170dee069c3a3845903f500de0088003162a2cac37b82090e76017c0c08b0b218e09bc0228af113a2022404d84dd15fe16943f1898d1316263c49d8943117a252c68b889d133e39842458037157621642f590e5163a1af45c282371912069c0da811f0bea0f5c30f8135028603847588aa4806f431c196801100062c545958b0b0dee08240228af115fe16943f1898d1286267c1dc848b07d222744c78d171316252c02f8089085e026c12a87db0d7a32240d38acf044a1b7458e8a21006d089611d822500c10956008842f013615842c986f904760184567822587b61702104c73b218e00441048b2b224620540ca8afe8413026c863880721ca017c008820915760b1c0ca842118210826008809b218e201c2f58b1d0e760444872805f00062c541bd89eb0b161a4c23d847703c213cc0ce85270eea2b3c79a8c6518bd078604d80c71e2e138c0fe8a8c833b4ab4212405fa18e000c04d805f0ef61ddc3bf80c702ba089412a914903c2201c0ce89eb0bd643943ec869308ee1094549942f1bea447c1f6860683c3004404d90c704aa452459182251576017c3bd8a57161601145788003162a10bc10481e1159e097c9c28947128622044ae80091b0a2bfc35e90d4841300441128abb14ae026c863825522922c8c11c805f02ba031c08d8b0b008a2bc40018b1513a202242178f2b277e417c35e8aff0e1e09843a4895d12c6278c67e82b30216023c0838ea1041109860ae93bf1e561dec37786f1163a1aec5a3806f21910786008809b218e09548a48b2300be1dec0018b15085e078412fc6ef0de22c7436e86b283c3026c1ef8011044a2aec52b90c704aa4524591823900062c5404481e10d7a11dc3a4895d128618941f48c8283c3004452b809b218e09548a48b2300be05741128abb07be08e4044842f0fb6435423f82ff15fe12ac0f0874e84ab00441128abb0136431c02f815d14ae01145788003162a02242178b2b04aa3cac12f8b23224608e437b824f075639cc35e84ab062a2b3a12fc011044a2aec59590c704aa0c8c55283471e56026c0018b15085e4be4069881326a509560088b2b044a2aec04d90c700be0574063811b14ae2c2c0228af100062c5404487d90fb6201c35e838f049e2c8c36b8b1d086a10cc01b42258136431c02f815d0022031c08d8a57161601145788003162a27440448be3032a2c8c4f1870f182201f44038b2b0dee0a54682815b09bd057620180c680bf004452b90c70136017c196819502ba15846bc81df044a2cac41a81c308420aec546422580222bfc863809b17c62c8c585804515e2000c58a89d1011210bc37b8483102a1f8c4c6898b131e250c45e8d17133e3b8429e8e61151a0ee4053852d22562a920aec011218e017c196815d0fb62a3406e81271431065604d80c58b160e2a02fc01114ae431c0228af100062c540448abb00be065459582250fb21f6c40386bd018a2c8c127c6f7116d08960088b2b1576431c0228af100062c544e8842f01360bfc1918aa5068e089457f848317b6262c45d88bd05ba0b6c29b832b163a17ac0628858844b2aec5958323154a0d1c17f92f91646448c37b823913ba0acc81e419580be05743ba90c70022000c58a808901364524591819520be20cc86a8f2b066a17ac23d8477163a13cc37885050a4e087679a8ccd159d0656008809b218e4524591805f1576057452b8b0b00062c540448aff13d610940ca8b1d0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc04d801121ba02ec3e38003085e01c40208afd03722ae458980050bd600b4403882f004e0d1c09d86ef033a2a2c04790f52459067605d804901360a4c4498acc827700dc04d80110f8e02ec02081b90bd620bc0138807000a00b40018b1321ba2ae404485d9131a250c3138155011f2e54545405f81760124149919e8083026c01b80710022437434b804900060224020834300be04ec135819d105a009c4178c7f0c6e23a446e86ef0b4200b417f8345034e1e4c536810b0a22408c0478d050e320f541dc8bb711aa06b441e843904721b3ca6741a7800600dc008809b00e2010409d805f033a009c1a1882f0c6e31fc86e826b11d200b41a288dd05fe1684377882d0d2e01240448a6b160a408c156810b0a221c640478d05176e0f541dc8ed311aa533c22f8438833b00dc04d801121ba09ac1a186970176012400180890fbe20540ab88e906920f9c1318db11af2182411685a5033a2c14a2f87e3131a250c3138155053e1edc3dc82c509d1067640a80890f2629b473e87e3131a263c4a18d170c4a398424583b903331c3421c4157805a4b641a3875282770d0c04d90dd000a17ac0168807105e009c980932f25b20d1c37b909102aa22745b3898f18d5017e04d90dd26f62ac400285eb005a20bc1a380268083026c01b807100224374001808900be17ac403882f004e055c37b87e5131a250c313815500822e545414041806e026c008805f0bd620bc013842f0006437440381570dee02243f2898d1286189c0aa8885027601045ca8a7a8277001404d807109a2160409d855f0aae14142958e070b42424496d4041813600dc038801100be17ac4178003004e201c86e81570dee1f944c68089128638243138155110a00140168697009201041498bcd030b144496d40418dee1f944c988731fc202244c689430c4a0ee4245899119fa263c68b8a4f133a292c73080410a220c0c3154157813601c405d8ab523fe2be405d80491322264c67e88731fc2294414991bf023f14446f1405f813600dc038800300be4d92038c04919f1017e01b807102ae026c00890dd0d2e02ec3e38003011210bc9bd805f020623a446e822d005a0bfc6ba8041023e009c63f86370b461ca439382f9099607dc07e86bd0faa35e40f7902307ce1ae438c884720c647948798ff0823f20543f24041811226344c589431176189c31282db09160ee4105811f07aa235443080410871055e37786f718fe009a02fd37b006e026c403882f004e017c1f388931ede1c6202fc037105e009c37b88070fca264c439898f1a2e026c00890dd011206b461f81990f26017a038c0370136004486e808900e2055c403882f1086009c9bd86f70fca263c68b8c3f19121c647b783e682af01c401b809b0022437405d87c70092000c04481030706055c01386f703ed055e04d803700920e0c9bd801111ba23a408190dd01761f1c0018089085e055c2c78185168e1b7c80f834d01da01ac459819d0d761dec30984f709f614ac800419d85fe00b402481b5145a28c416d88bb195223840d681990f26313c55941999fc229820c2c42720b1055e37781f680e300dc04d801121ba02ec001842f0d7a017c3c98a6100e223a446e87d524fe35e40f786b702421c9c11583e682434c541ba40718176026c403882f1086009c9bd86f70fca264c4398fe1035a0f9c7b7860480bf117c01b809b0022437434b80bb011227045358ab3055a017c403882f1086009ca2f937b0fca26344c9894310e6189437981e700e1017e535809b21ba2acc15689c10d7a1a5c3e3804902060e0c47487d5045a4dec0168d79105a042c0d381df0732254c36a4011806e02ec3e380490006026c04c8183002220bc6238343033a048435e90e50fae1f540c281b9141a08b49bd946905fe158401686bf0d8a168c4e08b0500be2aca090c19d000600dc00880e1090201240c18c47068620bc04c80bb00b21f1c044809b03ee001401688b3180e42bc282852b0d2207ec0ab8afd130e04845894157813600dc295850500b2000c0ab826d0422066457585a315f1084656185a31589066612d8049270a250445d8bcd0332472c17f82dd0a722b9c4168b4882af02240ab8ab515922be4a4182099bc6257c644415781123444682819b158626c45628aab15960ee42188209046e1d1c3a486fb02ae24d45d34157914a055c2a9420992ba256c4b18943129633f4285862a83f72c1450e8d11158d07de024809b037208b49bd85a303f61e4c5828ab3105a408c0fb8ac683f74dec024809b28fa298453690230e3207de5db81ad168630fa0cec003006e00440248183188e026c0e181b706b60f9a0c6c6bf1565061604d87d7217e1f52008c0370022060e0248cf90135004601b8027013202ec02c804900060224008809b1c1206340ce92a9271a26344a181f7000a0a4c01689f70c4e07ec57e8ab900e62a2c52a8241057e096c1598183030a24c20fdc02d004e07ec5768ab714a608e41208afa83f7009ca0e8a85266a29ec2fc8a4083ef00dc05d8003271a264c439898f1a2e067401b8099045a28343e380bb03720164001808901360f9c7b781ad187e19b4a3486bf13822c1455991ad081a056c18684b0833b026c295817b809202440bd418d806e02647048027017601643e3808901360674422818d0d7a06dc0dc8a0d26f6) (q (ReplayFast.packedGroup 6 0xcb43ed80ef0b2a35e410b8115246e43743d18c18822b025430986b50d724c54250811505f24ca410c82850751085e19687db01de0c3c70b8be307362eb404a86130d6a1ae48fc896e83e7437494841c9a1ba2f8c19f41b7858226a20d8c7a513c5061e04687888223164c6bc8581218a335c5b640ef8b2635e42c081c9095d03ae3bd84f680e706bc0f981b080db2ba410b8a4b003600a45738073055a2bbc4558af3105e03ac557882d047201b457680650d7e1e4c3a48a6712ca044443980ef127a0e02077c8ab15e60ab4574821700361e4c533882f150202be60390af0a560914348406d803622ac579882f00da17ac116406d803600a44558af3105e02bc3ec838101de0f140368a66815f22ac5798ae9015e1b747958280815f085c00d802911562bcc417867316e22fb412a8a67150248b44a280ae81d7085c00d82ad11562bcc11680d580520f8c0db80eb030d01ce10b87a5191601cc22d8af280372ba43d2827101aa2b9c024822d013620e411d801b01aa2b9c013821714962ba455784750bf22bb41fc8d2084772ba4690823b065a08b211dc2ff04ca006c0138475155e0354573821714962ba43d287c700e602ec4218239102e0acc1c288e51a2e1e4c5338b4f15da0194a6f401b95d2348416980d515ce009c10b87a500e600142f2801b155e08ec3e9401b902e006a06acae90f4a0354138c0731a4103565748d2119aa2b54013821714962ba402487a501aa211486e8aed0d7e08b461b83d31aad03565578271050e0352163c263000a0124306891518f21b7c0b981d31935006e39d821714962ba4576805900350a1e574800505031e4c5334271842e0acc52540d5804e11d40168a81042e292c5578239102a322c57489b904e22bac37b838f0bb2263c4c98d1710e64e3c3a786d101a909c6013881519aa2b542e68217045a09c463d83b481d702ec42282c9065a03047ee80eb070109c65578217149600b423a91b51d8109966908ae8842f3034132856115d201241438217176e2b0c1638aeb045a0b2c6b587c115de0a0401382dd04e201642f58d2084e32bbc57485cd0ac21e949c28b49128e17443998cfd04e201f457942dd95d21af436687d515e50b560248cea858f012410b823d05b9085e02482d514ce0b2c149803515020b1c6ae868122420e74628821718110b1e57482c715d50b5613782d515d60b7654082db908236d428f42d595d20b1e1568aef0502009c4178d2085030a1c5748d4505010ab657480bb1a410a1e5748ae7050e14a402487c1058a2a02132c26504590a065618f6f1501099613288070092335456a829315862ba414084bd109e20dc6ae849115ce2abc7048aeb0a0a042c32a83f10bb62a044968943187218a2140c26515d20a04143c8431a410a0657782650092335456a829315862b9c28684b511562bcc002882f108a00b40138e09165e2aba132c04919aa2b541498ac305962ba42e587c10f7e35ac575852915de2b9c6a2802711562bcc2f58aed00b21d6435f87ed1691098683b802c84bf3a5c67b834a80db01b454042558f2a2b52129c3651b6e129ca5393dd01fa3252017c02f0a963d1a120c02901760d6c047423b869e2a0211bc4b5046324fc30e4225968e1b7c0248d79176e308c06380932225087602487d50fae03c46ba83370ce607bc61183d883f701ac03385be828b20d43ec87d703f6502c41a821d1aee05142f489e0843b20d44d1847d1afe1ba40a283a7151907ee41a87d90fae397c36f80eb28160eb41d78a8d19220b0412941cda46a073495141918322520c05d8b1283cf3ac4761810683770fc435741a3837a06ec25840f78f1627c45598ae9104a338a044c6c10aa1021e58b8af914a242f455a403781760afc06e884501ee068c264401191e60ef2001c089000600dc0088087248207ec10e8ad1160214848f1880303ce470c61c87b083cf2b44580852123c6002c61c81e6843b00440fd808715a24904001880323c600dc0248089085e026c01485291ea60844013860b19f60094739869116c63bfc10084d11de6182497b41fb8022478c92080370006200c0438049011210bc04d878b158e07ec10e8af7005214a47a9802728be0094739902315d2168459c421da5321e2c56388030b9a208410e800b15d227c46bd8f6a843b4a643c58ac71006307c01341fb8f16478c401809b03f6009c1088af70417148410542118a522134603420b901616a44498d310f6107ee8f1825b057e200c024800b00522bdc2908a1d121e1ec2090c1210e4e08aa0fbc2650545079e58b8ad1178e1ec2043c037013600440f38a8f1ede012400191e3057e096c81d80370022079c54791e3172a004401b81e7151e026c29591e319f61a1494c8c07100e096c15f8b0d1ede29640018b17009202242178155024604b40948c8d24d61e0404382ff01da13445798295004e00a441d8ac1157a0acc11c94cf0dde011c5c3942083cf026c01b852b002201240018089085e1e2c8f18803150a0a4c6038cfb0b9e201c342929903ce031c2688ae9172a2fcc09181290686323404382ff072a2acc76982b3049e0e1401388e1005225f44f887ca83cf096c15f8049034f26643c0419d906e2dec2638499115104ee024825d03a631e2047c04917a901c63c785671daa1fbc530404184561fd43fb84a88023) (ReplayFast.packedGroup 6 0x8e7868a87009217340c28237059a54240478a8b10e229f40118159151d008e2b38c1f004601b211bcf0d009208dc158c29307cd08de28885cd10e229ec08582af150e29f492080bb046e2a2a0c2c18514f6042c15782b1151e1734786804910e214442ed892d110a4b6c14991f4830b0ac454785cd1e1a01241669509011e2a2c4388a7d030a208471d42b19e1a14442e6887101762a2c543804902b229ec15783e702160a4c11b8a7c82b33c3405d8a8b059a211470b808f02b10abe53d8193027200a44068a908503096c284427b903e27ac04d880704c3439c94842539e3e4772109c36906ce0be438e86d704a62da424f82130d6d094e36b87750d6a084e17187d68407138438b8be5138e128c11541eb8f1e04e20e0c5a30a1d02c620f84f709f211e42ce80e516c9007e13180b109a2012475987150c1230642c1801f216106be0e98d911ba212ba0ccc5af171e229c43a93bb0e1214ec1f981988157500c101401b8b5e2efc4538c0f003614f460280aa833b0f9417d418f906e012403183a109b1061e41b8be483070984904417f906e05fa08cc6910aea0baa073c0e7023105665448a7d18be2a1a0a8c435082504e60c1800c81b71e4c5824073809200f604894b88037083c1ea400d81362a3c00d800d160208448f1400d8a22003200fc6db039602fc35b8bf508920be2006c5cd007a2c5c006801b161a2cb44ea8049003e201c0f590470676206c1618a590c9e2b449ce85b9238600c443a88f707a20fbc039891716ce4eec31481590bf901ce0068b2d13aa296401e8b1710ea22bc58680490616383c19c8343050218fc12a9248803f1734586803d162e003400d8b2d13aa01242d481390a562b449ce8655182a007c55e884f2a120b0c52c85b9006221d447b83d10bc6263461283431c1d007e01e8b17161a04e42958ad10caa003459685a9182a4e7401a801b13aa007c52c868700e6055406d4073858a01240fb8073035e2e540a840db807a2c5c58681390a562b4432a800d165a16a43d8401f821619542d482b3006221d449488af112223dc75080a507a2036c19c801f031d04e60068b2d0b521734586803d162e006c4ea804924c22af46808a590cae0e3c1598187125a24a44588943177e21d43849347184a1f8c9ce862307aa1a147de88b909fe29d496a82d3038204e426f41878036498455e85cd009200346808a59056600f458b8b0d0cae2b0459685a90bb615840ce8ad1273a00c443a889111ee02940c38ea8833b006c02486850ff10606244815b87664ef201eca8f003624cc8f1401b801a006c912819d2329006e01e815b0a520ac400d415b803601240ad8a590d0206045c482cd011e00d40b38a8f059a1a041ce8770830300340248857208a2a3a0adc181007b006c547824523c5006e5928b0d001a2cb44ea8b170c16194401e801b042629646e78295131a056c0ac89430e1225542fe421384a600f40068b82811f01242958f38807b0034024808f1a2a14ac01e8213176e1a2c40e4213a3c6084c12a8a8e842700345968b0d164a2c5c3288b1f283a2a3a01ec04904f61b9401e8213151d09ee0478d15287a0f6c5bf84d1009204ac8f142539ede2a3a047c4d1161a2c9458b8651001a182c204808f247209eca1e8edf0a2a31f4688408f88122c5c00685cd011d06767838a8e811f26d4592400d801a1bac024808f23c213fc547417f8052094c0bf408f951e003433f86850d16067441d872d06b620ec014808e833b003433f8b170d0a2c943458a59157a00940ce8b1f241625ec4ad894b000637620cec00d0cfe06743db868b161a1a14014801723be48b4157907701d90abe916877b00de0a1c84887f50d761ad423886ec850f048c0bc40ed8ef6096c0058c8d051a03b48b69421067a40c439381ef10de1ae20cec00d0d0a1a2c586879314ea02bc04d400d801a5344143819d001a0cec547419d94b20a1c0148b0115a214340058bc7001a0ab458b918d0cc6245c5b38a8f294e14040ce42ad80521c5c17481fb03390a1e0148b0115a214340058bc7001a193c33c8b0d162e1ec40aa8a8f0f262e5453a400d855a20ec586800d164a2b44333802900162f1c811828705a90ab6006802916022b442908c75001600945608b01178e08c2006cb2515a22c3433380291602148463a800b00da270c55e8025001a2c7c02c920b0e8e256c4b1894b19fa050c820400d962e2c345928029001600345e3859e850f0d6c547428194b229d496082af031d01c63c78a3f00e229a213bc06706d217c2138c98715f90986183826084cb1a0441b82c521c205d401a8c0884ab387c268922c8477002c8e0802682ff01240bf422d83922be210bc34703e7000c73b41c98b52168c013800b00d907168c981c50b52009a0e2d1930016168c036417f90021ff41b4871d069904565248c89148d03be86e8e170db207cc07787cd168e1b7404b8ce907c2134c92b40ef83e60cb470b880703920c3c36c90dd17c611843ed80ef1af204540f681c501ba05fc28980350ec62a44704931b131a30ac5468dfd0f5104560f9832d0fb635e418786d917c604543be86b50d724c5425082f923f24ca410c82771fce0ea20becac502fa2be208ac1f3065a1f6c0ae85931af2165418780ef0db243745f18217022a08b41f09054845b07cc5f186d9061e))) (q (q (ReplayFast.packedGroup 6 0xac403884501321f1c09c82cf1c1202ec3d28225271a262c4a5898f1a2e02f4131800503e608f411a82ff132621cc02c8049036a04a4171829f05520b1420684ad170a0b1a11ac0bb00b2026413187c702721f6c35e819d036a1a7455b8b1b16224e3c11a8f6f14a506760ce82f4847b012411e41f3809200542698c79078226ec27d40bd81321f1c09c82cf1c1202ec3d282250056201c9c6898b117a170c2cd8263000a01242b087d10b2a164c08880c718f2185c1e383cb03e64f8c05e84a9099e14ac36941f399da01b2015c2cf0132098c0248e8f005635e42ca8111064a31e43eb861703e20bec03a80c2805702643e38139059e382405d87a5044a3a3c954938d053a016413180050faa275c35e8d7f05620b1c15781f3068600aa167c0bb009220bc43242778ac20b3c23487a504ee089405d87c70272125c9548533000a015470482c705ba1bdc37e86ff1cae2c142b494cc85bb1c649b287e305af52444c642cf84ee1e9411280bb0f8e04e42b08497255214cc00282cd00aa0b1c7048263059e1bdc06d8e7c859f01243f1898d131e250c68b874702fa12d408a8ac9058a1a8a163c0bb2a2d015602a82c6859b02ec3e38005037202ec02c87a5044a1f1c09c84972552001412c898d055e250c16d8c990f2647b212cc0590f4a08949548ffa83c31e9411280bb0f8e04e42b08497255214cc00284cd0faa275c02c86bd1afe38240118263053a0ac416683432a2e00ac1578ffa8057012416d82c504b200ac0f042cd80b21e9411292a903e61faa158c52b03ca096427e41f3931e345c02c92a90f4a08940f993ae855f263c68b811526f50a76024864f0f7e1ef4162852b17e109de417800f0045096602484db137608f630b8c78846f00b45524225804e2caa0f1c1e3148902ce6bc80b284431bd4a62407984b60a8c03c903a843b0e5c5bc42158aa61d2201fc615007d084e11c882b0a46042c2a18e4705fe14643a885e10d7a15843ed41d18ffe2dc45ad41938e2220c436b8c9f04261ffc86283270eea2dc46f8418582da3f12060c017018105c64b48bbf0dee40fa008c01107ed04462ca811082d72d1c3e790c8825f1c8430a8b5f228604bc71e8220828303f413b40c182f231b2059c0c702820302048c0c70282024203bc1d1039601dc17c843d1e6602ca0b3c79f152505861a884d680db01b457441598576096c1ab83a912ee019c745829d0f420a1a08ec0c717d60242036c06d0f0a2bc2086c2631f41040e13493ec81ab1ae435a93150942318a060c0c709e613dc1ef809300a50246063816080e743341f64063a44227a201ec03d150900be306879d005d00f612c8023a48201cc548882f0092026c048852b0f822a140608023007a20bc02482cf000a17ac03180e0812302ec5458073152200a4541800b1502030454380231482259c53e407381364084547813901762a2c039852b023901ce0608a87004629045429021151e02ec545813915061f7c06a8a81194226344a193bb132621cc4c88cfd17f2205404d89a5012215846bc81df00e629ec0b38e471bca0014700830d14b901ce8108a8f00e62a12048d021151e0124081809107cd040e0609021151e02ec545813915061f7c06a8a811942264c439898f1a2e2a1c37b881500462904542865714f632fc7b38e4681ab40845478a850136026406a852b26420f7c17094b881ab408454780bb151604e408e809a8183056401188710182040c39d81710016035453d9021151e20bc0868a7f03ca12da086ca811506008c520816b0f2a336c52e892b126a001445e887314f214f47f082d71c8d035654188710a220304081817101361cec41d810d06be0b547a3800b1502008c52081e514fa19d406a8a8f0ace4adc2a840d58016008c06a417182e2026a0b3ca7b1522008c0b38a4082e340845478a91020603044388a83004629041f38005023a260c53d8167a66a46d46f0411d8e762a0c0118a4114fa12dc4228e17151251941e940c18182040e0818a8a81830abc4038a83021a008c39d811d102a2a3c548835f0c6e03e41f382c901810436011810315160434157811d151e04e426a8a83102a2a4406ac0d507cd04764048821152200a4541410d8136043408e8ec503ca0b244229172823b29f41f3810d02062a2c0118a41009220e45419021151e211470b84d51512519406a83d3152104360ac81031516008c5208a7b047201245419021151e043453f81670cfe3b14295811d059e2a440028a79266a3b9463041678206008c25b410d820640845478a7b004612dc08180490cfe059c30689b300d61c9410a85e70b0e544c0b8909f0d761ad41fd81fb009a04345ac8249016a15620b3ca8b0046290454286691506026402c946502d632fc4b18cfd10e2336a081c0bb2481008e0118103151602ec6ae91728207040c53e80490562026a081c18500461024081852f087645e2081c0230d020124204816720422a3c2aa8185150a08dc11e81030326183447482250439064e5428667030a21c45418511032612d40119021151e155453d810b0bbe24bc68b873b00b251946444237804606144388a830a22064c25a9021151e155453d810b0bbe24a45df882f1522318401680052971064e0c28023100e2e240c94185804604e43c68a7f0a5210ec8fa402380462a0c0acd0210271) (ReplayFast.packedGroup 6 0x1404c800d001e026c2688047076a42ea023c00f000a098c04d804909a2069a007c0050132003400580270136098c0248f6f058a003c3e187bf0a5208ec40391010f162b1c582871f160d00e600682791a29003e343868102bd00161318049000a0d94a13800e805748e440180f71a29003e00283650136098c007802b007220bc63f829f1af223a42538141064a15f43504039813600ac063800f000a0d9474780290092020c01c8bf300a900e61b2826314720a9c10d81790a12075a015c00f000a05fc1b28e8f0052026c13180490222020c0158039008e0154625895701ca2f7a02ac0f10681011e83b80048057364430a81d31719003e00283651d1e00ac00780471b223d640718bf3263a06ba023c09b000a0124131800f0052031c5af80c0801f011c002809b0092098c63c80c700560d94747802917e60a8420f80b109f61ee41e0800f0ffe156c3734047800a05fc1b28263009200e415381171b3a3254071895717bd00e631d800480570d94014809b105e31fc14f823d11d21b9c4cd9004800b026c131804900720034002802b18f201ec02a860f0102024c74d80470fb60bec17b81f11d01011e01c800d000a026c03d82db010200ac023804904c631e4307806d017601540328027036a3a3c049808d107a3fec4c98873131a232c09c937b05fe0c94256840d01662fc429282cd19965292023c039001a00ac04d804904c631e403d860f000a0b6c040806d017601540328027036a3a3c049808d1ff6264c439898d119604e49bd852b17e2149405e87b90faa1af40239516817b001404d82db01762fc4747883d00aa06d4013826300920a841a182cd0d7a1f6c17f81fe8127026c024826318f2031c07584fb011614ac4eb8cb70f721f6c17282a0810300e400680bb000a06d404d807b00aa019409c937b1af2077c2b0802700da0b4c0408039001a001409c83fe810316947fd8991111214ec29e8cfd0002176c2eb80cd1c261164614835c80f700ac01c800d036a02ec09c806d004e026c1318e09010223a403d85610fa235e40e58db105f60d0c0538adf23fd01ee04d8039001a0124131802b010230640968c79018e01ec6d387db0126349203dc09b00f600e4006802b025a0124131808111d21ed43dc803520763a3c00280bb00920b9c14e4081813601241318c79000a02ec30b80bd03e60c9ca25407b8072003404d804904c600ac63c80c702a6026c0248103058a1f0c32787c10072003409c85c3005604b41318c79036a01b40138277029e164c3e6807b0101053e04d804904c6306416287c30c9e0b9c09680c71d1e001405d84f709e6024c6d3818719ea0bfc1a182e302aa47fc4fa898d13221bbc4a18cfd02fa189c6a78e1d1569040e01c800d027200ac096809b018e06d47478005017601b401382630092053ca4a883d03c230640818d790b8613dc2798277011a3a6c0498bf51b4e061c17f834305c647fc4fa898d1322264c37788cb128633f4439817d1a9e07fe2068ccb1c3a29120f0c09b0092098c63c80c702a7185c1e080bd09e504b604d804904c631e40638e8f000a02ec7b7852b029e02cc02681030da6185a081c3250dbe072c0ff835304ad00ae096809b04c600e40068111002a06d47478005017604e40368027009200ac02a861129b6019463d884126f6054c20c810315721f8c0fb810b0a2226443db8cfd03c2176a081c0bb17e2011c0818e0c82a7026c01c800d0056536c3088055017619fc2528361258d040e02491c5083100ae096804900560b140fb402b807200340028139004e01b49bd85a500720034747800504d604b401c800d000a06d401380bb052a040c0248297005606b2081c98f1a2e262c4a5809b04c6044400287db046a1b7c30a815302050a5e13182e5054d0a56958938c805704b401c800d000a00ac30a842327fa040a015c039001a06d47478005017604e40138263271a4dec4c5898f1326252c68b8873046a0bfc193802b05fa0d0c6ea849a805700ac04d42358136098c0888e8f01761f6c6bf8234825b00e400681b51d1e001405d813900da009c04d8263009205540b9812d025205943c08c7b033a0a5495880d513162d5c45e8d9108460a5c0538541085e1aec37786a326c90a560ce800d0176009c032938d29d646b48d5898f052a345ca76419d801a02ec22e8659160a1974527403980922dcc01c819c84b322f412c419d8f8e01b40e2819d131622f491c82598ace08ce001853a833b07143e3802725361f9c1a18bf32175061e02493d0827740cc18c410d804e01b4a4a810d0b4a159c3e3929b271a264467e813b04662c6a09dc7c7004e4a6c0369495021a16949c6898d1286325c4c78d170c5a3eac4f9919e821b1f1c94d8afd15622bec57c8a4d0d82093a023c047055e096201cc7c7004e01b404d826300921e942948f070f1600e41bc8573004a2acc0c38a4f1612412415f84671d9622dc3778131122a04ec63c950d16a6067201cc09b1e0e1e3c3c585290f8e009c036804914d62acc582821109fe2034584864f0072293c127809b00921af41c888d90ef6031c09d803f1c86043439b403994d608445848b05004e012443d8038830f026c35e8915072105fe1b2818702fd0a7e417800e821b0d84086429d864a3fe4842423d905e133416741b58f8e04e474785b08057)) (q (ReplayFast.packedGroup 6 0x1a448574039804600e402482a5025a2c14401812d14a200245888ab500f2022405d819100b22c4c05694e0807302cc01c806c8167002409680890092002c15a809901661cd201cc00900f2022402480230072026c2958c0709fe201c3278685016220bc006920b0ace060c3e5898510e61e2c20640b1801201640968079000a009c2d2946f16f902b669680b080730124152401382162aca004c09b025a00140248009052614ac01182bf09fe004c3af86850ef607dc091812902de49ac646809716a604845f9401380120124149812d11b1002600280090bd620bc0138807017604b403c80890b522df44c88cfd0026047c55a401380f204b40048013017617ac403882f0046001401380490596096c2d48b7d131a221405686f700722b1c68186a2815b17ac41780270176017c353851106e500e637b82d716f9004e004812d004602ec15f80490d2223643af87c309c607dc091926a801304b40448005001216c40128507015a0afc916875f031203b2004c013025a0014004803901c202b415f922d0ebe2e5409180ec81c300e4006800b00da02240e2812d0206053c070410380f22ad45288ac902062c4a0a7c505029701e42b38089038a04b40668acd1556291c53e80811dae02c2066c0790ace37e4338810b157100e6006800b011204b402482cb01ce1f02004c00d011207140098005005a04b403c8049004e00241658d3b1ad61dbc2828b7d1a2a008c066899100da33f43538c1f1bc5004e01188070026022442b80090166012469d802b8a0a00e2004c00d011207140968027000a00b403c808700460954036800917b6078c555866304150026006807900da04b40138005005a02240e280870a22264c439898d110a002438d8c5d1555004e403800d025a01e4044800b00da20dc00982bf14fa2a2c0e283130a1a28d44964013906e04b4009802b000a01243e186910296051c063814f09f213dc76f847928ba4a0a0a7c27f0bed00ae005812d0a0a0034044802a80270034005812d0112004c073c5050055004e41b800b011200140a780e7012e0544144877d0efe4884009815313ce007a0a9c2050ee5054604b800b000a01248b6827d067a306481881ef095e02520a7c28d05221dfc8b6854e822b04544af8080822b2fc408a8db3096a1d3c76986bf0bdd050634e81a30d3504b6057809a81c3301c01140af80464474122407980f202cc044937a810b19e41564079811201e40968afc80f3022403c85b1004e00140168ab1068e02bc3f381c5001a38240708a4d15ee17e457d873b23fe18342d085d90dde1e4c5418a691d560212057c0e1011233845588a4d000a00b403c802704722bdc1a385b1056626344c988b110e61e4c541838514d20bfc64681351872062a03cc08900f22bdc3c98a692472038405d882f015e008a03cc08901c2012456b878d001a20bc3df87c10a5e19fc57b80230f2601e453440e181120384096c0bb24710386044812d00920504162814f2326003441793f10f7e1f0457b852f26f62be4327882f001601b4002802d0fbe2bf44de85eb21ca101457d80e125da1af4240894112962e140a88dd8829f04b4002802d004e022455883470b6247fc4c689431cae05040a7806d12063dbc0be414f825a0014016802701122ac41a385b123fe26344a1814115fa2be443d8ac51ede4af45ca8155113a2bda0a0c089150504b6044812d29a602240968a830d020b140ba85cb006a09943f983ea825b0224024812d001a1e3c5418a6912661eba096c089004e00140168ab1068e16c4340812d013201b454182c506f214145a283e9166d04b6044812d153e2a0a096c0490cbe02ec01a80230d020b1460440f7811203dc1168a51159229b40818b130176045e3c7800c8207186c58240f781ee040c005806d0216045c00680bb0371045e28688250ce1040e56680bb171503de005806d0e3220b42d1850d096a03ae085823081cb002c03680891562291455a8aab14c21e3c004800d122e02ec4ca8d47157102c611c8005005a1e947f089af06860d1c17f830721220894646800d050e088c63f4089809204e43c680b1100e022455685290f1e1f040598a60816302c404d40bd87e22d12058c0bd0162084401140bd817a14a4002804901620a4c0728005005a04e43e38029004e14a402480bd016210ec3b782931a2a01b428a80cd868e3ec44c688850f8e3454840946681830b6c01140bd8272482406680c1017a2fc4002802d02721f1c0148027068e03ac036802323c62e540aa8fb1131a173c68a88b120f103ae00280bd0a5203962688ef30aee3ee4a1e40cda38e04e2060c1392412030409c40bd82721f1c05e876f01830acc24740bd82721f1c0148027017a3b143b78005005a4a641838347091e1e2c11c8b05070a517c9a840bd816202ce15f8022816342ec09c40ad8052001447e8711031d00160028022814309b455b8ab51572317c5554093824a1fc2044c029027220340134083815a2aac55b8ab90a420222040c5d70bb612d44fd407b8d4a319a02ac47d0141007e27989ed08fa11bc359400f94c2298c4458a3e800b0124131809b000a002c2688027001e3064304822f1d6a16042bb857f2162007c05f800d2772072c8ce920924723c7417d834305fe40cc70e8e74801f003c15f88a10009011e85d800c801f) (ReplayFast.packedGroup 6 0x48941b8898d22f9005e00380050592040405d8803000e01240028d3f0a0a2e94327809b107202ec00681c505920404007884f1ad6008c3af81f702aa1ec2002c09b23c642ec05d813903720f9c002801726f6001c16187a51042205400680250449001600b80c1002e001400386790676008a002c0052a2d0096024802f000d00160238025035a14a4282800f08122fc40038005005a135486e806d00b2000c9bd8a0d096a072401d879303ce017c35e86c50d86070c0138cab04be542a02fc243001d00ee0078a6b28ee02c2017cbbb06b631fc31a8d96805315b43ee4025a176001c0bd800c802f001c00b84d523c5005e04d80070f4a00a4112883b004a437400b40258f4a00a411280250b9a003401d805f005e008a02fc02510424c4a01dc06d004a00342b385cd038a003c3d28029044a008c017933d1bf24c4a017c0071772331c3304029804601b401285a50fbe003c20480070092478c05d90dd1776193c0148815032900a600391e321ba02ec03680250b4a4e344c78d17131622f40248bbb0c9e1f1c03288450fbe003c2048003032a14ec64485611c1900963b4806d001e001c024802526f600a401381eb14ca16bc0fc864f066100ae57c800f0812001c1bd8049063e196c01d8a4c804b1da4003802b03d60094532402b8ed2001c56b8a6921ba045a00bc2410045003e04d8007001e005c56280259e0e008a00bc52b000e005c1618022802f001c02487c11792214491c400f8046003c003852b1eb60b0c024808f1d8a0df48f1825b0ebe0a840fb8123072a3232007c007004617340248d15177600dc38c4009a1ba1d62003c023013600240038f6f001e005c5318079001200ac53884b50a1a022404e947d01d6298200bc02b001201e400b8321004a20b41354025805600240dc4017801e001c7b7802b001201e40448005005a1e9400b8ab928662b341388511003e0894005806d019a06e200fc3471c39005e00780071ede002403c8511002e1c6425a82310f26004a00bc1c900f1003e003800f001229b400380db001f002416d4007801209ac00b80790012007c288810b005629c451f800f14da1974044947d1342072441e8005005a002c03681e714d6009447188e7116222144a18cfd0b5a001c75083f30b920ce47de4025847201e40448005005a01247f089af06860bfc183800d105e2374623401f80f20724004800f004a007c0d64025805601e40448005005a009c2d8934b1c6a0b7a00fc009107a003c015800b00da545403c882d000a00b418081c90012042c28880391192079c47188e7116222143c78cfd26ca16b4003819d1d420fcc09e833917a5003e00780178012478c3e38005004e02242d8802b001201e40e481ad02ae06e413591b50fcd003e004800f0be60792007c0250c9e00ac0048089000a0124007877b0efe031c31781f70f6e124c01781190baa35e409981ef21a5003e012800b01120014024800f0c1a005c3908b5f025e15d4106882f0f6a3b7c00f400f80f21444327802b001202240028049005e20bc08c85610392003a017c02b00b20014016800b00da0024044800d00e24a12012c079011210a4017882f00be1444012405f80160014024860d002e1c845af812f0c8602ac106402f80120124214800b00da00ac03c8005005e1ef428280250b460bac2b0800f84d600ac02c800900f20224007805f022a545202fc02b00f220b4a8a4039905a391a007ca3f14c629c409f800e804b00ac02c800b00da002403c8089000a00349428025061207142b38083010224d43c788731c8e28fa015c09b005600e46898023198e021201cc009017600340448039017600343c6800900be1e3c532405f80560024060402b8176026c015805f004602242d8802700120014006802d00f23dbc3c78a6114da34e4531405f811200ac05d800d001200e63c78273038a0024530802700f2001485e802c8057026c68988370056411c011402b801201e407b80e48013021c01c80890092008c0568009017600ac2484009815a002409680b3000a009c04380e12322264467e898f1a2e26344a18885007201e404480591f560804036809b01ce2b245668ac71a2a36cc68184850a22017a073c50d2102378a070c5a900f102ce05680870072002409680790112002c0368507014202cc00681c50ace09644958d0a81670024043850700b204b40448039001601b405080ad00460b2c03c8049188e20bc11588830f82120432785050a5e439435e81c900be2b241048b12816337a4644405f800a00b40e48d0500be0fc44d88acb158e042c0f38003208225444a58cfd12b63a8410a40ad810e00e4004812d00f2022402488071ad6220c02c80250336193c0508191105a09c48114099801601b2043c023025a00e40568099001a021c00588370112039c6034087825a00e442a812d001202640068027011216c40118005038a46444c68943132621cc9a1802d010e1c04a3640ad8162022404c80ad10ae04b4002800d001200e40248023057e096c08690af1a7a0682058c0ad004e00240968089000a2c4c99791b6815b00e40968089015a08b408140ad801601b404c800d00f2009401c8511029502660118009013202ec0968089000a02b4403882f004e27dc004809900da02b44178807007204b405d9495016102b601c812d0176)))) (q (q (ReplayFast.packedGroup 6 0x119203bc089044a143425c910680bb021c326404b810e012a00ec00d01021b2c36486bf003a1a6411287070e0a02242d2812d010a021c28d835d0ad2042429f88bd1256262c23285dd03021024056401d81021a6400682250e0e001438286ef01c2003c11b80890b4a04b404280630d961b2435f8087014e01dc1a18c0b0a36017c00e88bf06ba15a4084830d019e14ec4908925119621cc665805c80ef022411285a5025a1af43f3898b132622f443980771732016a03bc085010e017c00e86f30c99007602f82a9113e02bc097808e801f02240068225010a003c4c58bda801f00341128089010e020436486cb003a22f42d287050e0e003c025c5690c9900764a588bd001a089404283470112169409680810d961b2435f80870fd6264c43980030d3e14ec0de85690a820e6416c88c516ba042c1598f84801f1c1438386990a7e02a4326400d80c603844188769024201fa005c00b0d7a047c04c802d2416018c1d881b10ed62e4c073800d003a168c025897112d225cc5b3886d19fa455400080730d7e1b44367800f1622169c1f9862a80e7018c8aa85a3005a121c5838b0512aa1b1436183f50c55012e0068b3500c5007608f86bd24162e4c00683b1001600b404c82710ed6018c1bd8fdb056e2cd4398896912e6158c436889919fa0072007c2670d7e042c57e400d9572063455b400b80161af408f8017001a0d6c115836b06ca003c025866b001a047c005801700e61e7c115872b225e2bec1ad8ab700960d0c88e86ac80e7047c88e86bf023e002c00b800d00960d6c3cf822b0e5644bc1a18ab3149e150c57b404b8d7a0d6c115836b06ca018c007c1d3106205e43a18250801b005c005800f00960034031c08100f21afc01d404b906601ca006c017001e1af408f800d100e2e44073400d823e1e7c006817325c60772006c0170d7a047c005809b037e137412d81b12242003c08c879f0132031c3c0860f08ce087c15487a912d225cc436889919fa007400681190f5225cc000897510e633f44b88d1712d622f406387c70b46022c053806304ce294c55b81371d4215bc10981070095018e08c87c70d7e1b14361853d1566293c0bd85690426012a00ec1b100022c6c57e8b09157209c48aa86cb0d92042c083839f0bbe169c447821d08160072007c83117c900365b58afa80171e7c08f825b1b7e1af4390860d0016018c02b800d06ca003c605807680af183439086b517da002c3cf825b0132075c03b87810792076c11581c900ae4b8a0edc60d0e421ad45f6879f04b6127c88c843d28e240dc9df89e9009a0dfa03bc99700ed018e35e860d0e422fb43cf910f05f2111ca388063013501ce3ce80731001001e003892a831715942b485528313039c0c54137826e06220a1c82d0285061e32e818682eb162c0ba41d78f3a15d201fc05117d1003e01f800e83a720c410141d18a662f7a061c5330185032629980c8839b14cc22941cb8a6611420e4c533089907162998454838714cc2e1406d8aba01b20dcc55700d906d62ac806c817f02fc03640b5816a01b20d7c44500d902de05b806c835b160403641a7887e01b20d1c58500d906862da806c833f15ec036419d889201b20cdc44b00d90656221806c83270924036419189a201b20c7c0ad1bc5062e05694f28313039c25641438a42050a0c3c817049d060e286823082ff206470e417d902e22da0bdc0e7081905e6418825282eb1f34210416f8456429a06bc52701ad01d6318807482cf00042fe415f8d06067a0abc26306d9054e15e851c82a3407c4d1414f8a4e16220a5c527178505163068904822309a4088413f9066059a09ec549018d04e63328024826f43ac040412f8cfa31343be9100800b0014742412d800a09ea090c00504c1047e00292908233001420d4117800a1c3a08ac005090504360028144820700146744101800a076a07bc005224503c6002833e81db001430040eb800a16da073c00513d503960028c8281c3001417940db800a34ba066c00510250306002919a8177001493640b3800a0732058c005237502be00282aa815b001428940ab800a279204ec00505a1023e0028a568113001457f4087800a2742042c0051575020e00288588103001458e4079800a2c8a03bc00510b501c60028ace80cb0014298405f800a29ca02cc0050f4501260028b14808f0014346403b800a2c2a01bc0050d2900be002868e805b0014599402b800a278a005c0170e22064c41886d72106327c005832f00562f3a005c831210600b436b81930e22002c078833703ea07bc129909f0c26305c859402d8dae20c40c9871110d21f5c7ee8f2b005707442379058804f00148768a8c804b0014546402387da50b200bc005218d003e35a80770d6500363cf8fb6801300142038aba800f22f41194005800a026c0578007001a003c0114007a8ce0124003800505920024013802506862e8c011400f8092001c002809b107200dc12540098092001c002809b10721884004800d038a04dc327883b001e408c16a835b004500260028007026e005c004809a804b003c28a8621002e01240038005013620e40128afd005600b443d8cdf00da071426a800c805b1f7c00b8049000e001404d8839001e201c912837109aa06ec03640258fbe005c0248007000a026c41c800f039218744498885100e) (q (ReplayFast.packedGroup 6 0x4c45ae88df177e16a43f4412d80e2007c03c8089004a0214096803b01e204dc08b861b011e0af41aa80bc825b022c00fc089010a009c8a48225003e0bfc191823701cf0d1c065d48b16b9007e00f803b08124524112873b011202140858081004a096c04387db0dc62e8437080cb012e0a3c14582bd011e05340378015022e00ac096823720360bb43b080e6825b3b044c6898f132222140f48cfd1d42177c2d3821c81cf055c7249043016e0d0c0e681c316c22d1200fc0812292089404480850216009c07382ff06463cac11b86e1068e2d7444b88df00922efc5ed801e81cf01943ed8ba1012e038608184f7077e4002069c0152442369c04b828f019b0a2c0a3809c80973064095828e804f012c01340558242164c01a8065023a01540b28147022a054c0d487a1008e1d94872409f825e0382025c2b7080d00a607391490199009e013825b05520214159808f0212012c1548027010a00a409682b3011e0484084825b009e035c0a0809f24d6050c8a48063027e087c06982191ff1050e014812d01ef4be407b41418b16201c3ee905f174203da04fc12d0b16201c19183c31e4e13ea014c085004e096c15482b3011e0424014804b9e56014c04b828a80530aa401380850566023c09081091af2096c014828b025e13ec27b832308f608dc02590d500c900a602782a9004e0214159808f024204246bc825b013e0a240678147023a00a406b87db0147013c2388ba108ee022c3cf80630fb20a841e380408053009c04282b3011e04246bc8da701024474024803b055201c432a80a3174205043ec8137044a020c01480188283009c04282b3011e4474024803b00e2195411b804b026f026482f80e28147009c04282b30a8a023a04fc027010a0acc04781091af2096c1548323046e028c04f84ef07be047402581650f3e0a8a051c323046e0f0c02782a9004e0214159808f0242447402481091af2028c12d86bd1aaa11c45a3807900ee020437880eb0f3e085c11240eb8102012403c86f1005a013c04382a105463e940aa80d301ae045c04480eb03ce25044a5814081a700d402381b2813f009c04282b3011e04246bc82a9024213cc191911d0092027c051825b01a61dd442382a30faa059404a8c190796020403b847f095617ec04484b3044a08ac25d80da81a70c8c11b83c305fe013c1548027010a0acc0478121223a04246bc809f014602f4112804b068e035c0448117184a26444c98cfd10e6177c1c484ab045211fc3ea80830d12034c3b6816902ca128404a84410e7104863bb8120817b096c3cf812100c5012e0428225068e08940388027010a0acc047911d0092028c05e804a825f0a2c27d83df1e550486063811582ca07da084c3332869012e112803b010a0aa40d681910096025c159808f02124be403c8019046e01dc1a3842f213a02046d381951e55006604b8191035a0c8c9e580190fb2033c029847107ba44c40dc4109832206b403280db1dbe01dc03693cb169a016a025c191035a009c12d82a9051600fc27b84fb06463cac76f847b00da06e43ea80fd0bda020c37381fb2206012a082c1050aa5041e0c884f709f617b423681b881ff1e1457b40e38112021403c8081000a012403886f11912256c4b1894b19fa050c6ec405f80be1e4c01d40df87b6037a070c06509ed034e0d481ab0d1200d2067d22121b6025205fc77f21b6031a05dc8151a3102e617c81cf028902be0d081b8815306540dc4093816e01b2045c0830fb1018e3cf8780800b001403140298a0a06ea002c0e1000a1af43b48ff300fd00760d086028033067c02d4005800a00ea007c53b1d86176a006c067012601d2002c76900c6001403f80e110921af400687dd1af209343c9805f00520aec012400d865a047a002c0e100fe0204006822500c61af4042812d001e06440d687db05fe006411b8347003e01245cf898b1176001427d84f7003a022c0364005844a021411b8347025a02040248b9f131622ec17f819100ee017427980a9036a127c2d08505044a0d1c0408049173e264c439808903f6001439c807102162d741c48c43056608a4255808f0d121db2054c2ff0117029c05d401f844a021411b8347035a1f6c0c8812d0112012c03b808b036a47bc07d801e8117127c2df8225010a08dc1a3812d011203fc00fcc25132621cc17f8085003e2d7402f82a9004e09f42b8407783724b9c036405d9afa35649b381b48097089404281ad0fb60bfc0c8812d09f613dc00e81ad032201b40538115046e0d1c3f3898b117602ea00ecd7d08da3b7c95f81b5277e10740718d62803306b43ed82ff00b6006486240058102012400280b9268d00660968085044a00641a18025009600744c6404b835a0644131808901024d1c0258048803b098c0d681910112250c00e804ba58a184430780bf0be207ec0da401d810201240029347270a262c038894b01a60f7c21784fb0d3e3a6c6c5401980be02240bf8224801f04b404280e1001a089404486bd0b4a003c00e801906921fac4c88cfd0096042c01585da809708942d283490fd6264c43982370ac21f6c02d82ff1baa017a00cc01d01c2003c11b8089001a089409686bd0032012c2b0805b023d012e04084331cfd006600e8089001a08942d2812d010a020436586c90d7e021c025805d021200644868077188a) (ReplayFast.packedGroup 6 0x1c2c5852701220054910809700b6407400d800d00660074374847b08ee052c216802f07fa23fa00ec1c716da01d40ab80f503a212fc00e401b804e00142c58517203a001c2938091012e00c406b8191003604e43d4401b92d22efc00d8a908063005491080510292071c5b6807506ee07440358191089e4e240dc802d0b42145c8d287a917824cca003c0071af206b42c58561000a009c0568019286a091c3d4897319fa03fc0e080ff00231e1400940078022369c3ed80970062417c003403180221f6c36b80f11b4e025c02785eb000a009c04180ed0f5225c45f7803104b60a3c1458135057a00dc50c80150c2a425c20c819110d61e145638b0f10f62c22018c0110fb617ac36b80831b4e025c026804f000a009c06980c709ee13ec84b85ff0bda32dc76f83bb01e606e4021917700620162021c0f101da1ea44b48bbf0192019c0ea89f50dde1aa2018c25d02760e4c0808197034a01ec32340118022417c3ed8019000a009c8a480f1015a1ea44b98cfd12d221b44b88d17006a1e7c35e80990062031c0218047014203fc0a985a322aa062438d818f12f6467a021c0c7002a1dec12d841902e62f2c01b403184b6018c65b80da803f015c02140118fb61f6400880b1000a009c00c80ed25f203c43d48969177e007c0188043956e269c55c40318032007c002802701da4be407887a912d22efc13a8057001a00c401b84290085015e2d78fb11d824b4c4d38aa280631f6c97c827504b600c480084fb012a00e4021c29b1ff500e63d081dc8063005478c80c300ce36bc03a401f800a009c07687db25f203c43d48969177e25ac4a582750d7a1f6412d8191003e00c480084fb226201dc04a81b508e241ec034844e806300c40dc806d01fa118a018c42f07961e043d0829b27461a6c969401f83221f6c97c82750fb2003401b801f200213ec898809503722ddc778904319620d0c9d1401f83221f6c97c82750fb2005478c801f02ae28140f881b90bda2d3200fc1af015d006e2d78ddc80334a1c002401181062e8404b800780ca0382002c027010a009412d80050bd6001c17f83231e561f443e7823700220f7c00c809922921e7c6518c190112045c01580570036031c08d81370092042c03c8087011e00e420788e30bbe2214255850307d2039200dc12b09f5006679585eb0fa20f7c19182370f9e0cd419982ff04b6089407380890b56149c06b8177012213f43bd8283054628c40b980d4802301c40089149194601e404484b5022e015c024810b030500462f58225002216ac03c80710032064443d8049223a027a00cc281009221ec0ca8077020d004611b8225068e032c0444007800a17ac01280850022001c2c585ab1946149c3ed8da700f20894048858d0d7a1b7404b80150c2a07f40c8816b011e0464037817d030e1bbc02486bb28e20722003c011004a001404280890216006404c801b0ac2045c0158006803700ec12d879f1832452403c80990112042c3ed8da70d7a1b7c36e8097051e0a2c09a82bd1e2a045c0478119211a01bc0a681450c2a171c25581431fc2238c472893b1a2e187c65f83cf0dde13f435d80ab039212740724019804a0214044810b000a17ac34b822501061b5c3ed803b0ac206b46bc813d0b4a50d4140808f0092195c01585db12522efc0cc8bdb0086006a008c025000a096c042802700e2004403c80190b16328c3ed8da7044a1b7c36e8097051e0a2c09a82bd011e00dc0a68d51002a1854457909708322efc0c88dcf0091006603c80710bd6096c042808901061e7c60c80190ac235e409e943516be023c3d5804880331f6c6d39001012e040a008c0710b56452436b8089015a08943ed810b0ac206b46bc85a5286a176c047892d125200c444a8bbf014a2f6c3f3808d046e0d0c7fe4005804a021404380270102001400c85610b1606b46bc808903be0ccca1a808f0216004403c81190472045c01585db001e24ac4978935117a345c439853d0442034425840118032162c0448085021602040d68561229208942d2801f081200ac2ed800f125a24a421a8433110a2efc6d58597041e004200fc089015a001e00385da80330214012801f014600641918237066a3cac12d80eb0f3e20cc86a813f08ee3c5c79a8607094e04862de816e81d700140408085044a04c410b40e3828e4c9200cd05f044a04c40028081025a00ec82f82250262020403c8275001a023ca6f85f912b60d0c4a593fb2085003682f825b057a042499281470516033c8eb800d01860062051d2f9003d027e01b8428803f02240028081010a021c013810b003e01e405182ff064608dc0978225022e00ac04c803b03ce027c04781190eb600e40b48144813f009c0428089003e028c191812f044a00943cf809901c63cac01582370666001412d82bd0242057c04f83c301d5028e00f807901120214085800501020094043808b01321f6c01d81170056050411b81e70146023c08c875b028a05947f0816991ca07a470041658a32380401c81e911c905162ef895f1a99050e1a192e28147009400f87db04b60af408481210516033c05186e882833f2451c83651b3a086c6d7412d842e08da071c01f00f202240128085004e01c409683231e5604bc11280990f3e00ec07880e3022e019430d811d011e077409bc2bd024104be11b82ff00f2))) (q (q (ReplayFast.packedGroup 6 0xa042e28fcb147a006431980068043008408f402380220092010c001109603a2008c09b0002004408f802105764a1a010c001172605d403e401f803a28f4011401d800232f43cf883506b61ffc00e8823000220d4160835b197a1e7c3ff8c910ee6384407c8151054234dc1d68a2d0d7211bc5e7401d9302000200dcee70001004600880b0803344a411f818506b2151a00ac5611b4d00463358019001e02cc00a81190f0a03045838a4f05721ea44b48bbf0021005600c92870002047c15d923704b60cb400780b3286a1e144e08af70182249c583911d005a463c65d898d1316263c4c8809b000622144a1894b1a2e33f405f8061019e35e434d8073002a069c03b4019a50e000408f80dd065a003c05987850182006408c8a4f001a0ae4582918f02e21ea200cc11f250e000491b832d286a026c04b8d791b4d003615d825b001a0d5c0ac92c922210036306806f1c7e003450c401580020b0418e834f1312363c05b83a92836014c11481a31b521d22009c191035a0f6c0cd807709f5001e3bf860d0f42001a008d18f197500260d68001063a00446d3800903250046000831d0fb6369c049819b033a1aac0b181611a19003e04d811f018a0002005c1a301510006000809a801302dc2114007847e3ad406c8780800b03c403880790076020404481170175000608f8001005200f4002800f20bd001600080f7005100060048005000e0064005800f01fe042c0138005000e3cac0058099229200640078013002a00ac3d4801101fe25cc000897510e633f44b4886d0812115c17f838d040e168c0e085a70bbe062c0ad40158232057c0164011800a001c17f800b0032003c013801101fd004e00380190016003c01591491e560bfc002802701e21ea44ba887300261e140bd4013857a0152007c79f04b63cac2c9833510660ec423b8f171e6a181c2dd81208017002c003832305fe001401380090f0a02c457b80e71539002e00c825b000e3cac2c983350666002c1ef852701ae05dc007811d09fa1dec97c86dd05060a8c0b9812901a9002e97c80070646001489e80071e5603c400c845705fe001401380ed0f5225a44ba8bbf10e600040058013002a006c7d88abe80370e140828386802b1ea44b48bbf184202c2009cfb1164d002e795859306460644005801300ee069c04a8039274602c2008c97510e600441c340139e56164c1918191032a01dc005400f9e56164c19a833307be149c06b84c3023a064478b80150f9e11fc0e2849f00d2044c0a7400b8322164c27d810708f64392003c00b0bd6001c007858b1af2164c0ae87cd007a096ca1a85090066004c8a4879f00c600bc02581ed003a006c07284eb0855006e831849d00350076265846b00371c9c35b4013804e0014007858b001600f412d815d0a1235e4a1a801b12d22efc4b588bd0bd61f340d68561010601142d78ffb0a761bbc21786b71e9607b43ba804a801f002c00280270fb6369c35e86d7012e003c82f803d04b60a3c14582bd023201bc01587a9147225ac4b8897312ea24e468b8cfd10e600843c28ab315ee2c2452782131539003e0058da7012e1f6c36b86dd0d7a17ac00380050106149c6b284fd012206440b58047077e07f4092800f0f0a2acc5878b09149e061c582400f801a072405c810f01e603ec4cd400da8e20bc2005c00d20be452404c8005001e006412d828b057a046400585610f0a2acc8438af6801700348a48019001e096c14582bd02320a3c137800b20be001401387d90fb600fc50c802b0dd2423409387a908f625c427e8d17003e1e7c05587f51335003e0068007001e35e42c9815d09e213b400c905f2292096ca1a80630066087c00e400f801a1f6c35e905f22920014013802b00320504007802d0f5225c468b8013003f1e145598b09149e121c9c78b0480271f6c12d87d922920af408480cf017a1ba48fd83c71f6611dc020400f8f3e096c10f92ad018e05cc1518285026607c40ec81fb21c1003600f8d79035a1584003800d0062001400c9435008a00ac001878515ee463c009800e803f001c0068031006e010c00280270fb6007c17693e70dc6013412d828f05160af450c908d024e0a6400d80ff234a1e144b485a319ca34aa026c04709ee13ec1ed841524420a3c145809d028e065c323805918e5011e3bf80c7019a4322021c031011500de003800d0062001401381910fb21f6c00f84f709f6020c3ae875507b61054910828f006e02dc05a81470246191c00d91a50f0a25a458392d923d22c1201bc06d1afa06d2018c58b0a4e024427b84fd219e0f7c97c8ca6803b00bc75e401b8ca606c43d4400d800e0014013800d005600640188561035a35e42c9815d09e213b4a1a8033006e011400d801d0f52193c3c28009085a2bdc8c78a9d09562cba00ec02b12d22efc436801d0cf60ca46d5401b800a003400380310ac206b400c8d79286a0114015859302ba13c42768033006e009c088809500861ea4327801b0ca5010e4b58969117a2efc021404596062afc5878a5b0b4625b2021cfb10b5e0d0c29e80a7183900de12d8ebd005e1e8410f87808063025c006801f808a022a00ed1911f624c9c136401b844e037c26081ca801b001c00280270b16149c048800d0036145c00c92f901c604643d48969177e007c058401b832201dc02e84f2801b) (ReplayFast.packedGroup 3 0x47c2bc832d04b60374a1a8061129a253c0a38d791286263c08e93850e5e01c42938088800f026c0088079000a012437b87df004600b401d8001000e385c36c8807022e00540048013228e1f8c4c689430c4e055400586dd00c2047a005c0090026451c0c881ad0002385c3ed8bcf074a065400583df08fe1dd424c88ee802b0044000809b0db2045c70b8807000a01e402480230582373c4c588bd023e08cc196825b1bfe005200cc01100020cb408640078022012403c800100e203bc03f801b0112045c6374005802200040108023003a089400381b70009001e011809b00020b044d4816d0f4200d408a80c70a12)) (q (ReplayFast.packedGroup 2 0x1e4112800501021cbc4c5894b000615e2002c011044a001c002800101ba0cb4059803b023201e400680490dee0224002808f0b521f8c4c6894327763b844aa870902cd001e008805e800b026c0028be30001001600880010046001400f8224800b008c0088005009200ec03c80010dee026c00380810006) (ReplayFast.packedGroup 1 0xb800f000600049434003804a0006001836f0001000e0018019023d000e008803b0112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195390 : (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) p2195390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  intro h11 h12 h43 h58 h114 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3260 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,(R Z1794 u107 107),Z2482⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1306,(R Z4068 u27 27),Z1306,Z1306⟩,Z1958,Z2682⟩,⟨⟨(R Z735 u75 75),Z3661,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1482,Z4145,Z1482,Z1482⟩,(R u43 (R u11 Z2188 11) 43),Z2817⟩,⟨⟨Z951,Z3877,Z951,Z951⟩,Z1599,Z2361,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3278,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1153 71),Z4000,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,Z2594⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3445,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨(R Z1371 u75 75),Z4085,(R Z1371 u75 75),(R Z1371 u75 75)⟩,(R u71 Z2000 71),Z2727⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3737,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1513,Z4161,Z1513,Z1513⟩,(R u12 Z2241 12),Z2843⟩,⟨⟨Z986,Z3907,Z986,Z986⟩,Z1624,Z2382,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3301,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1191,(R Z4033 u27 27),Z1191,Z1191⟩,Z1884,Z2639⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1406,Z4102,Z1406,Z1406⟩,Z2043,Z2755⟩,⟨⟨Z860,Z3786,Z860,Z860⟩,Z1533,(R (R Z2302 u41 41) u61 61),Z2872⟩,⟨⟨(R Z1028 u5 5),(R Z3925 u114 114),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1676 65),Z2424,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u121 Z1252 121),Z4050,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1918 6),Z2656⟩,⟨⟨(R u70 Z664 70),Z3615,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1455,Z4120,Z1455,Z1455⟩,Z2144,Z2793⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3830,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1571,Z2329,Z2899⟩,⟨⟨(R u6 Z1060 6),Z3948,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u114 114),Z2461,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3266,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1120 7),(R Z3986 u27 27),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2486⟩,⟨⟨(R u65 Z412 65),Z3388,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1317 u122 122),(R Z4072 u27 27),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1968 7),Z2692⟩,⟨⟨Z755,Z3689,Z755,Z755⟩,⟨Z1488,(R Z4149 u114 114),Z1488,Z1488⟩,(R u43 Z2225 43),Z2823⟩,⟨⟨Z972,Z3881,Z972,Z972⟩,Z1611,Z2366,(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3282,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,Z4004,Z1163,Z1163⟩,Z1849,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨Z1375,Z4089,Z1375,Z1375⟩,Z2005,Z2733⟩,⟨⟨(R u65 Z830 65),Z3758,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1518,Z4165,Z1518,Z1518⟩,Z2261,Z2847⟩,⟨⟨Z998,Z3911,Z998,Z998⟩,Z1634,(R u43 Z2388 43),(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3305,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1200,Z4037,Z1200,Z1200⟩,Z1892,Z2644⟩,⟨⟨(R Z632 u69 69),Z3564,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1414,Z4107,Z1414,Z1414⟩,Z2060,Z2759⟩,⟨⟨Z876,Z3801,Z876,Z876⟩,Z1543,Z2307,Z2881⟩,⟨⟨Z1037,Z3929,Z1037,Z1037⟩,(R u65 Z1684 65),(R Z2433 u107 107),Z3178⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1260 121),Z4055,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1925 6),Z2660⟩,⟨⟨(R u70 Z673 70),Z3619,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1460,(R Z4133 u114 114),Z1460,Z1460⟩,Z2152,(R Z2802 u114 114)⟩,⟨⟨Z929,Z3858,Z929,Z929⟩,Z1576,Z2333,Z2906⟩,⟨⟨Z1079,Z3956,Z1079,Z1079⟩,Z1746,Z2465,(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3270,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,Z3990,Z1132,Z1132⟩,Z1824,(R u121 Z2529 121)⟩,⟨⟨Z453,Z3432,Z453,Z453⟩,⟨(R Z1321 u122 122),(R Z4076 u27 27),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1977 7),(R Z2696 u114 114)⟩,⟨⟨Z775,Z3716,Z775,Z775⟩,⟨Z1496,Z4153,Z1496,Z1496⟩,(R u43 (R u12 Z2230 12) 43),Z2834⟩,⟨⟨Z976,Z3885,Z976,Z976⟩,Z1615,Z2371,(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3292,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1172,Z4008,Z1172,Z1172⟩,Z1860,Z2625⟩,⟨⟨Z610,Z3510,Z610,Z610⟩,⟨Z1390,Z4094,Z1390,Z1390⟩,Z2022,Z2745⟩,⟨⟨(R u65 Z837 65),Z3762,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1523,(R (R Z2274 u76 76) u107 107),Z2854⟩,⟨⟨Z1002,Z3915,Z1002,Z1002⟩,Z1638,Z2396,Z3086⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3309,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1210,Z4042,Z1210,Z1210⟩,(R Z1902 u69 69),Z2648⟩,⟨⟨(R u6 Z641 6),Z3593,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1426 u76 76),Z4111,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u121 Z2096 121),Z2766⟩,⟨⟨(R Z896 u114 114),Z3808,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1562,Z2315,Z2885⟩,⟨⟨Z1045,Z3933,Z1045,Z1045⟩,Z1696,Z2438,Z3200⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3337,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1286,Z4059,Z1286,Z1286⟩,(R u70 Z1941 70),Z2664⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,Z2161,Z2807⟩,⟨⟨Z937,Z3862,Z937,Z937⟩,Z1582,Z2342,Z2910⟩,⟨⟨(R u70 Z1093 70),(R Z3966 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u43 Z1754 43),Z2469,Z3243⟩⟩⟩,⟨⟨⟨⟨Z35,Z3274,Z35,Z35⟩,⟨(R u71 Z1146 71),Z3994,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,(R u58 Z2552 58)⟩,⟨⟨(R Z468 u76 76),Z3437,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1355,Z4081,Z1355,Z1355⟩,(R u71 Z1993 71),Z2703⟩,⟨⟨(R Z791 u76 76),Z3722,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1509,Z4157,Z1509,Z1509⟩,Z2234,Z2838⟩,⟨⟨Z981,Z3900,Z981,Z981⟩,Z1619,Z2377,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3296,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1181,Z4012,Z1181,Z1181⟩,(R Z1875 u5 5),Z2630⟩,⟨⟨Z618,Z3519,Z618,Z618⟩,⟨(R u12 Z1395 12),Z4098,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2034,(R Z2751 u125 125)⟩,⟨⟨Z847,Z3776,Z847,Z847⟩,Z1529,Z2291,Z2858⟩,⟨⟨Z1011,Z3921,Z1011,Z1011⟩,(R u1 Z1653 1),Z2412,Z3097⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3315,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1215,Z4046,Z1215,Z1215⟩,(R u6 Z1909 6),Z2652⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1436,(R Z4116 u114 114),Z1436,Z1436⟩,(R u121 Z2109 121),Z2782⟩,⟨⟨Z902,Z3826,Z902,Z902⟩,Z1566,(R Z2325 u125 125),Z2891⟩,⟨⟨(R Z1054 u69 69),Z3937,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1718,Z2457,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1298,(R Z4063 u27 27),Z1298,Z1298⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨(R u71 Z721 71),Z3654,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1478 u125 125),Z4141,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2167 u122 122),Z2812⟩,⟨⟨Z947,Z3868,Z947,Z947⟩,Z1586,Z2357,(R u121 Z2938 121)⟩,⟨⟨(R u70 Z1100 70),Z3974,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1773,Z2474,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R Z3261 u125 125),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u7 Z1113 7),Z3983,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1796 u107 107),Z2483⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1307,(R Z4069 u27 27),Z1307,Z1307⟩,(R u7 Z1962 7),Z2683⟩,⟨⟨Z739,Z3663,Z739,Z739⟩,⟨Z1483,Z4146,Z1483,Z1483⟩,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z2819⟩,⟨⟨Z952,Z3878,Z952,Z952⟩,Z1608,Z2362,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3279,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1155 71),(R Z4001 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1846,Z2613⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3446,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨(R Z1372 u75 75),Z4086,(R Z1372 u75 75),(R Z1372 u75 75)⟩,(R u71 Z2002 71),Z2729⟩,⟨⟨(R u65 Z821 65),Z3739,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1514,Z4162,Z1514,Z1514⟩,(R u12 Z2242 12),Z2844⟩,⟨⟨Z990,Z3908,Z990,Z990⟩,Z1625,(R u43 Z2383 43),(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1193,Z4034,Z1193,Z1193⟩,Z1886,Z2641⟩,⟨⟨(R Z628 u69 69),Z3547,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1408,Z4104,Z1408,Z1408⟩,Z2048,Z2756⟩,⟨⟨Z866,Z3787,Z866,Z866⟩,Z1534,Z2303,Z2875⟩,⟨⟨Z1032,(R Z3926 u114 114),Z1032,Z1032⟩,(R u65 Z1679 65),(R Z2429 u107 107),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u121 Z1255 121),Z4051,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1920 6),Z2657⟩,⟨⟨(R u70 Z667 70),Z3616,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1456,Z4121,Z1456,Z1456⟩,Z2147,Z2794⟩,⟨⟨Z925,Z3831,Z925,Z925⟩,Z1572,Z2330,Z2902⟩,⟨⟨(R u6 Z1065 6),(R Z3950 u27 27),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1743 u114 114),Z2462,(R (R Z3232 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3267,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1122 7),Z3987,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1806,Z2487⟩,⟨⟨(R Z417 u75 75),Z3390,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R Z1318 u122 122),(R Z4073 u27 27),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1971 7),Z2693⟩,⟨⟨(R u12 Z758 12),Z3690,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1492,(R Z4150 u114 114),Z1492,Z1492⟩,(R u43 (R u12 Z2227 12) 43),Z2824⟩,⟨⟨Z973,Z3882,Z973,Z973⟩,Z1612,Z2367,(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3283,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1167,Z4005,Z1167,Z1167⟩,Z1850,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3501,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1386,Z4090,Z1386,Z1386⟩,Z2011,Z2736⟩,⟨⟨(R u65 Z832 65),Z3759,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1519,Z4166,Z1519,Z1519⟩,Z2263,Z2849⟩,⟨⟨Z999,Z3912,Z999,Z999⟩,Z1635,Z2390,Z3083⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3306,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1202,Z4039,Z1202,Z1202⟩,Z1895,Z2645⟩,⟨⟨Z633,Z3566,Z633,Z633⟩,⟨Z1416,Z4108,Z1416,Z1416⟩,Z2061,Z2760⟩,⟨⟨Z882,Z3803,Z882,Z882⟩,Z1549,Z2309,Z2882⟩,⟨⟨Z1039,Z3930,Z1039,Z1039⟩,(R u65 Z1685 65),(R Z2434 u107 107),(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1261 121),(R Z4056 u114 114),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1935 70),Z2661⟩,⟨⟨(R u70 Z674 70),Z3620,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1462,Z4134,Z1462,Z1462⟩,Z2154,(R Z2804 u114 114)⟩,⟨⟨Z931,Z3859,Z931,Z931⟩,Z1578,Z2335,Z2907⟩,⟨⟨(R u70 Z1086 70),Z3958,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u43 Z1748 43),Z2466,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3271,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1139 71),Z3991,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1825,(R u121 Z2531 121)⟩,⟨⟨Z454,Z3433,Z454,Z454⟩,⟨Z1349,Z4077,Z1349,Z1349⟩,(R u7 Z1978 7),(R Z2697 u114 114)⟩,⟨⟨(R Z786 u76 76),Z3718,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1497,Z4154,Z1497,Z1497⟩,(R u43 Z2231 43),Z2835⟩,⟨⟨Z977,Z3886,Z977,Z977⟩,Z1616,Z2372,(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3293,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1174,Z4009,Z1174,Z1174⟩,Z1866,Z2626⟩,⟨⟨Z612,Z3512,Z612,Z612⟩,⟨(R u12 Z1392 12),(R Z4095 u114 114),(R u12 Z1392 12),(R u12 Z1392 12)⟩,Z2025,(R Z2747 u125 125)⟩,⟨⟨Z840,Z3763,Z840,Z840⟩,Z1525,Z2276,Z2855⟩,⟨⟨Z1003,Z3916,Z1003,Z1003⟩,Z1639,(R u43 Z2399 43),Z3087⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3310,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1212,Z4043,Z1212,Z1212⟩,(R Z1903 u69 69),Z2649⟩,⟨⟨(R u6 Z642 6),Z3595,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1428,Z4112,Z1428,Z1428⟩,(R u121 Z2098 121),Z2768⟩,⟨⟨(R Z897 u114 114),Z3816,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1563,Z2317,Z2886⟩,⟨⟨Z1048,Z3934,Z1048,Z1048⟩,Z1705,Z2449,Z3204⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3339,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u58 Z1287 58),Z4060,(R u58 Z1287 58),(R u58 Z1287 58)⟩,(R u70 Z1944 70),Z2665⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨Z1471,Z4138,Z1471,Z1471⟩,(R Z2164 u122 122),Z2808⟩,⟨⟨Z939,Z3863,Z939,Z939⟩,Z1583,Z2343,Z2911⟩,⟨⟨(R u70 Z1095 70),Z3968,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1760 43),Z2470,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3275,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1148 71),Z3997,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,Z2560⟩,⟨⟨(R Z469 u76 76),Z3439,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1359,Z4082,Z1359,Z1359⟩,(R u71 Z1994 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z792,Z3724,Z792,Z792⟩,⟨Z1510,Z4158,Z1510,Z1510⟩,(R u12 Z2236 12),Z2839⟩,⟨⟨Z982,Z3902,Z982,Z982⟩,Z1620,Z2378,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3297,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1184,Z4013,Z1184,Z1184⟩,Z1880,Z2632⟩,⟨⟨Z619,Z3531,Z619,Z619⟩,⟨Z1402,Z4099,Z1402,Z1402⟩,Z2038,(R Z2752 u125 125)⟩,⟨⟨Z849,Z3778,Z849,Z849⟩,Z1530,(R (R Z2297 u41 41) u61 61),Z2859⟩,⟨⟨Z1013,Z3922,Z1013,Z1013⟩,(R u65 Z1670 65),Z2416,Z3098⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3316,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u121 Z1246 121),Z4047,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1912 6),Z2653⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4117,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R Z2112 u107 107),Z2783⟩,⟨⟨Z905,Z3827,Z905,Z905⟩,Z1567,(R Z2326 u125 125),Z2892⟩,⟨⟨(R Z1055 u69 69),Z3938,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1721,Z2458,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1300,(R Z4064 u27 27),Z1300,Z1300⟩,(R u70 Z1950 70),Z2679⟩,⟨⟨(R u71 Z726 71),Z3656,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1479 u125 125),Z4142,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2168 u122 122),Z2813⟩,⟨⟨Z948,Z3873,Z948,Z948⟩,Z1587,Z2358,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z1102 70),Z3976,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2478,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1797 u107 107),Z2484⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1309,(R (R Z4070 u27 27) u114 114),Z1309,Z1309⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨(R u12 Z751 12),Z3668,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1484,(R Z4147 u114 114),Z1484,Z1484⟩,Z2223,Z2820⟩,⟨⟨Z957,Z3879,Z957,Z957⟩,Z1609,Z2363,(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3280,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1156 71),(R Z4002 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u12 Z553 12),Z3477,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1373 u75 75),Z4087,(R Z1373 u75 75),(R Z1373 u75 75)⟩,(R u71 Z2003 71),Z2730⟩,⟨⟨(R u65 Z824 65),Z3741,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1516,Z4163,Z1516,Z1516⟩,(R u12 Z2243 12),Z2845⟩,⟨⟨Z992,(R Z3909 u27 27),Z992,Z992⟩,Z1626,Z2385,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3303,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1194,Z4035,Z1194,Z1194⟩,Z1889,Z2642⟩,⟨⟨(R Z630 u69 69),Z3550,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1410,Z4105,Z1410,Z1410⟩,Z2049,Z2757⟩,⟨⟨Z872,Z3789,Z872,Z872⟩,Z1536,Z2304,Z2878⟩,⟨⟨Z1034,Z3927,Z1034,Z1034⟩,(R u65 Z1681 65),(R Z2430 u107 107),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u121 Z1257 121),Z4052,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1921 6),Z2658⟩,⟨⟨(R u70 Z668 70),Z3617,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1457,Z4122,Z1457,Z1457⟩,Z2148,(R Z2800 u114 114)⟩,⟨⟨Z926,Z3832,Z926,Z926⟩,Z1573,Z2331,Z2903⟩,⟨⟨(R u6 Z1073 6),Z3952,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1744 u114 114),Z2463,(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3268,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1129 7),Z3988,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1820,(R u121 Z2525 121)⟩,⟨⟨Z421,Z3412,Z421,Z421⟩,⟨(R Z1319 u122 122),(R Z4074 u27 27),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1974 7),(R Z2694 u114 114)⟩,⟨⟨Z768,Z3696,Z768,Z768⟩,⟨Z1493,(R Z4151 u114 114),Z1493,Z1493⟩,(R u43 Z2228 43),Z2832⟩,⟨⟨Z974,Z3883,Z974,Z974⟩,Z1613,Z2368,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3284,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1168,Z4006,Z1168,Z1168⟩,Z1851,Z2621⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3505,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R u12 Z1387 12),Z4091,(R u12 Z1387 12),(R u12 Z1387 12)⟩,Z2016,Z2738⟩,⟨⟨(R u65 Z834 65),Z3760,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1520,Z4167,Z1520,Z1520⟩,Z2266,Z2850⟩,⟨⟨Z1000,Z3913,Z1000,Z1000⟩,Z1636,(R u43 Z2393 43),Z3084⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3307,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1204,Z4040,Z1204,Z1204⟩,(R Z1900 u69 69),Z2646⟩,⟨⟨(R u6 Z635 6),Z3589,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1419,Z4109,Z1419,Z1419⟩,Z2062,Z2764⟩,⟨⟨(R Z894 u114 114),Z3805,(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R Z1555 u15 15) u27 27),Z2311,Z2883⟩,⟨⟨Z1041,Z3931,Z1041,Z1041⟩,Z1687,Z2435,Z3198⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1263,Z4057,Z1263,Z1263⟩,(R u70 Z1938 70),Z2662⟩,⟨⟨(R u70 Z676 70),Z3632,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1465,Z4135,Z1465,Z1465⟩,Z2156,(R Z2805 u114 114)⟩,⟨⟨Z933,Z3860,Z933,Z933⟩,Z1579,Z2340,Z2908⟩,⟨⟨(R u70 Z1089 70),Z3962,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u43 Z1751 43),Z2467,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1142 71),Z3992,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1827,(R u121 Z2532 121)⟩,⟨⟨Z457,Z3434,Z457,Z457⟩,⟨Z1350,Z4078,Z1350,Z1350⟩,(R u71 Z1988 71),(R Z2699 u114 114)⟩,⟨⟨(R Z787 u76 76),Z3719,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1506,Z4155,Z1506,Z1506⟩,(R u43 (R u12 Z2232 12) 43),Z2836⟩,⟨⟨Z978,Z3896,Z978,Z978⟩,Z1617,Z2374,(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3294,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1176,Z4010,Z1176,Z1176⟩,Z1869,Z2627⟩,⟨⟨Z613,Z3514,Z613,Z613⟩,⟨Z1393,Z4096,Z1393,Z1393⟩,Z2028,(R Z2748 u125 125)⟩,⟨⟨Z845,Z3764,Z845,Z845⟩,Z1526,Z2278,Z2856⟩,⟨⟨Z1004,Z3917,Z1004,Z1004⟩,(R u1 Z1644 1),Z2410,Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3313,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1213,Z4044,Z1213,Z1213⟩,(R Z1904 u69 69),Z2650⟩,⟨⟨(R u6 Z647 6),Z3596,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1430,Z4114,Z1430,Z1430⟩,(R u121 Z2100 121),Z2778⟩,⟨⟨Z898,Z3820,Z898,Z898⟩,Z1564,Z2320,Z2887⟩,⟨⟨(R Z1051 u69 69),Z3935,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2450,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3341,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1290 u25 25),Z4061,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u70 Z1946 70),Z2666⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1476 u125 125),Z4139,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2165,Z2810⟩,⟨⟨Z942,Z3864,Z942,Z942⟩,Z1584,Z2345,(R u121 Z2936 121)⟩,⟨⟨(R u70 Z1097 70),Z3970,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u43 Z1763 43),Z2472,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3276,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1150 71),Z3998,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,(R u58 Z2561 58)⟩,⟨⟨(R Z473 u76 76),Z3441,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1369 u75 75),(R Z4083 u114 114),(R Z1369 u75 75),(R Z1369 u75 75)⟩,(R u71 Z1997 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u1 Z795 1),Z3733,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1511,Z4159,Z1511,Z1511⟩,(R u12 Z2239 12),Z2840⟩,⟨⟨Z984,Z3905,Z984,Z984⟩,Z1622,Z2379,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3299,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1186,Z4014,Z1186,Z1186⟩,Z1881,Z2633⟩,⟨⟨Z622,Z3543,Z622,Z622⟩,⟨Z1403,Z4100,Z1403,Z1403⟩,Z2040,Z2753⟩,⟨⟨Z856,Z3782,Z856,Z856⟩,Z1531,(R (R Z2299 u41 41) u61 61),Z2865⟩,⟨⟨Z1019,Z3923,Z1019,Z1019⟩,(R u65 Z1673 65),Z2418,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u121 Z1249 121),(R Z4048 u27 27),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1914 6),Z2654⟩,⟨⟨(R u6 Z653 6),Z3613,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4118,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2117,Z2787⟩,⟨⟨Z911,Z3828,Z911,Z911⟩,Z1569,(R Z2327 u125 125),Z2896⟩,⟨⟨(R Z1056 u69 69),Z3942,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1724,Z2459,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1301,(R Z4065 u27 27),Z1301,Z1301⟩,(R u70 Z1951 70),Z2680⟩,⟨⟨(R u71 Z727 71),Z3658,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1480 u125 125),Z4143,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2169 u122 122),Z2814⟩,⟨⟨Z949,Z3874,Z949,Z949⟩,Z1589,Z2359,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z1103 70),Z3978,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2479,(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3264,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1118 7),(R Z3985 u27 27),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1798 u107 107),Z2485⟩,⟨⟨(R u65 Z411 65),Z3385,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1312,(R Z4071 u27 27),Z1312,Z1312⟩,(R u7 Z1967 7),Z2691⟩,⟨⟨(R u12 Z752 12),Z3670,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨Z1485,(R Z4148 u114 114),Z1485,Z1485⟩,(R u43 Z2224 43),Z2821⟩,⟨⟨Z960,Z3880,Z960,Z960⟩,Z1610,Z2365,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3281,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,Z4003,Z1158,Z1158⟩,Z1848,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z580,Z3486,Z580,Z580⟩,⟨(R Z1374 u75 75),Z4088,(R Z1374 u75 75),(R Z1374 u75 75)⟩,(R u71 Z2004 71),Z2732⟩,⟨⟨(R u65 Z828 65),Z3756,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1517,Z4164,Z1517,Z1517⟩,Z2260,Z2846⟩,⟨⟨Z995,(R Z3910 u27 27),Z995,Z995⟩,Z1632,(R u43 Z2387 43),(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3304,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1198,Z4036,Z1198,Z1198⟩,Z1890,Z2643⟩,⟨⟨(R Z631 u69 69),Z3563,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1412,(R Z4106 u114 114),Z1412,Z1412⟩,Z2059,Z2758⟩,⟨⟨Z873,Z3791,Z873,Z873⟩,Z1538,Z2306,Z2880⟩,⟨⟨Z1035,Z3928,Z1035,Z1035⟩,(R u65 Z1682 65),(R Z2431 u107 107),Z3158⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 Z1258 121),Z4054,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1923 6),Z2659⟩,⟨⟨(R u70 Z670 70),Z3618,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1459,Z4132,Z1459,Z1459⟩,Z2150,(R Z2801 u114 114)⟩,⟨⟨Z928,Z3854,Z928,Z928⟩,Z1575,Z2332,Z2904⟩,⟨⟨(R u6 Z1077 6),Z3954,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u114 114),Z2464,(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3269,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1130 7),Z3989,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1823,(R u121 Z2528 121)⟩,⟨⟨(R Z446 u9 9),Z3417,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R Z1320 u122 122),(R Z4075 u27 27),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1976 7),(R Z2695 u114 114)⟩,⟨⟨Z769,Z3708,Z769,Z769⟩,⟨Z1494,(R Z4152 u114 114),Z1494,Z1494⟩,(R u43 Z2229 43),Z2833⟩,⟨⟨Z975,Z3884,Z975,Z975⟩,Z1614,Z2369,(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3291,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1170,Z4007,Z1170,Z1170⟩,Z1852,Z2624⟩,⟨⟨Z609,Z3508,Z609,Z609⟩,⟨(R u12 Z1389 12),Z4093,(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2019,Z2739⟩,⟨⟨(R u65 Z835 65),Z3761,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1522,(R (R Z2271 u76 76) u107 107),Z2853⟩,⟨⟨Z1001,Z3914,Z1001,Z1001⟩,Z1637,(R u43 Z2394 43),Z3085⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3308,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1207,(R Z4041 u114 114),Z1207,Z1207⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨(R u6 Z638 6),Z3591,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1422 u76 76),Z4110,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2063,Z2765⟩,⟨⟨(R Z895 u114 114),Z3806,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1561,Z2313,Z2884⟩,⟨⟨Z1043,Z3932,Z1043,Z1043⟩,Z1693,Z2436,Z3199⟩⟩,⟨⟨⟨Z315,Z3335,Z315,Z315⟩,⟨Z1269,Z4058,Z1269,Z1269⟩,(R u70 Z1940 70),Z2663⟩,⟨⟨(R u70 Z677 70),Z3635,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1466,Z4136,Z1466,Z1466⟩,Z2158,Z2806⟩,⟨⟨Z935,Z3861,Z935,Z935⟩,Z1581,Z2341,Z2909⟩,⟨⟨(R u70 Z1091 70),Z3964,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,Z2468,Z3242⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3273,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1144 71),Z3993,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,(R Z2537 u114 114)⟩,⟨⟨Z466,Z3436,Z466,Z466⟩,⟨Z1353,Z4079,Z1353,Z1353⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨(R Z790 u76 76),Z3721,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1508,Z4156,Z1508,Z1508⟩,(R u43 (R u12 Z2233 12) 43),Z2837⟩,⟨⟨Z979,Z3899,Z979,Z979⟩,Z1618,Z2376,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3295,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1178,Z4011,Z1178,Z1178⟩,(R Z1874 u5 5),Z2629⟩,⟨⟨Z616,Z3515,Z616,Z616⟩,⟨(R u12 Z1394 12),Z4097,(R u12 Z1394 12),(R u12 Z1394 12)⟩,Z2033,(R Z2750 u125 125)⟩,⟨⟨Z846,Z3775,Z846,Z846⟩,Z1528,Z2285,Z2857⟩,⟨⟨Z1009,Z3918,Z1009,Z1009⟩,(R u1 Z1647 1),Z2411,Z3096⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3314,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1214,Z4045,Z1214,Z1214⟩,Z1905,Z2651⟩,⟨⟨(R u6 Z648 6),Z3598,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1431,Z4115,Z1431,Z1431⟩,(R u121 Z2107 121),Z2781⟩,⟨⟨Z899,Z3823,Z899,Z899⟩,Z1565,(R Z2323 u125 125),Z2890⟩,⟨⟨(R Z1053 u69 69),Z3936,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2456,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1297,Z4062,Z1297,Z1297⟩,(R u70 Z1947 70),Z2667⟩,⟨⟨(R u71 Z720 71),Z3652,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1477 u125 125),(R Z4140 u114 114),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2166 u122 122),Z2811⟩,⟨⟨Z945,Z3866,Z945,Z945⟩,Z1585,Z2356,(R u121 Z2937 121)⟩,⟨⟨(R u70 Z1099 70),Z3972,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u3 3),Z2473,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3277,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1152 71),Z3999,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,(R Z2564 u49 49)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3443,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1370,Z4084,Z1370,Z1370⟩,(R u71 Z1999 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u1 Z804 1),Z3735,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1512,Z4160,Z1512,Z1512⟩,Z2240,Z2841⟩,⟨⟨Z985,Z3906,Z985,Z985⟩,Z1623,Z2381,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3300,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1190,Z4032,Z1190,Z1190⟩,Z1883,Z2636⟩,⟨⟨Z625,Z3545,Z625,Z625⟩,⟨Z1405,Z4101,Z1405,Z1405⟩,Z2042,Z2754⟩,⟨⟨Z858,Z3784,Z858,Z858⟩,Z1532,(R Z2300 u61 61),Z2869⟩,⟨⟨Z1022,Z3924,Z1022,Z1022⟩,(R u65 Z1675 65),Z2422,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u121 Z1251 121),Z4049,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1915 6),Z2655⟩,⟨⟨(R u70 Z661 70),Z3614,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4119,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2139 u41 41),Z2788⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3829,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1570,(R Z2328 u125 125),Z2897⟩,⟨⟨Z1057,Z3946,Z1057,Z1057⟩,Z1730,Z2460,Z3211⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1303,(R Z4066 u27 27),Z1303,Z1303⟩,Z1952,Z2681⟩,⟨⟨(R u71 Z732 71),Z3660,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1481,Z4144,Z1481,Z1481⟩,(R u43 (R u11 Z2177 11) 43),Z2815⟩,⟨⟨Z950,Z3875,Z950,Z950⟩,Z1595,Z2360,(R u121 Z2944 121)⟩,⟨⟨Z1105,Z3981,Z1105,Z1105⟩,Z1784,Z2480,(R Z3259 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195390 ok2195390)
