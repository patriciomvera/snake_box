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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 17046683700) (lf 16040452267) (lf 16040452267)) (lf 1053962173398212802) (lf 9076843046387410583718)) (node (node (lf 1319057) (lf 3408193) (lf 1319057) (lf 1319057)) (node (lf 105565532897448) (lf 128658296356966) (lf 105565532897448) (lf 105565532897448)) (lf 14295916691) (lf 15906726093)) (node (node (lf 6509830173) (lf 3375481) (lf 6509830173) (lf 6509830173)) (lf 106115691405471) (lf 999920078253867210) (lf 132507192074417)) (node (node (lf 101716705222821) (lf 14630838362) (lf 101716705222821) (lf 101716705222821)) (lf 13490495683) (lf 106389051217826615441096736) (lf 1720445434923302974))) (node (node (node (lf 565253) (lf 3260685) (lf 565253) (lf 565253)) (node (lf 106114751783081) (lf 119859250413626) (lf 106114751783081) (lf 106114751783081)) (lf 15906513101) (lf 15638257865)) (node (node (lf 172041) (lf 3342667) (lf 172041) (lf 172041)) (lf 103916399648939) (lf 990910679573217476) (lf 62129856929839)) (node (node (lf 12013854883) (lf 3473791) (lf 12013854883) (lf 12013854883)) (lf 9371810785588751548574) (lf 105181121517887267174711324) (lf 1859795)) (node (node (lf 10994736874783114616866) (lf 12885426193) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 141302345441441) (lf 1153061708313116862))) (node (node (node (lf 368645) (lf 3522845) (lf 368645) (lf 368645)) (node (lf 12550824083) (lf 138551351017536) (lf 12550824083) (lf 12550824083)) (lf 14027448519) (lf 9150666052579047833768)) (node (node (lf 120407194820755) (lf 3178845) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 991321) (lf 140203907735783)) (node (node (lf 1324114368627269666) (lf 12483338298) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691389105) (lf 139103053717661) (lf 1144050661371723958)) (node (node (lf 3288703019) (lf 16643981329) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 15906709731) (lf 70926889525345))) (node (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 1107989974220161190) (lf 136353669906516) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 62128917192777) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 3359083) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 52233044189259) (lf 9372026984762097385646)) (node (node (lf 1384489) (lf 16107217008) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 123710025195727) (lf 8389369917)) (node (node (lf 15906218149) (lf 131952670539816) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 1612349146718330950) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651750) (lf 14228570196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 66528037642343)) (node (node (lf 12013707411) (lf 3522881) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 16980517101)) (node (node (lf 123705863954589) (lf 3473785) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 999919527894007962) (lf 141303419347121)) (node (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 13758963909) (lf 106390194929469984315408416) (lf 141304358953199))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 10330573028833030733832) (lf 3424597) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 105015911276699) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 8338730055520019054755) (lf 1106053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 123709890977949) (lf 1024121)) (node (node (lf 129204227498147) (lf 14227767313) (lf 129204227498147) (lf 129204227498147)) (lf 927851487757353094) (lf 9445746397716005126304) (lf 70927023841393))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 3557072917) (lf 123158724870216) (lf 3557072917) (lf 3557072917)) (lf 14966972619) (lf 61030076604459)) (node (node (lf 981871590655615122) (lf 3408225) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 66526963769417) (lf 140203907735727)) (node (node (lf 100617059377319) (lf 13422862408) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744817) (lf 9298167940976811278492) (lf 141303956299993)) (node (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 15235326117) (lf 70926621089857))) (node (node (node (lf 1433735) (lf 3424565) (lf 1433735) (lf 1433735)) (node (lf 66524816023605) (lf 126458467762266) (lf 66524816023605) (lf 66524816023605)) (lf 132506252353743) (lf 1941613)) (node (node (lf 14832345237) (lf 3539307) (lf 14832345237) (lf 14832345237)) (lf 1135012671898730668) (lf 1558297154291458074) (lf 62129454063665)) (node (node (lf 89464347826477860678582308) (lf 16912523388) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161584323) (lf 140202833862815) (lf 141304224653501)) (node (node (lf 3288719399) (lf 1490996) (lf 3288719399) (lf 3288719399)) (lf 129206509478091) (lf 1612349146650951718) (lf 141304224686305)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 15704965226) (lf 62126769446959) (lf 62126769446959)) (lf 6241755205) (lf 66527500754985)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 139653681234026) (lf 34638576050203) (lf 34638576050203)) (lf 119311307530389) (lf 139104396091565)) (node (node (lf 1008911880453062800) (lf 3219847) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 105015911309471) (lf 68725987057755) (lf 9445818464107210014896)) (node (node (lf 8560118005452542083208) (lf 11274616849) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 123710025179345) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 8855234388183685070992) (lf 109964048269376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449747535) (lf 16175145161)) (node (node (lf 155037179543579) (lf 3473751) (lf 155037179543579) (lf 155037179543579)) (lf 855787295844221082) (lf 5973385289) (lf 69826438324303)) (node (node (lf 11611185315) (lf 1187973) (lf 11611185315) (lf 11611185315)) (lf 70922862567457) (lf 139103053766861) (lf 1024053)) (node (node (lf 129205167055019) (lf 15033171985) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 1925347) (lf 70927023808609))) (node (node (node (lf 1417373) (lf 3424553) (lf 1417373) (lf 1417373)) (node (lf 105015777091751) (lf 136352864600136) (lf 105015777091751) (lf 105015777091751)) (lf 16040845519) (lf 1630363545428901930)) (node (node (lf 6241361947) (lf 3514795) (lf 6241361947) (lf 6241361947)) (lf 68723839311917) (lf 123709622493385) (lf 140203773485263)) (node (node (lf 127005338427555) (lf 14630821978) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 69825498701915) (lf 141303956054201)) (node (node (lf 11879686315) (lf 102265856147496) (lf 11879686315) (lf 11879686315)) (lf 8560226109437932765320) (lf 15906414757) (lf 141304359002353))) (node (node (node (lf 1695919) (lf 3440955) (lf 1695919) (lf 1695919)) (node (lf 4362543145) (lf 138553095848026) (lf 4362543145) (lf 4362543145)) (lf 132506252353737) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3375473) (lf 12819112095) (lf 12819112095)) (lf 35738356244527) (lf 122610379350171) (lf 111225898279995991998988336)) (node (node (lf 89464347826477860678565896) (lf 1187975) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235342531) (lf 1008928926708908190) (lf 140754468831420)) (node (node (lf 4228243495) (lf 14227767348) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 131407277777063) (lf 141303956250817)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 62126769446953) (lf 17047142526) (lf 62126769446953) (lf 62126769446953)) (lf 14832738507) (lf 62129453998121)) (node (node (lf 85771907383428) (lf 3457353) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414164371814563866) (lf 138555109113976) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 121510599237829) (lf 1957999)) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 68725987057749) (lf 9445818463007429755056)) (node (node (lf 58827831877675) (lf 1490961) (lf 58827831877675) (lf 58827831877675)) (lf 6912811079) (lf 123710025113761) (lf 140203773386943))) (node (node (node (lf 237585) (lf 3490073) (lf 237585) (lf 237585)) (node (lf 12550856883) (lf 126456722931776) (lf 12550856883) (lf 12550856883)) (lf 7449731143) (lf 15638012073)) (node (node (lf 102814874558611) (lf 3391835) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 8120967257) (lf 132507192090855)) (node (node (lf 56627600613411) (lf 1089588) (lf 56627600613411) (lf 56627600613411)) (lf 96718788228420168508112928) (lf 123709890928797) (lf 16712130743)) (node (node (lf 1053944579064430763) (lf 15704342545) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 99135754527527676485877768) (lf 15504007363) (lf 70927023611969))) (node (node (node (lf 385041) (lf 3260715) (lf 385041) (lf 385041)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62128917192783) (lf 131407411962059)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 106115557187757) (lf 123159866671304) (lf 9372026984762366017742)) (node (node (lf 8486285992611741450374) (lf 15436128358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933327044768) (lf 6376087631) (lf 1153058410315055288)) (node (node (lf 11879686309) (lf 119858042454056) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 129757540286628) (lf 141304358969569))) (node (node (node (lf 270353) (lf 3162431) (lf 270353) (lf 270353)) (node (lf 106115288719529) (lf 131956428636256) (lf 106115288719529) (lf 106115288719529)) (lf 8855446076609906933904) (lf 139104396091627)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 1432179870104240174) (lf 122610245066955) (lf 141303419363565)) (node (node (lf 128104447402149) (lf 12483354682) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 1843297) (lf 2089087)) (node (node (lf 12819243183) (lf 15704342580) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 135805726941383) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 141841429446660) (lf 3187075) (lf 141841429446660) (lf 141841429446660)) (node (lf 12819226791) (lf 12483739706) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 9076870068535266164902)) (node (node (lf 1450129) (lf 3440961) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 131956831289446) (lf 136352328261814) (lf 136352328261814)) (lf 14698569923) (lf 15906726061)) (node (node (lf 53330676293661) (lf 3408249) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117051) (lf 999920078253867162) (lf 141303419363505)) (node (node (lf 97318121808009) (lf 15033491552) (lf 97318121808009) (lf 97318121808009)) (lf 13758931139) (lf 106390194929471084095537184) (lf 14093889002892771967038))) (node (node (node (lf 1122437) (lf 3293453) (lf 1122437) (lf 1122437)) (node (lf 132503030849705) (lf 123157785346106) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 15638257833)) (node (node (lf 466977) (lf 3490127) (lf 466977) (lf 466977)) (lf 103916399648923) (lf 990910679573217428) (lf 69826572574823)) (node (node (lf 15235080355) (lf 3506559) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751483038) (lf 123709890978005) (lf 1859763)) (node (node (lf 102816082665643) (lf 12886089792) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 9445746397716005191888) (lf 1148553160883421374))) (node (node (node (lf 9887797121271134814212) (lf 3178785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837769598262853778) (lf 139650862661696) (lf 837769598262853778) (lf 837769598262853778)) (lf 14966989007) (lf 1925227)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504365) (lf 53332287332425) (lf 132507192058063)) (node (node (lf 96218610196643) (lf 12885426181) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 9298167940976811344076) (lf 2039929)) (node (node (lf 7315234859) (lf 16644186232) (lf 7315234859) (lf 7315234859)) (lf 128107668906183) (lf 15638225093) (lf 70926889525313))) (node (node (node (lf 1433745) (lf 3211569) (lf 1433745) (lf 1433745)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 101553901283135817486237712) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 3391851) (lf 12684894365) (lf 12684894365)) (lf 139101174472877) (lf 51133398212635) (lf 9372022478413690945710)) (node (node (lf 57727649128487) (lf 16643981317) (lf 57727649128487) (lf 57727649128487)) (lf 5033746499) (lf 140202833862875) (lf 68726792364093)) (node (node (lf 15906349229) (lf 136350717116456) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 1612349146718330918) (lf 141304224751857)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 14631223386) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 62129454243913)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399019) (lf 131957099724906) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429617172) (lf 16175177933)) (node (node (lf 123708011454621) (lf 3506553) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117039) (lf 1810525) (lf 141303419314385)) (node (node (lf 128105521225897) (lf 16644104312) (lf 128105521225897) (lf 128105521225897)) (lf 14295834821) (lf 123710025212121) (lf 141304358953183))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 136351925076026) (lf 132504104607917) (lf 132504104607917)) (lf 1695823) (lf 136904835915945)) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 188022797303878) (lf 69826438324327)) (node (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 35738356260913) (lf 121510733455565) (lf 991317)) (node (node (lf 129205167038635) (lf 14228267092) (lf 129205167038635) (lf 129205167038635)) (lf 1035937878814244998) (lf 9445746397715736690848) (lf 70927023841377))) (node (node (node (lf 1286277) (lf 3309863) (lf 1286277) (lf 1286277)) (node (lf 11363464596172608667668) (lf 126457259802696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 1630363545496281162)) (node (node (lf 981886983818403986) (lf 3440993) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 6510288969) (lf 140203773485287)) (node (node (lf 127005338443943) (lf 14227767301) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 9298167940976408625308) (lf 136905775456473)) (node (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 128107668971721) (lf 15906709701) (lf 70926620958785))) (node (node (node (lf 1695879) (lf 3506485) (lf 1695879) (lf 1695879)) (node (lf 3825639465) (lf 128657491050586) (lf 3825639465) (lf 3825639465)) (lf 123709085556937) (lf 68727060930667)) (node (node (lf 14832607389) (lf 3309933) (lf 14832607389) (lf 14832607389)) (lf 1135012671898730652) (lf 1558297154224209946) (lf 111225898279995991999184976)) (node (node (lf 89464347790445215167578120) (lf 17046683653) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15235326147) (lf 140202699612367) (lf 141304224522429)) (node (node (lf 7449485359) (lf 12482723892) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 128108608643239) (lf 141304224686273)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 16107618416) (lf 35737416605737) (lf 35737416605737)) (lf 7315628109) (lf 57731273269289)) (node (node (lf 3557007381) (lf 3375433) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371881812010) (lf 136355548954736) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 121510330785989) (lf 16980484301)) (node (node (lf 1335331) (lf 3391869) (lf 1335331) (lf 1335331)) (lf 140200551866551) (lf 53332555816989) (lf 8892402629997261095088)) (node (node (lf 8560118009301034123400) (lf 11275477032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56629748359235) (lf 141302345490649) (lf 141304358756543))) (node (node (node (lf 4899282953) (lf 3408153) (lf 4899282953) (lf 4899282953)) (node (lf 8855301943827497320592) (lf 116561118134336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5302214727) (lf 16175145129)) (node (node (lf 87421711769747) (lf 3490135) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844155546) (lf 8120901717) (lf 69826438324271)) (node (node (lf 11611218085) (lf 11274616837) (lf 11611218085) (lf 11611218085)) (lf 96718788228421268288241712) (lf 139103053766813) (lf 696373)) (node (node (lf 129205167022243) (lf 15033573472) (lf 129205167022243) (lf 129205167022243)) (lf 57729796874311) (lf 1859779) (lf 70927023808577))) (node (node (node (lf 1679517) (lf 3457321) (lf 1679517) (lf 1679517)) (node (lf 105015642841255) (lf 138551887888456) (lf 105015642841255) (lf 105015642841255)) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 4093911069) (lf 3539297) (lf 4093911069) (lf 4093911069)) (lf 68723839311901) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 127005875298467) (lf 15033171973) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595545776) (lf 6510338127) (lf 136904835801273)) (node (node (lf 11611234469) (lf 105564391079976) (lf 11611234469) (lf 11611234469)) (lf 8560262138234951729288) (lf 129757943185604) (lf 141304359002337))) (node (node (node (lf 927837191354318982) (lf 3506491) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 66524816023593) (lf 139652607492186) (lf 66524816023593) (lf 66524816023593)) (lf 8265082710607389065360) (lf 13429788191944845393964)) (node (node (lf 14966595743) (lf 3408241) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 121510733439179) (lf 111225898279995991730552880)) (node (node (lf 97318121824421) (lf 11275395112) (lf 97318121824421) (lf 97318121824421)) (lf 14161633475) (lf 1144037465621479582) (lf 140754468700348)) (node (node (lf 7449468967) (lf 14630469684) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 135805324288167) (lf 141303956119745)))) (node (node (node (node (lf 73733) (lf 3178765) (lf 73733) (lf 73733)) (node (lf 91880723694654925561987088) (lf 105565599039546) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15906480331) (lf 66527500509225)) (node (node (lf 116558232961156) (lf 3490121) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559987) (lf 139654620758136) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237781) (lf 62129856929895)) (node (node (lf 12013838499) (lf 3383707) (lf 12013838499) (lf 12013838499)) (lf 140200551833759) (lf 53332555767837) (lf 2023651)) (node (node (lf 58827831894059) (lf 1491089) (lf 58827831894059) (lf 58827831894059)) (lf 56630151012419) (lf 141302345490593) (lf 1153061708850118878))) (node (node (node (lf 368657) (lf 3522841) (lf 368657) (lf 368657)) (node (lf 12282388643) (lf 128655746220096) (lf 12282388643) (lf 12282388643)) (lf 7449862223) (lf 136905372803273)) (node (node (lf 120407060603027) (lf 3440987) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 794713) (lf 140203907735787)) (node (node (lf 56628003282983) (lf 1490949) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421881) (lf 139103322218701) (lf 17114783975)) (node (node (lf 1053944578930204834) (lf 15704662122) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 99135754527527676485861384) (lf 15504007331) (lf 70926889590897))) (node (node (node (lf 647185) (lf 3375405) (lf 647185) (lf 647185)) (node (lf 1107989974287311026) (lf 126458065109076) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 106115557187741) (lf 136354476007636) (lf 9372026984762366017710)) (node (node (lf 8486322021408760414342) (lf 15704342533) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602263833815416992) (lf 8523604059) (lf 1121531562716496056)) (node (node (lf 12685025453) (lf 123156577386536) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 129757942939812) (lf 141304358969537))) (node (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (lf 8855446076609772716176) (lf 132507057873101)) (node (node (lf 999903581619609754) (lf 3506545) (lf 999903581619609754) (lf 999903581619609754)) (lf 1432213955031851054) (lf 122610245066907) (lf 132507192107217)) (node (node (lf 101716705222823) (lf 12886007872) (lf 101716705222823) (lf 101716705222823)) (lf 46734143692867) (lf 70925010313297) (lf 69826438225983)) (node (node (lf 16040468655) (lf 16107044916) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 9076870068535266394310) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 12886392896) (lf 16040452263) (lf 16040452263)) (lf 5436448843) (lf 9076870067985174806694)) (node (node (lf 1712273) (lf 3473729) (lf 1712273) (lf 1712273)) (node (lf 136351858475176) (lf 136354877866086) (lf 136351858475176) (lf 136351858475176)) (lf 14698569875) (lf 139104127639757)) (node (node (lf 6510092321) (lf 3424633) (lf 6510092321) (lf 6510092321)) (lf 106115691372719) (lf 999920078253801626) (lf 141303419347177)) (node (node (lf 128104984289445) (lf 15436144742) (lf 128104984289445) (lf 128104984289445)) (lf 14295802051) (lf 106390194929471084095471648) (lf 14093889002892771967038))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 132504104607919) (lf 126456320278586) (lf 132504104607919) (lf 132504104607919)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 729121) (lf 3178833) (lf 729121) (lf 729121)) (lf 103916399583387) (lf 972894631594852500) (lf 62129856897071)) (node (node (lf 12013887651) (lf 3539327) (lf 12013887651) (lf 12013887651)) (lf 9371810785588483047582) (lf 123709890977997) (lf 1728691)) (node (node (lf 129204361732267) (lf 13422362641) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 8302034753247350751392) (lf 2105473))) (node (node (node (lf 1286289) (lf 3162407) (lf 1286289) (lf 1286289)) (node (lf 33538661720085) (lf 116561655005256) (lf 33538661720085) (lf 33538661720085)) (lf 16040730831) (lf 61030211084363)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 66526963769429) (lf 132507192058031)) (node (node (lf 100616656707747) (lf 12885991488) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744825) (lf 8265136760400524181660) (lf 13872528070709319761976)) (node (node (lf 4094042157) (lf 16912449553) (lf 4094042157) (lf 4094042157)) (lf 119311039013061) (lf 15638225061) (lf 70926889394241))) (node (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 35737953542185) (lf 139652204838996) (lf 35737953542185) (lf 35737953542185)) (lf 114912858317001) (lf 1062978719843958954)) (node (node (lf 14832378013) (lf 3441003) (lf 14832378013) (lf 14832378013)) (lf 139101174472861) (lf 52232909840411) (lf 1974385)) (node (node (lf 57727649128485) (lf 16644087928) (lf 57727649128485) (lf 57727649128485)) (lf 13356277955) (lf 123710025195679) (lf 14020102025498287898684)) (node (node (lf 8707709976289488486564) (lf 138549740404776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113813212455107) (lf 1612345848116068390) (lf 141304224751841)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 15033876576) (lf 35737416622121) (lf 35737416622121)) (lf 6241787981) (lf 62129454243881)) (node (node (lf 14161240211) (lf 3178821) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 136355146301546) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237843) (lf 16175177901)) (node (node (lf 864779649745649808) (lf 3539321) (lf 864779649745649808) (lf 864779649745649808)) (lf 140200686117023) (lf 53332555817045) (lf 141303419314353)) (node (node (lf 6789194545579406164104) (lf 16912539772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14295867589) (lf 141302345490653) (lf 141304358953151))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 138550948364346) (lf 132504104607913) (lf 132504104607913)) (lf 5436465223) (lf 128108608430249)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (lf 102816351084699) (lf 1777753) (lf 61030076833871)) (node (node (lf 29140078370853) (lf 1187845) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 139103053766869) (lf 991285)) (node (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 1035941177416278150) (lf 9445746396616225063072) (lf 70927023841345))) (node (node (node (lf 1417349) (lf 3375401) (lf 1417349) (lf 1417349)) (node (lf 105015777091763) (lf 128656283091016) (lf 105015777091763) (lf 105015777091763)) (lf 14966972615) (lf 1630363545496281130)) (node (node (lf 1286173) (lf 3473761) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 8120967257) (lf 131407411994831)) (node (node (lf 127005875314855) (lf 14228168788) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171361) (lf 1826911) (lf 141303956185305)) (node (node (lf 7315365933) (lf 11274715176) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769540) (lf 15906709669) (lf 70926084087873))) (node (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (node (lf 66524279119913) (lf 131956025983066) (lf 66524279119913) (lf 66524279119913)) (lf 132505178579145) (lf 62129722712141)) (node (node (lf 8117414157133615939732) (lf 3342701) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135012671898615964) (lf 122610379350227) (lf 111225898279995991999184944)) (node (node (lf 89464347826474012186542088) (lf 17046741118) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 140202699612319) (lf 139104127525053)) (node (node (lf 3154468903) (lf 12885426228) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 135805726957799) (lf 141304224555201)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 62125695672361) (lf 16644489336) (lf 62125695672361) (lf 62125695672361)) (lf 14027432139) (lf 66528037642313)) (node (node (lf 5704687637) (lf 3408201) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371881811994) (lf 138554572243056) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 121510330785941) (lf 16980484269)) (node (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (lf 140200551866543) (lf 68725718605909) (lf 9445818464107209818288)) (node (node (lf 8560118009301034107016) (lf 426001) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5302198343) (lf 123710025179297) (lf 140204310388927))) (node (node (node (lf 756683911430455428) (lf 3424537) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855301943827497287824) (lf 119859653066816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449731147) (lf 16712016073)) (node (node (lf 102815008792731) (lf 3539287) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 729173) (lf 69826438291535)) (node (node (lf 774711505958748292) (lf 11275378728) (lf 774711505958748292) (lf 774711505958748292)) (lf 96718788228421268288241696) (lf 123709890928845) (lf 17114800375)) (node (node (lf 837765199746654370) (lf 15435874321) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527527676485877828) (lf 1859747) (lf 70927023743073))) (node (node (node (lf 1679533) (lf 3506473) (lf 1679533) (lf 1679533)) (node (lf 135802505322663) (lf 139651399532616) (lf 135802505322663) (lf 135802505322663)) (lf 1712209) (lf 131407546245291)) (node (node (lf 6241394717) (lf 3359079) (lf 6241394717) (lf 6241394717)) (lf 95507501207548606221221916) (lf 136903762026697) (lf 140203773452495)) (node (node (lf 127005875364007) (lf 15033475168) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545760) (lf 8523620447) (lf 1153058410315186392)) (node (node (lf 12684992683) (lf 109962437656616) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 129757943185572) (lf 141304359002305))) (node (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 8120705081) (lf 126458870415456) (lf 8120705081) (lf 8120705081)) (lf 8855378520966094717072) (lf 13429788193594314162220)) (node (node (lf 12819095707) (lf 3441009) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 121510733439131) (lf 111225898279994892218925104)) (node (node (lf 101716168335525) (lf 1105972) (lf 101716168335525) (lf 101716168335525)) (lf 15235375299) (lf 1144037465621381278) (lf 139104060407996)) (node (node (lf 11879702699) (lf 15033172020) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 128108608413863) (lf 141303419248833)))) (node (node (node (node (lf 172037) (lf 3195149) (lf 172037) (lf 172037)) (node (lf 106114751783085) (lf 109963645616186) (lf 106114751783085) (lf 106114751783085)) (lf 14027432133) (lf 16175145191)) (node (node (lf 116558702747780) (lf 3539273) (lf 116558702747780) (lf 116558702747780)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 15235063971) (lf 3408255) (lf 15235063971) (lf 15235063971)) (lf 7084410014100092207262) (lf 68725987057741) (lf 2023635)) (node (node (lf 58827831861283) (lf 12482723857) (lf 58827831861283) (lf 58827831861283)) (lf 6912794691) (lf 123709890961617) (lf 1153061708850118846))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 12282388627) (lf 131954281152576) (lf 12282388627) (lf 12282388627)) (lf 100949364644900102929465414) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3490139) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 8120901705) (lf 132507192090831)) (node (node (lf 56628003266595) (lf 1491077) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421857) (lf 139103322218653) (lf 17114783927)) (node (node (lf 1053944579064422562) (lf 16107044881) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614661) (lf 15772442819) (lf 70926889590881))) (node (node (node (lf 647215) (lf 3391789) (lf 647215) (lf 647215)) (node (lf 1107986675685277862) (lf 128657088397396) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 62127843418185) (lf 129207851638955)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (lf 139101174472891) (lf 136354476007624) (lf 8855513644349823500462)) (node (node (lf 8486322024707362447494) (lf 15704563818) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1597507) (lf 69825364451407) (lf 1153058409375531192)) (node (node (lf 15906250925) (lf 126455112319016) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 1892455) (lf 141304358904033))) (node (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 136901614297257) (lf 138553498501216) (lf 136901614297257) (lf 136901614297257)) (lf 14698586323) (lf 132507057873069)) (node (node (lf 1318945) (lf 3539313) (lf 1318945) (lf 1318945)) (lf 106115691405495) (lf 122610245001371) (lf 141303419363561)) (node (node (lf 128104984289447) (lf 13422878792) (lf 128104984289447) (lf 128104984289447)) (lf 11953868503918561476612) (lf 53332555735073) (lf 1720445434923434078)) (node (node (lf 11745452199) (lf 16643981364) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 9076870068535266394278) (lf 9482770504547611443392))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 13423263816) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 1908841)) (node (node (lf 10403094675) (lf 3506497) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261800) (lf 138553901154406) (lf 136352328261800) (lf 136352328261800)) (lf 981901281160872082) (lf 139104127639725)) (node (node (lf 10625756967207516209168) (lf 3449251) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 106115691372703) (lf 990912328639266970) (lf 141303419347153)) (node (node (lf 101716168319113) (lf 15704580202) (lf 101716168319113) (lf 101716168319113)) (lf 117111747322053) (lf 106390194929471083827036192) (lf 1720444884026638398))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 106114751766697) (lf 128655343566906) (lf 106114751766697) (lf 106114751766697)) (lf 15906611405) (lf 132506789404841)) (node (node (lf 3825475593) (lf 3391829) (lf 3825475593) (lf 3825475593)) (lf 105015911276715) (lf 990909030104334484) (lf 69826572574799)) (node (node (lf 15235113123) (lf 1105925) (lf 15235113123) (lf 15235113123)) (lf 9371806279240076607646) (lf 139103322218715) (lf 135255098540210)) (node (node (lf 102815948431523) (lf 13422960712) (lf 102815948431523) (lf 102815948431523)) (lf 127007486173379) (lf 9445746397716005191840) (lf 70927023841401))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (node (lf 4094074917) (lf 119860189937736) (lf 4094074917) (lf 4094074917)) (lf 13893198023) (lf 59930564976683)) (node (node (lf 837756402579759250) (lf 3375457) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 66526426865737) (lf 140203907735759)) (node (node (lf 127004935774371) (lf 13422362629) (lf 127004935774371) (lf 127004935774371)) (lf 106115691323553) (lf 9298167940976811344028) (lf 141303956300009)) (node (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 15906660549) (lf 70926621089889))) (node (node (node (lf 1302663) (lf 3391797) (lf 1302663) (lf 1302663)) (node (lf 4362543157) (lf 123159932829786) (lf 4362543157) (lf 4362543157)) (lf 123709085573321) (lf 1071985919098699946)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (lf 864795044787617948) (lf 1558297154291458122) (lf 70926084186193)) (node (node (lf 89462576903014139050622984) (lf 16912449541) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 140202833862863) (lf 141304224653533)) (node (node (lf 1433647) (lf 139649252048936) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 13208364209916567142438) (lf 141304224751809)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 62125695688745) (lf 15436529766) (lf 62125695688745) (lf 62125695688745)) (lf 7315529805) (lf 66527500755017)) (node (node (lf 945853788618653843) (lf 3227973) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 33539064422427) (lf 138554169589866) (lf 33539064422427) (lf 33539064422427)) (lf 119311307530437) (lf 139104396091597)) (node (node (lf 1008894837821505680) (lf 3187075) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309487) (lf 53332555817037) (lf 9445818464107210014928)) (node (node (lf 8560081976655523119240) (lf 17046757502) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7822338331541218279556) (lf 123710025212065) (lf 141304358887647))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 7084346957107568115856) (lf 139650460008506) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6376005711) (lf 16712081641)) (node (node (lf 155035032059931) (lf 3424599) (lf 155035032059931) (lf 155035032059931)) (lf 855787295844221098) (lf 6510288981) (lf 61030076833839)) (node (node (lf 11342749859) (lf 1089553) (lf 11342749859) (lf 11342749859)) (lf 35738221944865) (lf 121510733455517) (lf 1024085)) (node (node (lf 129204361715875) (lf 14630920282) (lf 129204361715875) (lf 129204361715875)) (lf 1035941177349128326) (lf 1892579) (lf 70927023808625))) (node (node (node (lf 1679493) (lf 3408169) (lf 1679493) (lf 1679493)) (node (lf 101717107957927) (lf 131954818023496) (lf 101717107957927) (lf 101717107957927)) (lf 16040714439) (lf 13355938164705535279146)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (lf 68723839311925) (lf 8120901705) (lf 131407411994799)) (node (node (lf 100617059360931) (lf 14630469637) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728441) (lf 6510338139) (lf 141303956185273)) (node (node (lf 90673421238059478307651620) (lf 12215189544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7969930299079227113608) (lf 15637979301) (lf 141304359002361))) (node (node (node (lf 1695903) (lf 3391803) (lf 1695903) (lf 1695903)) (node (lf 8120639541) (lf 136354072559706) (lf 8120639541) (lf 8120639541)) (lf 132506252353741) (lf 62129722712109)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 122610379350219) (lf 111225344864161882050265136)) (node (node (lf 89464347826477860678582280) (lf 1105937) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161600707) (lf 1144037465621479630) (lf 140754468831452)) (node (node (lf 4228243499) (lf 13422362676) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 131407277777095) (lf 141303956250849)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 62126769446957) (lf 16912924796) (lf 62126769446957) (lf 62126769446957)) (lf 13758980293) (lf 66528037642281)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414163272302936090) (lf 139654083887216) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 117112149942421) (lf 9298240007368015970476)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 53332555767885) (lf 9445818464106941382832)) (node (node (lf 1400875) (lf 1187892) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 141302345490641) (lf 140204310257855))) (node (node (node (lf 900799099506311300) (lf 3473689) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8855301943827363070096) (lf 123158187999296) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6375989319) (lf 16712016041)) (node (node (lf 120407194837147) (lf 3359067) (lf 120407194837147) (lf 120407194837147)) (lf 855786745484361882) (lf 6510288969) (lf 69826438291503)) (node (node (lf 1368103) (lf 425989) (lf 1368103) (lf 1368103)) (lf 96718788228421268019740704) (lf 139103322218709) (lf 16712130791)) (node (node (lf 1053937981860438178) (lf 15436226662) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527523827993837576) (lf 15772475619) (lf 70927023743041))) (node (node (node (lf 918828892453732484) (lf 3522857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 855785096552530086) (lf 119860995244116) (lf 855785096552530086) (lf 855785096552530086)) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 85837127663781805736280084) (lf 3408231) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714816837451367415836) (lf 136904298930377) (lf 140203773452463)) (node (node (lf 6715398561535624495238) (lf 15435874309) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595480224) (lf 69825498701903) (lf 1153058410315186360)) (node (node (lf 15906218155) (lf 116559507521576) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443753096) (lf 127558517031076) (lf 141304358969585))) (node (node (node (lf 139273) (lf 3277117) (lf 139273) (lf 139273)) (node (lf 8120639529) (lf 128657893703776) (lf 8120639529) (lf 8120639529)) (lf 8855446076609906966672) (lf 16175177963)) (node (node (lf 14966579355) (lf 3457393) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 121510733373595) (lf 132507192107241)) (node (node (lf 92919941079177) (lf 1491079) (lf 92919941079177) (lf 92919941079177)) (lf 8338874188302428700867) (lf 1144036915530023070) (lf 1153060608667254972)) (node (node (lf 11879702695) (lf 15435874356) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 131407143526599) (lf 9482770506747171700960)))) (node (node (node (node (lf 303109) (lf 3244301) (lf 303109) (lf 303109)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 14832771277) (lf 16712016103)) (node (node (lf 270357) (lf 3162443) (lf 270357) (lf 270357)) (lf 105016045559963) (lf 121510330671253) (lf 62129856929871)) (node (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751548590) (lf 68725987057693) (lf 2023603)) (node (node (lf 10994520702001000833058) (lf 12483436602) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6912860231) (lf 141302345441489) (lf 1153061708849987774))) (node (node (node (lf 237573) (lf 3277083) (lf 237573) (lf 237573)) (node (lf 12550824099) (lf 136352327729216) (lf 12550824099) (lf 12550824099)) (lf 14027448523) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 3539291) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 729161) (lf 132507192090799)) (node (node (lf 1324083581899038754) (lf 12482723845) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197744829) (lf 139103053717709) (lf 16577781943)) (node (node (lf 1417261) (lf 16107315312) (lf 1417261) (lf 1417261)) (lf 119310502125765) (lf 15772442787) (lf 70926889590849))) (node (node (node (lf 148439304618000) (lf 3522861) (lf 148439304618000) (lf 148439304618000)) (node (lf 1107989974287311014) (lf 131955623329876) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 62128917192781) (lf 1071986469458690250)) (node (node (lf 14832345243) (lf 3539303) (lf 14832345243) (lf 14832345243)) (lf 139100906021037) (lf 1794139) (lf 9372026984762365821102)) (node (node (lf 8486322024707295297670) (lf 16107044869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4765294659) (lf 8523604047) (lf 2072701)) (node (node (lf 12684992677) (lf 128654135607336) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 61029808136231) (lf 141304358904001))) (node (node (node (lf 1187977) (lf 3375425) (lf 1187977) (lf 1187977)) (node (lf 136902151184553) (lf 139653010145376) (lf 136902151184553) (lf 136902151184553)) (lf 14295916739) (lf 16980484331)) (node (node (lf 4362346525) (lf 3252619) (lf 4362346525) (lf 4362346525)) (lf 106115691405487) (lf 120410684874907) (lf 132507192074449)) (node (node (lf 128105521160359) (lf 14228185172) (lf 128105521160359) (lf 128105521160359)) (lf 117111478853827) (lf 106390194929471084095537232) (lf 1720445434923434046)) (node (node (lf 12819226795) (lf 16912449588) (lf 12819226795) (lf 12819226795)) (lf 1053962173263995074) (lf 8781695141208057757862) (lf 9482761497348356702400))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b44ab484387ee1422415c8430042006c3158abb07220e8c1db8946901724b400c82b9058a0aec4b389430fce1d643ab87710ee60d6c31f8427044e015c29e854109b107b601f892b003e0074000824b10ca206443688ab052607b409f88471092201c405883d105602c458c805e9677148c2814b3984fe08b40c94b378d121c6259ac2e300ad2cbe3d786a30e8a1dfc596c901065f246c48c432d920a017648388f4808304dc05280a302c201041968607127601744b1832f085604dc49b873901fa02ac496803f1256007c00e8019165a24fc0578239107a0974130880704f60bbc1898829128625ac02f810503e6254c59789191032219412582b9059e259c3f28af38ee60ad43b8853d084e2bca597c7870efe15342ad87a50f6e1eb44a7895f12ce149c23485a8965b24dc07e8b1710ca20644368b2f1286041415d8b2d12a52cbe49b873904f6097c177875705261f9c1628966865f24dc39c80fd16720cbc4a1893f020a0aec58b895310ca20644368b2d852624dc39c82f312d61f643aa816389a61ccc4a5405d9276058c303813701fa24b449386170c22186c4af8957128e1cfc2d786010bfa0e8c1d286990d821b14197807312d624fc02e810703e2210c1308307128604143d989530efe11c448c881910fe0ccc160872b12ce252c3f48537164313442d64843924e006411e823b002d041e495800100be050441588ff1091017630889570c2e257c49d873f0c0e04dc2d785fd0d8225ac30d89470c020e94197893f125a249c362807301fa02ac01f892b000201742af8141108a211c4018807108620f405884df16420bbc17980fb020e15e42b74b258fce0cc613d8756865b01040b08137014603f401f892b003e007400d893b10b2258c39c8937065a05c4426884f1032203c48c8867162e24fc0578239065e20f412e82610856201c13d82ef062620a44a1896b00be07cc12583310efd2c5e49b8739125a007c00e824b05720aec162894312ce09ec59c87e70eae01c41ad862f0ee21a54118432d826e24ec59281e9126e00fc495832d00be20a4403883d015e2cb459a8b16964b1ce4597432d8e7210ac197832d127d0cbe11c8b3704c10cb62158b3912860cbc1968b1712362c9259cc739125a249c13d825f060e0c140394b37925a249c188830f00e52cd640c886d05252cce3ea876e966309ec3ac4b2f85de0cb412f827b12852cb610580fd05720cbc162894312ce09ec3f3835a964b082c07e886d12320a4c15c832f128609ec592835a96570e2c1eb4b29907e2152593c61f0ea92c963d287db0fe225ac4af86a70efd2c3e1db883f902a226a0cfc67f0ee101060f68041161e24ec0cf86070c1a184c308895f128e258c39c89370e661cc44a5896709aa1f8c3aa428f89aa1d520cfc19f051e028c41f4b0f808207b40cf828f026e0294051803f1256007c00e800112ae24ec0a0873f108e2124403880b107a20ac058805f0ab220fc30389370496219440c88ab161d2c86303861712be16bc2fe86010d321b041c8896b09561e1c58ac8af120e247a41fc01f003a006c0b8884f101e219c58a404183da067c1478927125a00640b08035014a028c01f8021003e007400d8163008202c449d883f162e2064455885912c61ce449b824b0e661cc4433894b12ce203c44a8b211647251c1cc83b696430e2c26a863507a61d541c887e50956153c4a94b1f8d561dfa58ec5370d122c6e3f4876e963315641cf84aa962f007c00e8865162b092c49b483f927607b409b892b003e0074000895702821cfc424880b1056017c2ac885912c624dc125886510ce206440788ab112a20fc3148b0e962719a43254b0f89560e44586c5af0c0121663968936907f06844a3480d8d821c5a0d0c02100362c3a020c16303da01044958001107a20fc403880d1052211c42c805f03422c3449b4b118fde1d52586c0a3003e00741258865103223545864b0f876e10b41dd4b0d800205041cf86ad0bc1067e020803f000202bc0cf883f11de2162585c91b11a92c2607585490832109c3324aef88322bba583c5d70baa10943468056960b175c2ea8425071d2be62278af896071b5c2278072960306cc3334aff828e18ac3004afd8e6e1c9a57dc7a70efd238648d88e095f3081c0394af78e6a1f5c3cd4af588362bce0eb805695e31a6c53a4aef88361dba576c7250546140a575c5b50e4d2ba636387d10f352b9e47c88da900b20140014ae581d60ac2571c2b101f2140a570c0c50a052b7e3b887890e4d195632a878f0ee12b7639d85b70e4d2b6e2ec85d30c6e04d256cc53100ad2b5e1708abe95ab08fc120801695a7198433381e30836015a568c7350f9e1e7a567c829159b010c40ec80710392b2e34d85e29003200c4008002959316f41fb8664958f000c0218801121e206a562c7cf0f392b0e40c8399158323542f04abf8d0e1a1402b4abd87ea15ac2804abb8e461c7c55943a187420fc41bb480580be20144888828957320a402f4ab786d60d9c32f4ab5828e1802559c14d0c012ac62608744955f281450982750e8a181c30486150e56174c52d838b14952ab64fb860913f52aae1348a04955312b455184a107162a9e25c84bd14912a96502826913d12a8e55184b309722962551ca61095e29ea550c0c7000a015a54fc025010e036c063806100ad) (q (ReplayFast.packedGroup 6 0x10c2000c93b0e7200041318107126e09ac499820d8c6e1d5a0f9c7390eb10686162829482c711842c34107926e099c0f98942803b235448d88928003006c00e8b831276000419581070342250c13d820d015224dc407816312a5203e13d87390eae181c07e80b1127e008400d87331296135431786370c3e251c4af895708c20e641dd8893112a206440788d510ce179409b8b16841b1ce4010801b106e204c44c89370eae1ccc303894b09aa134c317894716de254a0d0c1a1020a254c269894b0e6624da0d0c021003a006c05488311066206440788b7114e24dc5bc88110572259c3b9850b0916252c269852d12a6253c2a784e8820f24ec39c8107034204144a980fd0e7224dc010801f003a006c3ac8755170209f43038947126608340b8884f10aa203c40a8867114e226c12583bb059e11544b385ad0a1614dc245894a841b0864317895e820f24ec39c810703432cc44a1410780360074054883710262264429893b0e72008400f87590eaa2e0413e8607128e24cc0d083b702da05c41068399020d0cae1958b5512a520461678b78865724ec195875115e624ac00d801d015220d440888831062206448c8739161e096c49b823916f20aec49f4b0f8f4a0bbc19a891112d61f3c1898967058224fa195c32b15e70414495c9430fce2d2a42cc7230cc10cae00d801d015220dc4098853106a20444658831103224643d2893b0e720cac4a187db0fe209ec4b5895f0eb602c42aa893f0f02161c3be8b3d05ee1184351810715e6251a195c01b003a02a441b881310a620d440888cb1062206448c87a512761ce400f893716f20b3c15d8967127e1f8c3e7823912be25ac2aa87810b0e1df417782f506561164351825b020e2d7242bc0c5056d21463458056907b205c42b428d920e2142000c001105507ae1c585d2807f1a3c5b6400180022e0c49d8739007e0bbc49b81eb128609ec058825f127e07cc146875716f209ac41e89331032235442c41f38fce2d9a0f5c2ef0156099c5bc82b9051a24fc11c82b0807f24ec39c8001170600fc13181f312d624ac0f58943061220f412f8819126e2354135875710b224ca496cb0f11b924ae01f87db03d6250a0f9c00112762e0c01f82630e7207cc0f58943107a206446a893704d624cc3ab8b410c0e18fc31e8957128e257c1cc86a30bc121663038137029a18fc4ab89470732179241ec2630e72224c49b826b12661d5c303802100362d0431f8b2312ad07ce01f82630e721e940f989430fe61f9c3f8895312ce257c2aa87811232206446385870b06118428c8947129620a626a88078c6a1d6a0f9c03f03d7099c49b4167873212aa01fc739003e007400d80a9106220d441b88191022204c48c888310a6216449b8b79057200fc4b58b87128609ec184835304be082c09b8b5b0ead00fe00d801d015220dc40988531062206448c88351022220c42c89370e7224b44a1827b007e1d5c3ac87331296134c31789530f6a257a058c2fd16ad00fe39c803f1256007c00d878103d61dfc2af855b0d3202c441e88071052017c0f986b70d521acc0b3895712be256c49986250b6e2e260a685fc970f02ac15c8b85127e0aec49b4b8584720c4c158492d8036007405488311032246441a8811110621640558b850f5a1ee44b38953125a24fc49b82bb16f124b611c892d05722de449b4b8583d60cda42cc7a510b2250c3f987db12a625ac488c5550f0121663d28335066e07ac4b587cf1222259a0f5c03f12561e043bf855f0ab607ac42c4b83927612b426084bb097e258c4a9894716aa2e0639c86350ea92dfe36a879a96fb1df45bdc32f118d2de600f801d003602a41258b7110652dde101807296eb20444654b738c4a1d52218c4310ef92bce00f801b0c0e18fc5794b71922a219a5b7c3bb08c2257a5b6c69100ad20e6468883896d718ec3aa45e98d5617a25b4c81112092d46482890711052446167893690b3017c0588829014b244441e4001814602940008b5110b12d8611c82dd056121664a1893b16c2254c42c8963169609ec39c8021003e006c3f387570eb2181c49b87331296135431b862f128e24cc4af846102da2ca41dd4b678e62259a5adc17d16b52d961fb850696c72cb43c04b61928624ec42c89630e7209ec3f9893702c61d625afc6a70ef92d7613e8b5b82ce24ca5acc27d16af08e412d4b558fca2d2e5a5896695e705b4499492d925a00645794b5392122b9c2f14b51820a254c49d80fd125a21644b18739126e1cc4399896712961f9426985370eaa169c2d686350c5e110c23a8b4f8d261dba5a6c38d00ad2d2e39889369693204c4294b4787ea14225a2c53f0a822d0e34a8056968318ac59fc27f0ead2cf63d287f10efa1a9c4af4b3b8d821e72489c53f0edd21b648a891290931fcc3aa4847865e21920f6c7b1008315443c04001808200040f6480b88fa2cea000c93b126604dc01f800105de07c409f8847100e20f4057880b04be09f4415c85912c5202e177871f0e7a095c4b5827905e6250a0f6c0a3014a01044158607127624cc09b80fd003e007442c896304fa1ce412f825d126e1c8c11c8757127e1e94405824b03da21944ab88190bfa246434c87910efe25aa415c93b126604dc07e801f003a21644b1827d0e72097412f893704720bbc49f880b0496219c40788951056) (ReplayFast.packedGroup 6 0x301c39d88ab185a268a455c48d010202146038c3d136612e403a89bf0f8e30c44db89af0a1630fc2e98621115530fe2468049008a02040428c07187a15144d984b900ea26fc3e389af0a160e2c455c9a7101a02040428c3d1366153c45582750e8930c603a848d180e02140408063008a019402485dd0dc230c42a28c3d8fa616aa618c06500ea018c2ee86dd137e26bc2858537136612e461889a70a9e0e6461dcbf9181612aa618c04712620e2c2e985d90c7204d4450c0650092005408c83f90cc901d634c848d135e301c0428081008a012428586891862190c35d86b90b62272c4db882f138622844d9854500ea13244d388d98c6207aa450c7e90b5520be344808501061f8c1f1c62f0e3101d62a8808300fe01d43d8877d123e247448c8907122a246c46c89051172231c2bf8c3b0e8a098c2f185e109ce04dc2168363080a0f8c450887d105e017c09d89930c66064a61dc6070c1e174c1c589a698631a2434c89af010a020c02280490a1630c42d7861d0d82174c38c89cb0f4a1f8c3f587e91386268c4d985450aa20e2c3be89a71232132461cc91b118e2faa618c689010a020c03180650dc61f4438c862f185330944e148db85e61dfa246c8db138612345f9c4d317a92fc6351839917df20ac3be4bbd8022005424348db91b612325c8c6230ba52e3e30e85d291b71ca439589c70a6e26aa246c9af008a01242a2848d0a9122ae4828901120e246c46588ab17f212ac4df83990fa230a44db88cf8e761e6a246c9b3091a12b4603850b184a270c26a89a70a9e2e3c45788cf0fc6272c2568085010626dc1cc84ab116222cc47c88d111b6248c5c88bf30e2a19e45de89ba97231f8c4e580850106020403180650d321b8c3be87870cf21ee4177871913462cde3a98358919f1f8c04280830c4a2cda457c9cb0a9e018c023893112e226fc58784610afe232c46488cf120e245446888af1172248c25584e70efa2f1c4cd839907b21a644dd8739136e16dc5f887270cce2b545f74b8f89aa269c25687cf0e6a1e6c3cf8699185226fc5c78b91186226dc61bc399186b12ac4588c3391f2236c2f04c318e6a1f3c617c61f0ead2e465c88c0f13452e4613184d5134e118417784ad020a1f342c088cf133623441898887133e2e444cb4b8f89aa269c3038619171e1d5a614c699010a020c36089b7073212ac45888f911b630a42f04c2d983e266a615c689176130a63038b36984f186c3a24c258e5a265a611cb7b0b053086344871496eb04143e5858316ea1d12406c6070c1e18544db880d137d307e3ea88a6983b23444674c1b802603145d94c198e4a0fdc56482ad0a11305e1c28c158ba617bc1bb4c138472266a603c997180e1cc44e34c119816160a607c99b0fb6020c040830904f60d62606c729138d302e00f88c698131ca44e14c0797aa0194030852d0a6e15c2602c6eb18072464600c91b11e12ffe370865e97fb21b44644bfb8d3617825fcc7c708c213242bf4bf7815613a240ac815119d2fd617786ed0d321e725f9c08501061c5c3b3871297e3018c02380150b7a199c393823903692fbe11d81b497db187c3704beb820a160a5f4c4c317cf11842bf4be5923e2f8e48388d897c31a8c34e89b713762f7e2db865e97bb1cbc4e34815974a205447d4bdb8c6a13625bacb7512092f6639c899a97af08640b74bd5932e1ccc4d54bd384f6268a5e8c733132d2f3e10c86ec979b1a642f04bcb810601fc5e4c27d16ad2f1e34e877c978b12140634bc38a5a14025e0c27d04b9209e15c87749007200c413805e977f1c9c39e899a977b181c3128bad136d2eee0a986049773054c3004bb78a4e1dca5dac10502c52ece1fd850880830bcc0204bb18fa21dc25d7c7d10edd22264928335102f205c4444bad87322eae35585e0971f2e3c4c94ba98d3a2e1a5d3c4610dd52e963e684610de92e8e35585e29743142c1bc84a6973f1cdc31287e30ead2e763e7876e80bb017441a4b9b82062b3e567805e97330e6423085e3172f00741da4b9591e22b0648d8ac0972704142c34b9185760cd25c7c27d13352e3609b85e297170c4c1304b878aaa1df2406c08501061f44406481b9036010a5c0cb810f392e0e4e5869d137d2e06184899a96f315342a88501135d2b0e561890096df1c9c1b98b3109e61dba5b6c199033a13a427380ad07be0f6c563489f8f6e0bcc3c142eb921e227a174c2eb00a20ba25b3c47d0a05244e3f58b5d166a1a3c4894b5d8ee61dc42a0803e96b709e45abc14d03252cd61728b3496ab108420e85d2969f1b140a885fc967b2cf45a5c53b169d2cf65a1876f0ee214f459a4b3195de0fe2591c79b0f3e0c3457c4b1788460e3a44cc89912e627844ea80730c161b544ee4899962e1864309898911322a0a58bc97d149e01cc30686d51495253e49986930d2a253a587c9bf0f6a272a579c607004e00a44a4861312b22b662d785d68d2324cc348868f129f24ac02b894385ca1dca499c76f0ee20b8c495492d84d600cc054492b8a662b62453c3090f3d226e1d285fa91331b54039489591f22262433c1df00ad214e49685e0909f04dc12e48378d762bda419c555122220ae58a84aa9033241c457401f923622aa00dc01f00361834409c21902e10006000882a902304dc2f3480f8c1210c61cc85e0865716c43934107885e))) (q (ReplayFast.packedGroup 6 0x208642d81ce81af210406b405f905a017a021c8250085207e40f80429013208402140039012000a580c5bf1601331e3d58cc6982f16e460b4c158b723052653c02f194d306e2428c1a964700bc59146918fd61a42554c7431551326e3e08c9a99c316c4670480f8d36203a59dc73b16750c7e310831e967f18dc59f4c6584763192658c73f19f12d3e39f8cb0968316ec5a74b038e6e2d021bec02f1605086e03d821a804300841be4aff8b762bfa231c07d08c5333e3f38cce99f7020c67d4c97810a325a58bc029162d307e39e8c1e979718ac5e54479810a11e21d7c02f075d0ea601783a8875700bc1d543ad805e0eb223dc08508f511ce042847288ef021423b4475810a11d204cc0250131026e012809a8463020c118422f810608ba11ac083046908de0418236821b02040864035805600d2088c081022100de0158036821f02040874af9805e2be20aec02d02b9055e0168156871f00a41c7409d804a0272119c0830465056e016815a82bf00b40af4159805a056209ac027026932ee0408cba9907105c6414cfd8c6e1d6a67dc1d1046533e611c8cb099ef0414133833499eb03ac2a58cf380aa0bb2678c3f50a0133be1fa865e99db1c44222871899d70fd42db86cd0cbd33a61fa845291f32dec2c348e791f2239a673c13707221802483c133032921a6483886899cb156c52b48e3922a238a671c7350f393386340865f082e174a66fc0f7056119ee33d867d00ad337633486ec99b706ac1574cd983ae06da66bc3b907760d7c1be4cd582320aba411c043118a208a669c55b0955334639282b091ef144452b486391ee23e4466481d8436010c40e886290b32164157488f91fe223a667c2dd0ee132e665c8a08999b048408f82ae999706dc1574cc9872217ea663cb87198b300c3764cc38a16160a660c6ab0ef932fe0d982ae997b04dc0c94cbb81de03640874cb999761ce465c8a6098031bac46acc0111a932ee13c80b099731cb44f84cb790da23ca65ac3890ba52b4e15b82af01ba2b4a659c67f0cc1214634688509963053412c4caf8efe32b61798a04995711f4296877316ce32a628081e301ba2bbc02b43218a9e27ca18fc5af074a180212fc32100da0c7a12bc25f0e3e095a5c4c73f17112ee62dd873f177130ce619877e994f0ea4220844f0e25329610081b69947150429f80568a7714ec29e805699430d3c19f8258993f014c02a82e6993b03e41914c9b88c21a6c305866b0dd52c165828c998052175a64bc42108e5325609785d496ef00b45bb4c938d92324618a879c991f088c3648716991b009401484a4991718bc2ed4c8983b60b9a643c98b00e53216281850506e60fea641c36707f5320653784d5148d31fe01280e7007d31f60128029094d31ee3d1879b06061ffa63cc31305cd31a63e78c6898ef1cd43eb875498732e1c48ccc39123131d610c86f498a726dc303860b18a6269a639c46118e30e64637c5e111aa246c636c89318d700cc1dc4c698e6a1e6a633c23904c131960a9826098c72f54246c4d50919318603a85270a46316e62d89c69153241c4544c5f8d961e6a62ec2390e4d316662c8bd298b71cbc4d54c5980ea14b45ea4835923e241c41a4c339866248262bc7f116e5225e48388968cbb197415b4c558116031a467c7d10d82233a629c08500fe25c403283d507ae0dfc1d74c5184861c9a627cad51109313623086eb11e2246c48c877c98972db43264b738e6e2dca624c1050669311e082833697cf12dc5f34be18d322f82622cbe50ef9310e5b4874498831a6432f4c3f85de0962610c61f0bf9133e267874480eb01d45e9c9c7120b1cc44cb448d8c6a1232457c5c50e4d01d603a8c28891b021403f8b2a814f02140418c2080eb01d424689af180e0214040882f137e029c4dd8bd9115e181c31a861f0c6e269c4db89930d3624144d98461187e1d643cd89bf0c6a269c23086371326181c4e58b0f0aa21df449088f911ee1bcc4cd821917a530fe3d287cf0fce272c4d185510efa0864618c92116df1bcc56ac8f911ed24163f285aa915f2f6403a80a7137620bc4df848d135e011c02289310092142c3ad87550f4a1f3c3b387e5139626cc2a28551115e124c48285af0bfa17543938175024204d2482c9b7120a2f1a457c7550fca26cc3e7882f010a01fc2e983d70e42269c25b88ae920b247c1bc838b120e269c44b88ab8c16228625b880d873211841da40a7808e24c403280490cfe16c432f83f9002a0d9c56d4075891a301c0318047008a24c44b88065009201d461680a71386203445589050dc21cdc30f85d30baa1d5445087e50a8a0e1424983f90e4e199456a81b4920b011c02280650f9e1cd43b887590f3e0cec173829d05362dbc33248ab80c6019436f86dd0e761f3c593480d80c601943b3867f0dbe1b7439d8b26814f01d461689bf0d3212344d78c07010a020403f8063008a0194024850b115619a43b3867f0b561b7c36e89b30a8a029c40689a70c420f5a406c7c7101a118437588f711f223342a78bf8814f1f1c28583790716269c40684c908c21bac47a88f7120e23e444b8905119a0eec3a280a70b1130b603180650b6216bc36e48ab80ea26fc34c89af186226dc45589cb185a30f639589aa985b1ebc2858537136615443be89191236231c5fc89a70c4207aa455cc31136e) (q (ReplayFast.packedGroup 6 0x116270bc01f1125385639b8739141d384e11e823b124d25fe39b897e90bb21744634e1185e6355e15d8d569c1f0bcc3c04e0d888211da705c4611b3d382626a8dcc9be737cc2804e078cee174a702c5d91c0725bc3324e0192de17526ffc485047a1c9a6fec61d0b5e1a242ea4df58a2637d26fdc4b701ab11845f380d50b0d117622e866d0dd537e611d8df78b7e1c9a6fac0ad09d137ce07b8506881b161c20685829be305543024def81b6021c04c4ded852a37ae42f88809bd319fc3ba4de78cfe17626f2c6a91a85378e13d89e898930bcc624461b8c0e184430d89f71bb627ba6f0c2771399377e20a847298930b046244ddd932e002c007800d117923de28c88f69bb716bc0f54dd98e7228626ebc00d116d375600688fe88b7147422d4dd38c5e0cc26e8c6ab1509115e22b858683e709ec0f94dcf8716176a6e6c38b0941372e1c284a097b72f6c3ac41078aae041a6c8c52d0ede1dcc23e8d911951372639b86049b8f27ec35189f69b8b27e434e89fa9b871dcc3b88695125537062d785d49b7f29e434e8a769b7b16c42ea4dbb823e06d26dccdad157e24ca6dbc23b047a23ba6dac07700f605c2083c1070afd36ce3518a389b6319fc344895d0d3a25826d7ca3b0d3a28f26d6c5331285059637581650de136ae31787569b5316fc0d486609b4f099c4e94da5801e002c0164da38c9a10243284da18b621a0c2ec4d9f80660eea6cec23d011d366e2d7861d0ba936461728b3515de10942838d91094d36661988a1699531dcc3b78ca90a05365e55f8770995714b43b9876f03c611f463e8cab0cfe1a4c02b80dd01ce141c2538d958892320a6c9cd89052936460438cfa9b1f1dc46c6c1df0269362e35c85fa9b13216c492451b94ea1a8c53c45178a36145c5664d878c3e2b626c2c61f1471360e230869d0dd536064da8ace9aff143c22dc45b0afd35f62eb85d303c204d26bdcb5508e5050610c8332822b05c40b78115028135e610c89769ae719fc6b98ca30edd35de518827b140d35d65458461149935ce34a85b10ee2077c0ea85d90cc219941c2844b166135c643888bb1adf2db41494d6d86f204ac56c4d6b8b6219fc3b787710ba6108c6b4c0eb0a89359e26c87549acb055c00a81171609358e2558d6198162f9a6afcd5f14b212c45244d5f895e12dc5224d5d902e24926adc3311431356631785d49aaf0864132833286631ce41984d55889e0ea26a9ca4d1292269c6984d518b5e187c39b85fa9a9f1cfc50a4d4d88fe0e141bb4d4b8b5e174a6a4c44108e5351e1798d45857633da6a1c20f0de50bde17b8ace9a831c8c12d4d3f8c4a1d5a69ec4bb13e934d639b8d349a770bcc69cc2bb1a6f2444492881719ed34d631487549a6701f403c85869a6334ac2a0853f157e34be59a87709a5b04ec09c8804935f26bc007800b001a228a625c4b509762962057c85d11c2312a052c0a5015d34ae3b7877305ca2afa694c23b02b1349e334876e9a4b1cf450a40a5814a2ae2134cd2504e609a44e64d2593a609b44f64d239a4615542ad8a669a4729fc2a78a729a4329ec2888a6e9a3f110c22683d49a3b0b041994ad383662b4a22cc45f08b22b3a68dc277139d346653f851114e5345e079810e9a2b214402b838d0bb1344e1008205025134460a886049a1f06cc33d86609a1b19ec32f4d0b80e21124684c66712f206d2683c06700d615c2682c44d075d340e53b851114d534065098bc7142133fe34d864a99f703dc0634cf980ca01842ba4c99804e32624c7c0090b6226044c74c6b88c231aa2b9c4510dc201b42ba456f8ae601bc2b74c6580d6019c2ba4b878dfa1c1432f4b6188fe16f43934b3d954e29ec2658a50931313044c44b2f8b7217ea578caf114ed2bfe13889ce953f12ec2c1498f88fa16c41c283f7094e197c4bc85070d022a7a4c6c4a501d212824c0cc070a5626024c5c8a30a22243a4c4c4bb14f5261e121802d04ad2616017802d0c09260e2ec896f823225ba4c0c4ef0a5e25e402b497f89aa18a43ad497d940e08ec11e88c492f70fdc1bb49798cbe075c3334977820a09c419c496f83a604d24b4c7ed167925663048b2e92a31eac5c3401792c2005a49ac94d12dd249e4a28926923724f448d491592d22452487c955121d23fe4b288fe91df25b447748d192ba2342462c949118922f649c88bc9173256445c48b7926a22da459c9411165228e4a888a292eb1cfc632497385fa2d824b8c73715fd01ce4988072911724c4445487d925e21f2015c023005521e600c8878925307d467d4035804600d201bc023006d01ce4948072801f003c039400d801a01ca005c00b00e5005e4c4801692df25fc00b492792f6005a48dc977002d24564c68016921f260c00b48ff9316005a477c98f002d23464c38016918b25f400b48bd92ea005a45cc985002d22de4b98016916725e400b48a39302005a445c971002d21f64b7801680d301a400b406780ce005a017c02f002d00b60168016805700ac00b4879924e005a035c06b002d010e43e804280bf231402f480991de2022001c8ff000521d64878878908b243c4224825922a2092437c9151171217e48a886e90bb246c45b41cf9116073a06bc88b01ad216e44588749077222c41d443d91a210f2420c8d1117920b646888b2887b228c21e41cf90be073a412c85d039d) (ReplayFast.packedGroup 6 0x15343cd45538c561d6a22bc55308ad3ad63ac87550c6e0a02759c71b0ea93ac63f8863b0eb93abe0ab86049d5b1ac44014eab83fa06da754c52d1d4f11f425348778aa21e0427482ef01560ac2404c80910ed00960048007000a24d426980249d4b0d0c2d34ea38e3a1e6a16ac80910ee0b52750c56d0a013a7e0fd82309d3b1f545914e9b8a9e2f9a069c33701a60cca74cc7d30f35209e33488269d2b0a840da4e918faa1dc21cac55f07293a362b1879e9d131ca447f4e878a9e39fa6d8c7ed0ee5326648d82f3047222ca63ec1b10cc12bce39588fe80330024003800500322a8647f89398e5a22f2498c0f901ee0aca497c56715d101ce2b4807290231e6c36486c700e5013641f8886804701340118027032206540fb8232803324e4002800700120064027c731122900663928009000e001400c8c7d125d012e1cc8bfa8033006429b8e8680331c7c39180290012001c00280271d123a3448a804f00322bcc3ac4019803225b4002800700123a3448a893112aa12b45508723009620425f4c16718162fa2498c4ad009e00644b68955000a001c0048e8d122a2a84744850b0e3e14b426a88a3129224c464c88b90732059c45688b1103221bc57388cb123e139c1ec8e910f6a25846d887a50ead36c63918009000e00143038c3517561a646d84e918e460024003800517ce1df44b086990d5636c646886790cbd326630f8aa10e3e1c8c0048007000a1d5c2fd87a50fc61a6400b8c8d8efa2dec5f3493180121c8c1d5861f1931013e00c896d000a001c0048e8d122a3a243928723009e24c4646404f8e4600a4013804f15e71d9c2ec494d87a638341eb404f8e46013c498c753193120463918c98809f25544a684af15421c7c39187550097002402780271c3a18d46d8894880333a447448005000e0024746891512621f3c38f87250096013c00c879d08a2204436b80730ada151464684d5075224f44a087570be2095a4a0c71f0e46093c3a986009023001400380091d1a24543e7871f00321e7434c8e891262255455087250096013c45c89410ada151464684d5127a12b44a4816711622b9c1cc871f15e61d5c12b860710212bce4a48399095a0024003800504fa22dc5798c349283002400280071d123a3448a89310f9e1c7c00c879d08a215c4296892f9d0a253200cce89000a001c0048e8d122a24c44aa8aa10f3203e474a8e99117200640398319127900664a2879905de250428587250e4624bc0258009000e006402780050ad6342c451854512ba323426a88bd095a252415d8167103235c274cc0f90e3e1c8c74c8071089a0c7412986049d331c7c391800900e6080c2fe86051d2f18a41d449318f9e1c7c634879f040e24c436a8e9692633a4438f87cf0f3e3a544a28c69040e2554550850b0e4a012c0048007009e001445c89310a8a323426a84ad1292059c40c88cb1cfe25843638e9780e60c6c49e4aa18e3e1c940048007000a15342aa854f12da228c3e78c690f3e081c498831705523a5c039493198d21c7c3e7879f040e1c94498804d0096013c49e831b00e62a8474bc44b0a113a56184893c9d1b3a2428589550e4a012c027875f0a96323426a8e8d12913a4e18187db0f3d3a4611c893c9d1f03d42844e8d895a1c7c39180290012001c00280270bae176430f86370c0e18bc3a68669117222dc00b839900661f0423083b9112a225c46688f517ce1bac2a685550d321e6c4b64e8b8c7e1d6a744c72518fa3a1e4a68009000e0014742c733117936c63038009000e00146d8861f186e22e2741c4490a0d3a0607a831c9cff1f345f34e7d8d061a0402b4e7b803a0ee273cc36f08820eba73bc39d073e2012433c7710ede175407588669ceb0b7c1708ca300ae10943b74e7385de0ac2738c0bd0a0d39be1b283ae9cdb1c7c15882b703aa0bb2735c2b103aa0ada734c2190c2e1bca169c2d301fe0ce2726c5370ede1dcc0f18e4d00ae10842d185ad069a03ce079810c9c9b038c0738e4c9ccf0c4c1574e6593660034005890e9b1716dc6c54e6391aa1bb2730c5b90b76234272fc14d04fa06426e9c7f11ba52d3625184a501d62d3272ec5cd0b9e10a2684c7231a11396e35c85fc9cb3134c0f94e5784f6096a5c7c38d171d395603e8077077626922aec55d0ef9029e03280630dc6029a729c55b14e139463f48772872b1a9c1ca8bee9c9f1fcc0f94e4d8fca14dc25484a30b5a169c38e8443083a1d541e384749c9711f429184a2964f1cdc5934e4986da111c1d44e478a7a1dca722c5a70b5a110c23a4e3384ca38ca721cbe3086139063be8bc70d462a0271fc7f309ae301c31a87550e3632644b4853d128538f622a85aa9c7701f403d86f296871a4c5a14e3981c216b271bc5b10cfe009c01485d8980f301c71b4025804a00a44a685370951301e0408085180e16b271bc081010a16aa71ac19f05ca25a2719c2f3189235743c0426d84da099451f4c4985760502447c4d10a4611f46e6445b84e2312206ac4b701aa116c56740218042223c40f4e31842a1bd2717c61f0ba9311e1388c469c5b04e42f14e018b6e19fc3108e010cc138ae6f784a69bb718846ed4e2987320ed2713c339102e234a712c0ab0a11388e2d786409c4311f429684a29c3f11f42968dcc9c3b17542ec8635071d386e23e8d229c332b54378445980fa)))) (q (q (ReplayFast.packedGroup 6 0x1141848c789cfb085c5674e758a9e26ba002c0051ce92d0e0028b429c9b001473e4d97800a365a698c0051a61219e0028866969b00145a64dc3800a3932654c005195136e60028dc29b4b00146dc4933800a24ca6c8c0051b4935ce0028d909a2b001468a4d2b800a34aa697c0051ae5343e0028d0e95a700145694069800a01a2686c0051a192606002898080cf00140334987800a261a035c00500d500b6002802c805f00140174985800a2612651c0051945214600288508a77001429d467b800a19ea5aec00516b900fe002803e92270014489494f800a253a4b4c00512d12cd60028b348d230014348492b800a24aa57ac00515e92c1e0028b0695b7001456d4057800a015a55fc005157d2b5e0028ad69a0f03ac06f82b2968b02642534783800a2d143c1871f0e4a1c8c016802f00d6222c344867f16861a4c00b88d107f624e447f8e09118a11d469784a30942341c07085cb0a02169430088a3121e12ec45c854f0c1635be34d8c369a5f00145a28725127223fc70488c50f0619fc4688689002e222c5a186950e3e1c8c016802f00d200ac25684d3121e118469784a706f2172c30088b90c160e645cb8bfa9a5f1c8c24e80e70ee61f9c3a8874d0466064c6be4d07800a01ac3c1867f0d260fec4458b43168a1c9403384a301b6039c28387731a0e1f4c2bb4c998ab61df25a2c0050f06222c5a2478395421e0c29b890f0a7e35bc00b888b1a5e249c3e680050f0614dc445853f1a5e249c487806b1ade11dc29688a30a16005c017802b0a9e3bb446284d507aa18fc45b8219020a12ec138858311a6205c19c8c47057232643b887cf11dd34be00287e71a5d3bb600287830a5a228c29b890f0a9e142c6b780170e3e1c8c016802f096e2f9c465881902ce22e430f86008f0735bc00b871f0e461dbc3ba87a51dda249c77888a315421f3c3f288ef121e3b5c64c85510f06248c60e8ef9118a12dc77b4ef98e4a135477984a29def1e945da4ef5882e0fe274ac1d51d293bce07380989de31dbc77887e515413bc600280670eea3bc43b78c650f9e2a82632c00518c93bb6002833f069e0b744c34d6f9ade3bb43b74ef18e4a140c5768eef81ba031a6b7c005111635bc5ae8eed8fc62a826b7c00500d614fc29683f91146222c651850b1dd2243c48989270e4621f443c82b905be0754459866511a23bb447787b90aa20bcc488891d10be21bc6b74eed800a14b44458ca305be090c45e876b1dd2001438f8d07102209343968dab11fd3bae0de81e49dd314dc58d4ee783a606d276bc0051dad3b9607083569dc703940874ee18e5624d276fc219188d3b762db873f0c093b6e2db873b0c093b5e34c86a3130a22e271ac0051c693b562aa857e9da71f4c3b74e358fda38d2768c38907a1397e13c82fd1961396613c82569caf135c3aa4e3789ae34d263ec63d0eb931263f98e58958b16dc3678c7c92db1b2c3ce49658fa21e724b0c55b178d25763138b8892ab0e642a784aa92931cc445e494585de096a49ec4d30fb21d62426c55b0f0120463e8879e80e71f9c3ab40298c56397a013c50108a2197a012c6d10ad61e8a00cc1f904650026143825c800f1e8c37e879e800b0024003800500322a82011c20504c10066011893d0012001c00288bd004e005c76d801904f6009200cc009000e00140138017158a3b6c71b88bd00460064012c9450f9a395a00cc009000e001400b893d0e721e9400c802512aa1ed44b68c1f06121e7412c820508a21b72013cac5127a1ce401187a5005200240038005004e374c645862f128a1a242eb8757122a09f43e287ad12aa25b476a8319063601cc40840238052009c76889651db6008c4b086891915008e0048005000e3b444b28ac511723b6c71b895d127a1ce401480270dca1a6c42685db0cd231243ab87e7128a008c4a488b69893009c014884d0bb619a476d8e3712ba002400280071da2259456288b90d3624f413e827b116e25144a4c60d04323124376484d9da225945628edb1c6e25740048005000e22e434d88bd127a181c31b8635116e2524426827b128a086462486f308c2395e4aa80258e660092426c0071da22594562884d0c6e361c49e873900320972624c007000a00247688965117a0994562884d05de3b6c71b895d11721a6c49e88f111fa0cbc40b8c4911660c4c3bf896c9b0f080c0ac4ac58052009c6c3484d9cae25143728edb1c6e25747688965127a00a4013884d0bb619a47698ac504fa008a562c1370012001400388b90d3624f439c88b702b2086430682050dda23d45f18ba3158a25b2769c93d0e723b5a426cedb1c6e25740048005000e22e472b8ed112ca24f439c80190c6e18d445b8ed3128a2524303893d0e7200641308007000a002445e8265043224f439c8137040a3b74019816f109a2c2c5d1879d12d93b7634d87e50f9e25544b68461174623543794e57927a3b444b287390032395a76dc007000a002476cc04f11793b5e00c82609dab1c6c49e8019000e1e743648ed382b20982767c7df1d9d3b460048007000a24e2767c3090f3907c60f881e90665379e2d88de680e7159c0394ecd8fc62dca765c7ef16e53b2610c8ec788c21bca762c6270bf93b0e0d882b69d83081c1924ebf83620c5415b4ebd859e1eb41994ebb836e0ad219acb5106693ae634e877e9d6f) (q (ReplayFast.packedGroup 6 0x26fc31b89930c3e26dc63789cb0e6a316403f8063008e01940248bcd0bb23dbc34b86dd0f9e1e7463c8772979b181c31789bf0c6e187c4db839900fe17344b78c6d1616012c4dd8bcd0cc131b604089b3096e187c4db83990c0e18bc4df8637132611846364c6f873202044d98461096e1a8c6374f7192de19821b9c37307f13dbe33f8bd29edb1cf411c831304b13dae25b81669e4f004404c46a78d122f4a2abc5570d4e3c9a6c1c6191b053da62a78bea9ecf0e142534f65810217027b0c3a90c012ad61d48ab48877090421d4f598e761c9a0e4c1c9038a05a267cc23906553186090815698a70e146be48098c3e1cdc3ad42d790120b5a609c1b30cc130360a28258980f0c0c3ce4bf38faa1dca5c1c0810aaa26ca4cfc69912a1266e0e381cd0671265e209840f0b111fe667c8500891b19e43b740819ec226ac04089a7181a12344e140819eb2271c60487f9133e3d945f987d913960bcc0408c61010a3d844d584d30b4a15343f789bf17063d644e382c1180e1e0449288171336304c4c98219132e0cca609cf611356134c5ecc27d19f92e0e6068bd913851fe65f987f913961f647b347f9810231840428f61135630344e184d30b4a15345f987ef137e1de43fc8c0700fe0184032857708fa1df448f8c130e4e1cdc4db8c531c851fe65f987f9137630344e187d90fde2e0a3fcc7f917e61fbc7b3c9c3181b3d646064bbf8ab6059a3fccf6113561a647b38f6506521fe44e58c13177d3d9e032804908fa120423f83f91602222a5dfc07f177d1fe64df8bf318c23d844d58f5900fe0214040806100ca1de435187f9136e134c39b85a50aee11f472584a10e4e02241c2843a9ecb2fcc4d18f59138e1fcc6044f638dc21982603cf6113563d644e387a5180e134c6044e7d842239f2694c25b1a52095a453c73d114d3d867ac8bdc9ebf0c9408f82b69ebb120c393499784ce265a570c48515c13d6e30c8813806609c4409443b847e222a217c42f08761baa7accbf30fca30a27abc3f70a013d560da866697e70184031806517e63ce44e14ab38c462aca5facbf5066530f661e89c297e72fcc6034f538e6637727a8c3690e4d2f2e5e5899a9e9f004c04c4f4d865e1e021b8c371075d3d2e0e383329e931f4c3b9407f80fe30a203ac52d00e915f673482190afa0ce27a0ce2d100139d626e84a4985b031415a4bd1894e021c2814b798b2615d2371c7230e3609e412d45c189ba1282053c4bd186d01fe390808500fe019462c85c10b5e16cc5bc89a71c12135c31a89ab075e0f442e380a719f22e745ee40a797a216bc4db85b113762de44d38635010a01fc2d980650b820ebc1e885c70dc626fc34d8c2d0b9231643908e091356135c4d980a701061cbc4e38c690ede1dd44e587510fce0ae43be8195134624944c988171af12f462e08b79134e135c4d9804900ca16c42d983fb18b21c8403180610a9a140473a4b7996f2272c7a489bf17a226cc23085af136e16c44dd869b0c1631640538c5b138e1f3c3b786691e821baa62dc60b1e82326a5bccf49137e2f444d985af136e16c44dd869b0c16012403285b307f631640538b790efa316c48f4bd18b5e26dc2d889bb1e9226fc34d860b009201942d983fb0b8212b462c872100c601845e88399186a164c3ec85011702272a7a4c82f17a51b8e042808300c6019438987190fae1b8a79acae7124225425e8c4ad18b2021404085a90a9a30da2e0c5c1137e1c8462c8bd1135612841b584a3010a0204031806100ca01242d785b10b6a38244db89bb07f6222c4d3860b0d36021c28389af1e2e15342a78f348b831c8462c8bd1135612842e080850106018c03287d70b5e16c42e185c70dc61c4a7a3c7311bb93d163058ba696f31c845bc4f43818a141a7a0c8f518b72f8c02545c198b21c8438d87550b82170c3b784a118b531e663c899a814f16c40534f3d8a9a3c5a053c7a5120a271c05389c318b21dbc38d8085010226ec79e89bf0b5e17044db87550d363d0458789b309ae16a44d3854d1e7d3d064dd8f3d137e1e9448289c7014e270c62c876f0b5e26dc34d871b0b821d543ab8c2d0ee61e6c3ce854d0676268c3e689b309ae269c79fc60b1e2d3cf648289c7014e20bc4e14b818ab626ba053c905138e1e945c089cb0f5e26fc2d785b1014d2e063d28f3d137e1f244d1871b185a2e0279ec905138e1e94344876f00ea14b461e4f3b999a055a79cc72d1bb9180e38d86029e6f1cfc3934f358b4a26ca799c501135d3cc61ea8e6f07ad3cbe34083830cbe113c1bb4f2d845a1c42795c7390c7a3ca613e875692db1cec4b64f278f5e1df26c3c25d1b0e096a6f5cdeb05253c960d986649e4708fc120891a9e431c7c15882b701d6075402b4f1f806a0f4278ec73313d13c6e42089229e33081c193806f0dbd3c5e25f8c369e2b16d42ec4f13890a120c48d4f11884e03ac02b4f0f9e1614f429d803f1e1b0b7c3b840a589d6139c06880a49e171dcc3b782e1007d3c2633683db0c9521d60a585fc85f30be443a881a9e0f0c343cf4f058fb62c0a781c99b001a002c007891a9e0316cc2da891a9dff1fac11687189dfb216c4744efb8f4e1efc5214ef98e7e17f42fd83a302a600ba741c47d1d062d9a77bc7250e3a097273cc3d71cf20f4a778c9ef13f6182c1cc8c351ddb1a6c4fc4c79808e) (ReplayFast.packedGroup 6 0x1141be4af5808a2bd2583c045160d00d60228034806f011401b4af9808a2be202bc04500ad2afe0228abe95af011456b4fab874a17fa7d4c04500ea002c007800d005e17fa7d3c0450a5e14ac02b4ab184ea2ac27d2c5b30b6a23fa6eac045001e3752643c0450ad615b46434fa38f3a2e741304fa1808a328c34b4c338d46182c6194f9f8e361c747c04f9d8b4e16ac20f84749e3f01143148f1e9f37011455f86609f33011417082df053e015c49583ef0a09375e022800f1bad3e5e39f825c9f2b3e543dd87bd14f13e5653d87c115253e4e3dd87bf1479337e07c8cde9f231c7c3918601165e3e3e10281568a6b011429a853900ad06d6332865f040206d27c6c045001a002c00788b29f1707fc0da4f8994361ecc5154f87808a1f9c6d24f85808a1a2465a88669f071cbc4f84f81808a0e2c6e685d30bae263421381e100ad154e39b85529eff237441684b70aaa059a7bec55517e131f613f87f118f93dee223836d07f10fce00a83f3036d3de602283ef00ae14a405b85029eef04bc6894f75848208fc45e4f738dae1e8a7b7c66b13f13cce07c8f329ecb18742fe4f618c4217f2799c0f50a053cbe35589f89e4b18040a689e89b0303e46c04eed84ea27b2773c31b0632377276dc6c70f353a5602287110e1e08ac237853b166a1dda6efc43f1bbd39a61d485fa9ccf11d42d14e6195aa1bb26ddc2f313d9267e197899e9b23077c1574d818ac237726a6c27b04b1351e04e808e9a232e244f44d0b88320fea637c4af0a9e15fa631c5090a02037c0634c5980a2152a61eca5b18531ccc4fb48f793f63bb44fb451591ee296428a8a66984b06b41574c17887e105423b4c0f82920962604c0e705d9301613e82b7023e05625f0c27b1e392f7618c8bd297ab1b443cd4bd38da61e725e6c2070db92ea6022800d001e002c48a4b9d840a01d6022807496eb00b413043e58b7a0f9236dc4cd16e91b663da8ba88c07011406d80568bff180c2ff45478db201c436d45438a86014c2a3443b897a10ea053c60f014d2e5e34d8f3e87cb0f94797445b8f72116a5c7c9571b012dd613a8b7488af12dc22b468b8d162e3a5c1c7c91cd12dde3dc8d469397114468549c788fe305a4e1c60b009526fe2dd8d10937716fc792493d8e6a24f24dbc6cb1db526ce11c8e6693571cd46ec49a78b6635324d1c1fd1b7504960928e949327046477349058b6e398244dc3d308820f5a445c045001a002c00788b8905f0114006800b001e249a353c89b0105021618d826081070114005800f001a2612040c9e3029a2a1203fc04516ed01d60068d9080cb04d42ec406185ba1dca022cc251386011463189a680930e742f040478716129a022cbd3008a20bc6144045932601241c286a7010a020c1d8808100fe011c022806100ea1dd43b787fd00ca1cdc30f85d518de1c9c08d82e70482222a407c4b70ff101964df86a7139626dc351860b132602044d9846106f201943fcc39906d30ed4560889280cb020426589b280c708fc3934061810226cc26589bf138e1a9c4c98049070a272c1d880610d321a8c4db8c0900ca0ea46a840618d4e272c4df8083010226cc4d187cd08c2018404089b30efa248c60e8b9280c32e0c4e54049932601241d8838f06ce0da404089b31356130c35389cb010a020c4d189bf0f9a1184031806100ca2f8440789af18b21fe2407c5510a1a2df42bf46a7810a24144e386a7185110ee30a843a8d4f31645ce4085810a30a221dc80f07322e5a042cf6f1376011c02486970cd202044d989bf08c2264c1d8806300ca316421d87cf010910ee62c804700923dbc34b89930b96020c03f80450d4e1cd43aa877317aa0e14247872708760b9a353cc591ede26ec0248669010226cc4df846113260ec40318065010b1b7c353838f06d20d9404246a79ede018c03286df1376264c3348081136626fc23083b1070a2f72041c3b1010226cc03180651852303c0418bcd0cd21a9c7b789bf13761b7c2308bdd875230146a8860b136d2f366148c59120a0f8c4e34b0f8efa390c48f43e38fce1dba041c08313260d941b48c0f1852316404089b300c6019433486a71ede26fc4dd86df08c202166a889b70c162f32041c993070a26ac61480830fce2f72041c015181e30a44c9807f00c6011c0328083010a2adc370861f0baa2c0c09a4085810226cc6148083137e11844c983851356130c1b28c0f06f2018c03286df1aa226dc042860b1c51021660789cb010226cc58789bf11260cbc61e4083810a020c1f14c0f981e30a263cc5510a2215fa61ec08113662ea44dd432d865a1d125e6c9bf0d3602044d9806300c201944e58b0f0dd623cc47888e3065e192c5e383d90a9a15447994bcb806609c40b849938762264c5e689b700fe175c61e873718f22f2c6be4c7980fe019400a81171ec130164df80811366272c5878c04987b02044d9807f1326174c35389bf08c23dbc4dd8669179a26dc1d889c30f8e185461e8c791396301634e8c05175131e6023804900fe174c3538f6f0d2e01d42eb873b1eca31be03f8065090211fc1d4888b18db045c3004bcd8bba264c04089b300fe018c02380650092174c33486a71ede26fc4dd86970dba1184305869b00962f8c47a86eb0f4a1f1c3e68b0f1386268c39a8c590eae1e7419d8772932730944e186070c5e))) (q (ReplayFast.packedGroup 6 0x427c00a8631071e105c4dd861d0c66173c2da823f00e20bbc30390610a0a413415586990252057417e813721423bec57390972135428654d87291539427e318856b0d8e413277dc92120e23bec3bf509d8f5629ea12ac727025209543a0509b950a1cac52d50859536415e3968a00a08708fc038904320ae3a0c23e82ab20ba16d42e78637210a1c9a848ca5321222a5284cca9d0aaa29f284ac55514e941ce54b855514f141762dd8afca0af410c82e823f002a0bbc30385b50c6a173c30f8637071e41cc20b854d0ac226ec82b8ccf0eea1dbc14e87a50252312c09b908f212a421c3518785123e2f8c84bcba30bce0e645265095951228e453a89dd15021b64849cd5d1dbd415e2a686350c6e187c82b5091953a2a3c53e8a871efe270a847ca9715062a2c844908d8d5630d228cca7f14aa2994544851917d1422e54b8a83188a2a2a82bd08b20fe415a845ca53152a2a3c5cb8a86a0af312c17790870f02247c490892510322b5440b84ab2112422c17e9056a11730f41cc8a4914623b7c4ea508995060e64527508794aa2a5c5488b971511421639c908382ba04a283fd07f152e1eac53c507f8f5241fa840c12902ba0954393507f8f8229fa83eca970f5a28f2821d05d047e01bc2da85cf20fa3a0c23e838b071a0aac14f80bd0e4e04a402b85f31f8a410c0f282270c8141f682e907d0ac2419c82d507da0c2416a83dc72920f31cbc530507794be1cac54950759376151c22950738b9e16d482e823f002a0e3c8268417137614142a382ab0be204a2838ca9920df1cb44ff506d8aaa29ea835ca9320d31cb44fd50678eea1dbc16e87fca0cb1d04393505d847e01c400a83130ad6418482e87350b6a18d42e7861f0c6e1c9c0ae847d02520e3c15584170a09418e3e187c1146d418682f83e71f79417e282829f0ee941761899054a0b7416c3988a990e56298a82dc9fd20b31cac4f85055a09e415282bca07142628445078c9b141941564ff90538e5227f2828c9e9209f1cc450b504d8b9e16d411f8015071e105c20e850508a60aac1d585f502513e567ca8a9515321f1c53e4b7f8e762dfa825c2e100ad41262b280f10b493b5e1e2841d071d241676b86a30d3a241445c50478e6624d2822c05707de3432821c20306493d5e2418f569c8f238c46b49698fda391c4b4504182761abc2f15007801a401a81fc47d1d06320c283503d8e2a1c3c0fa81d10c6608ba77dcefb147e1eb454d503b8a9e12e4255503989a240aa81bc6cb0f4540d62d785fb0c0a188c0ab487b8b5e188c0978b04865b1854139821906590bee02f887b05f50cb63e484c9065a2e92819c5af0c4617f2563c0ad158d05063e48273028140c610181569f8316bc7e0502f847a08ec3c1502d863615a43d1502b8b5e18847c0502981ee08e415b8cdf03aa06da813ca9518d629f2812c23b00cd408e59990218ee6407e1728b4292cb1b244b2501d821e0d6280dc14904c1406618c831b001d405e252898d013140560a482568b1b164c2c650138c5a0e8c55d458d8b1a1282808c5671d313eae36a8faa9d8b1b04762500f973a1802559c5af1565403660e8586a0170bf415850098f762a5a803c00b001e23ba802c45101f2081c006500394861f2454b50018e2e1c3c0ee822e9ff30fdc0da4e6181c60432266c66b1cc10afe15f84588467133430b8ff91dbd06460c9819103b208ca7ffc057071a12827fec44107513fee3ff879a9ff32d443a24ff786261e8a7bcc5651ef1088e35f82230e252df65be85849feb109c3f38ff506ae039402b81d705660abc65d80ef0482149c0644ff5884e077402b80df1a0e0ac40fa823f046219e40db4ff384fe0d4c1aa822701ca015a756c6b31d593fc635580a69fdf05347cb4fed8e1a1c140f24fe99fd2140a7f5c47d16ce3fa628080bd07de015a7f3c7210cce25e44d14fe58906121445c4fe384fa00d266dc2df19b53d2629b8f489fc318fc26a827d0eb503ce2d680f30b453f7e77b814500593f765a185cb01ce12a27edc4d50c7631da7ecc1d503713f5e39f83191ee53b7e3e68ede9fab04bc2eb4c458d5631145d14fd38fce34c26aac5fd1aaa18027e8c7f30eb13f3e01a83ce835f06bc0064fcd8a6e3b4a7e5c11f037201c46898fc98c0a17f431083a89f8f1b5c3ce4fc582a605143204fc384ba0c9216dc2db05b2015a7e0c6210d4d3efe39085d9071a124c7dec7751f770b847dcc2df00ad3ede3b9876f1f6b0b845a14cb38e4232ca7d9c3db159d3ec616f8ca29f5f1f447854f0f8fd23c3a7a5c71d0e421b543d1844d0c0907360e68f4a9f5b032402b80f505be3c460d382ae808b01147884f21808a3c82787c0451e1d3c2e0228f0a9d3b011474e4e35808a38d2002c04500092d0e0228b429c9b01147264d97808a365a698c0451a61219e0228866969b01145a64dc3808a370a654c045195136e60228db8995701146554da5808a3692499c045126535ce0228d729a2b011468a4d2b808a34aa697c0451a5d343e0228d0e95a701145694d0d808a3432006c0450019002e022800a801f01140074ca3808a328a428c04510a114ee022853a8cf7011433d4c7f808a31fa5aec04516b900fe022803e9133011444c4913808a244a4a7c045129d25a60228968964701145914b35808a2cd2348c0450d2124ae022892a86fb) (q (ReplayFast.packedGroup 6 0x3b9c42f888119ed439e875873d21c933ee2e785c302fa439c3c9856b0f2e1dbc64190ef21ea1c9c283808b19f6014c70e901921ef285c3978a08a1eb120c24290f3922a1cbc49a50efa1ce1e5c2e1907b0ad6320c3c9876f02fa43bc39385070116090c18c8ba90e52321a878ca311472270c51e50ef89061214579caf3126941ee0378c8320f543b615d8294a1cf05f487390eb0906121483f8067063943ae281850101ea320c874c0710639439e2e785c302fa0c6c39e90e50e4a120c242802d21c6097428280c700a60e3c70e8639050d439639385030a02022c871cc8306ce01aa86fc4d321be128a870c47d21c21412797cf2f13ed438612a84a2a1bf095481f50dd89ba128a86dc3c121ad116e22d8e0ea1b3320c28050d786ca0ea286aca8f0d562a1a831d063147a1f1453c50d3878e107423950d1a1a2121463250d18a0e03146324eaf8c561cdc7574c5d8e723172555caab1429433e3a38726a19b1ec453c50cb952e29fc3e38a9aa19315ac863c501218b120c242806aa1873bbc3ba50c1942e1ea450947a78f4e2a6c3d48a9284ab021c12a50bf81b2043285eca9514821f3453e507f890612140344b63a0fe2a7454a87b514f90f2603680710ae905f60be83c9216a00345b190a78b6a173c8535009953a2a543db8a4096c705f41e490b5001a07fc103807f0b6a173c3308129190608ec81f8b6301ba1dd482847a78f4e402285dc73113f942d607c80f516cd116e6ae845aa1530ea44df43c982fa00541e485b50b9e4124853800d018603e42828c8307de06cc1c786610c4218c437050a7847e080c84dc1ad0251412618a8317001934763d4907c8793170c0be90a7078e0f2430385cf0c4218e41c486350c6242a464190ad001a412407c90ad001a03d4177850315461c7439290b50dc2198408f8d1d04be41147ca904d216e247c5b4909b2173346c3a2509ba136298268ecaa305de0c1c12e87fd04c61dbc7ca904d216e247c4928b69102e1d1454989e3145628fc54c82191a3942de3c0877f20e61a8c84a50b58a3242ce4f4872d21631ccc53050af8e66287a856c20703fe1982854cb63215203e4006807f03fe04a4392823b0a0e03743ba8958a1571cc44f450a98a0a02dc006807f03fe04a43928500a14f00541c785b50b9e014c20b8b6396c641ee07c80f50a092d8e008800d00fe031c0ff85070e4a04a228cc31b063200320becb630a3205f41e4806f08fa004474184a304ab036c063417d80de2d8c038817d064e0c8c28c847d0b6a173c1c6904520f60954224856108a2197c83890a58c5e424212ac47d19e211f40378071064e16d483d823b00223a0c39380c70e7201440dc8254a1234244851c731214327dc4fa8a0113f627bc7bf817ea0e341c4829c73120a541ee11d8f36a0ef2a745478c45150d05f628c847d16c601c403780110ad62af42808e83088e112c063805101b6037406c81b90eea05f41e484a282fb11f41bc85b50b9e128c83b909d02fa1cd43a6879a82fb19040be871f04761e6c18e87e120f6428454c8a53151e29f4543843b88c210ea850c729150a29445468c5b14f50d6e46a8c9a82ff27dc4fc89c313dd05f639381290e7a1e340bf817d06b60c7284ec73b0c0a048439350778b6a18cc30e8efb0e3e08ec3cd87df06393bee39381290e7a057228ccb6300e201bc00a86070b6a173c28c83e707ea112c2248e1d071e188431c86311df641dc1914efb9df63b4c82d509b8e5e2a6283dca930e522a5277dc2ef15463bec3ba876f16661e9418e823b1fb204a409b909b14be298483d9096a1373fec83d909721171ccc4fe507b92122434573881720f22b2c51d89f913be355c513507994ea289451c8d4513ed3fee39989fa9df71fdc4acd07b142d1fde39e83091ff514662e785b516c601c40378015002242741938323047642843fb8e1d00a6015406385050a9a1584228865f037204a409b83e30c6a18bc303909120fe422c62585190e5e29746228a5a8fef2d8c0378071213a0c9c19185cf0b6a0bbc77d87f708a2197c4ac838920ef416c822cb350ee9256611d8015071e3f1482247f7a14201c4037801500221414063805300a2037406c838f07920f1c31c85a504621dd455187f7209a0d6c84d826320ee2a644ac8a94a0ef2a8c83b895920f1428611d85cf0b6a01c400a8ceb0c42054c1c79045825201540dc4efb80de2d8c038909d064e08ec19185cf0b6a005400882ef0c0e18c430e8691071e014c02a80c70a0a15342b084511546411482681b91df61e04094891f026e206484d8c4502ce293284fc72b14b942762e785b516c601c4037801500220bbc303856b20861404063872500a6014406e80d90eea38741c783c907820f1c31086390c6216942298f950d321b440dc8129026e0574184909d15322a5453e89e5148209a4119509d954641e484b890915ce178c61e50818eea0cfc3b750438ad614125b1c071047e410c5b18e8308fa0aac2da85cf0c66187484050618e9e097277dcefb213a2a6277dc7a70f6229f26e8cdd115192d8e821862f208608fc00a82ef0c0e16d431885cf0c6618741c784171376427c77d854d0ac22a8c83086910eea1dbc14e87a5025204dc8268b632136425c6228a8ca12f09a43a25061a09a426c83d8a9914a63fc4547504d95361cac5324efba086) (ReplayFast.packedGroup 6 0x37520bec01307ee05f219dc14106d20cec1c0838506823bac88e911f8a4e3e0a88ec61f01f215d40388323214a446e3f3894e9c17382c88cd119223629e43db8a36a2371ed43dc8a3ca23329fc54b87cd1485382e30391170f02247c4918897183a382c5228a5917ce297a705cffb0e6627344f78e0b13e9445e53291138e662802884ca930f6a29ea804c7b30f5e28f2775c33b070a43ea3cac52900ad0d0619d801500260da40a084ed0b861e5c2b587272032090a19dc1412212148c1c5852d0676444c0a0911122110cee0a091091f4e14b424c836901f213b42e785c30f261e5c2b590710c6e1d643ca830b06760d040068eea8f2b1c9c1268280896701a4259436982820da400984830f29347668e9008a22b294c5438a9521de2a721b4c1412212148c1c5852d06d24444889c61f21490da60a091090a5e11f42e1825f06d2444c39a872718aa1424641844b00e21e6c3ed831ca2270504888c52d20e105fe0bf89faa21f2a3c5298a8713862a52886c2070f35442e17481e486d30c6439e8368a213173c2e181410846387487dcf93068b1cb482c434386860d142d550f3825201a27a3cf47175142d63958a08a1171f544a74f8ba1160bbc7c5508b9fe21cac83dca7b15261f3451f4ff194be29643e68a329f173e2c7c9d08b14c13e2e3958a5f14b2275c519823384ea08ca6cecd9d1c733e4c54987c3147d36765208a990f922a521b4c3690e021c9a678c451001d2d4607a8d9d00cd2bee16282c113d9249e4938a7d0f722902493c7ad0f5628da3cac36702f91c0611d823d00d50da612f8c83001605f60be850884bf01bc07a8c830a1106863f381f282fb037c07a80c6828305f412f81410b86173c856892703420e1423e90b507160e343ca87011e8601ac1b4862f0c3e11d4370866103560a9c02b832b219e1d2c2ba8e3909451c063ca847d215a2b847f58b6700d606ac14f82a90cc2079419587010bda1b823cac47d0f2a1e643cb8661054e1c9a3cac47d1fd62d9c0d582a90cc21e5419549279bd20b7c170829d00ae105c33241a184be170c856814102fa068407c8f43124e18d41c08af2924f068407c814104be170c8568b5102fa41f457d8451001e249c1b441a184be170c85685cf028205f47ab8ae10342417c49a806b07de38743958dd496a3170c0a0825f16a21e643cb8afb0cc213e4153832a96a30504189825f02fa3d5c570891a95f7197c33187210556141a0d0c5010a0a1c8415586648283097c0be83790b8642b40a08385216a0e2c1c681a116a205041c2817d071642d412f85c3215a0de41c681a11396002c86f436980163a220d0c47d215a0bbc3038b670a0233c40558255018e0fd445984a300a2037406c84ad1f161dd433089150d320da44778ddd0342217c48e8afb11fe249e3178bec86d31a6467888c5005a00bc28083f50f2226dc35d888b08ea005c1cc85a91cca11841b4414184be170c856817d028203e44e5800f1b0218d44934b518ede41147f8492781f212ce0058dd5001e3b820a0c25f0b8642b40be82ef0c0e3d5c6c08639071218d4318905f19e224d445b88ff002e43cc2598de90ede411415c87a5124e425c5a8814099e31214678800aa0bf03d403384850a05360683e8d81071d3fc63c983229b0301540da425f82fa173c83d825f1fe243ec3b78775053e0b7c170829b05ba40fc02b841707120e0c4ac905f0a0e00b42a687930e3a0c9412e874f1b0143ee0be825f0b863e0c1c2847d207e031415487271d121ce448d4e899d122452870cbe5163d437e7a389149cc708643e1869b0cd6398a840cae121c614027f8c07103fe07e483f8c8312b2141c034829f017a0e0c87d4f43801611244ac4d818b8641f44ac88ff00d60c9c30e873f21f125662428f42864f23bc46888c51fe222e212fc25f2102097c83d89591b0211f41c5907122120c9c0388c8321c2437c2ba50e18c3e438426990a4a213187c62490a4a17742ec54c5107951a294454289e30d560e64429c03310a536066c090f6a20b2a743978a649f0743d43988f82a2072a74872c731140136066c0873920b5360612f830512b241ec0be905b0c3e18d487290a50ac23604880c7311751439630f863702b209ec2e1825d0e4a439287cc6df010543ae87c8a648f4f1e9c54e8a990f5e2a526e2cdc514013a961a28ea4a0fb105c1b3838e99f728943518a2892b3097c0be895908fa40fc67d873520e133ee12f83090b8605f4393808b0485256618583090b863c4c67d873512b141363948a1699f741ec872856b1e05097e83d85c302fa0bbc67d825f064601c483f8c8321d6153483e876f0eea141c3d282b901ba02ac12a80c7047a433c2ba85931c4241343c0891d10be43f43958295143d43f614a8a2aa0fb41ec67d832300e2320c0be907f03f207fc2e7907d070a0e340348507017643f287fc09721fb0ba487dc1e500ad41f667d82ef20e218bc30f863520fa43d6531873313fd41f687a8d1da0fa34743e18a42a1eb1cbc87a50f98962295287aca65148a297c52d90ef873230ca6b7ca9114aa2a5c6b78a88a1d741ec67d832300e2320c0be907f0a01439e54d8a8d14a22a1458f839917ca2eaa67dd07b0b8605f41778cfb070a11f481f80ab21ce1e4c2b585630f2e32ac393808b00d2249c48a88b3121e0c7416087c5052a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c330907d032e075423e8d1501ba039c2818e210a9a46cc5158a9b147e0bcc8a68e0ea36712b42a6909712020cbc39691b1940246be4f58e0f13d946b61c590faa357236c4f651a9943a0bcc51851a780ea095a8d2c73113ed468e33586eca343310c48f518d890a46327b7cf6f13f5467e41f88faa33b28646568a02a33328ac8cc90e6a3371df450786ab142146661798a3ea32728941798a38a30b41b454d51678aca459c2825163a2c61df28b3c0ef0b51009e1fa8026a2b708740f24929835e24a26d9cdb3147936064ba8d80a1e741f41c78d810cbe19948b280530022459c03786e0a0d7037462a4fcb847608f44a44aaf87ea158428049298cc22e7487986e085072e7412b415d8b860504838908b0ede1dd45d78ed30f4a05741418fcb1252455c06e8c550e4e1cec2e183790c0e464c8358b3d142a46145574e29950229346ba8e28a2af140c283856b190524a639e8727047608f48718eef0a0d0a0e0ae90710eea1dbc5d7908b0b9e170c0a08abd22b615b43c5878f21b61c9c8a5866122ae24a40ea8125134601a411e8282a2b7057455e90710eea1dbc5d7908b0b9e170c0a08503206e140406e841700ae456c0ea81db06d23e6c060878900ce1c9c81281210507464c1418640a32f29d42188a48a32b27bc4fa880d13ed0a0e01b82830319464e1c5918f93d2451e3998a0882bb41c43ba81410e3a11f4242815d228e3bbc8bb856b231d464664f838ea31f0d1450a918d8e4a1c74130807519e200b28c3c72d13e945de3d191510a09451e38e85cf0b86050401291470cbe13e43d151478e4a1c748b8917682bb41c4769847d15461214392871d0ede1e945d7908b0b8605041bc86070ada3f2c03387a3206e057483e86650a0a451c50a8aaf121222548bc8a1282bb01b4392871d0b9e170c0a086390712461c094815d00da0a1c69441c78de6071c375518b93ae35e4519518988fa416a8c3c65b0352141405b805697332cf45288a7b150a2e645495185921222548bc4fcb8ada01b403785cf0b86320c280871d0e4a11f424287a300ce1b7431085f1071e04a402a8fca9d4315b40378141000e1c747508503082e320c35d8da8a307002c05d915b00ad46061678a1aa2ff158c3ee916d22fb1aec3d05179940e28342309178a2f7281c0b38a0ea2f3281c7148a0ea2ef2e740068f1384c23c4a8bac5a50fc242fa8b9ca5b14b23dac52251718e4a344c83f4ee581ce3b928b7cd33136112ce2b584b2a2db320c8a8856b0f4145ae85789eaa2d3020c4df8984a27744ec2c9876ea2cf031c0d784510a09419612b9064a2cb197c1008664a2c7283c3518a12a2c3050c094515f80da1b828aec73113f5456e36981a50cc145660608066a04b08f48125157a2ae40de39d9036a2af16dc675896d0ada1e3c4db873b0cc207f4041515584420d4a8a9c73113e945462258c82a29f098448d514d9b120a4a8a5c5bf035e19828a4c5bf035219926d4c0b7018236a402b51478182098408f8066a28b140489885069b5336a40335143950e059c52951418e3a098289fca77214e244289dd03f1c4244c607b8254a1bf0e741cf8d2c95572aac4f450c1945a0bcc52050a7944e0bcc51d4cf18e4a1c740a7826086d3002c063433b945a29f452082ab9a8a27fa0a0c60705de0504211833b21be0da4241836706ca0dac678825f0b9e0e041c2862f0c3e317485385472262014489d800f064a333c16c854b0ac2142422982ab08aa07941058a19218244f43bf8be5227d44f689e86a30d3a2a0289fc77f12422b543798a830862293a89eca830d562a2a89dd13505be3e0a898c92b1f0544be2b08452a14f120c8988735225d0da686f833b0282108c31790a70b86173c30f86371c3a11f47d383692245429e0a0842321be18bc19d85c30b9e18dc70e847d093e3e9c12f836918ba429c19282d91e4644ec27b913ca27711f430f8c5d1e463e9c19282d90a4618d423d83ab227613c489ec2b5034e023c48d513b8a8e114c60d800d1235429e19d90df0282108c31785c30b9e18dc70e847d1f4e0da429190a6a2731ce43934369862a0c0c39a823506d21c9a89bc38520b544d60ff81f903c93aee18782391d7544ce28480df0a9533c61b58367090619948568ab70556142407c8cf0a2630c542b5800ea25f14241548726a25b08e479b512b83561992894c453001d449e2aa8a7684bf03e412f50a780e201b48538575183601a2892d12514fa2a643e58a4099d315ac3688ce8a24b449451f87c514f544963de87bf146d448e85681ab0cc219941fa86e0a23f1ca45d4511592560b7c6dc4369854e0a6c0f2433b8282108c17785c30b9e0cec8568369223e437c317861f0c6a3874291852d16c644843989114a24328044fd89f721de27ba88fc01502fa272c07c800ea23b13bc32f84510dc1437e0a08f8ba22243ea775c4610ff10da619d85c3215a173c0a084231dd605f41b48e1d0e6a11f4296872720a20c6c380823b047a437a775c4ef0f32197a1b4c14106d2148c88f436982820cec0be911106d13b862e1873b19d6188c56e86cb21b63184302417d890605f21b4c33b0b8642b40a08b170c7218c41b4848509e6197c3688f8b061a0d06006834086d342b421183691f160c34845854b01be14241fa8f0286d30c6c39e87270e0208ec11e83419dc2) (q (ReplayFast.packedGroup 6 0x5740a0910715460b8416f876f00ae1f3c3f2841721a12a8e0a0815d220e2a841568b4d15463b625a6c14102ba441c25985f50b86187c31a80271df641f4150841709fa0adc19582db03561d2c73680e716990ab60ae8141197e1dd41568ae11db10ab60a0815d197e12cc2fa8b870e6a2a8c0168ee10a0e434c1564ee189fa0ac45c28f22855b19941568726970f2a840a0815d197e12cc2fa85c30c3e009c62e8bff09fa0ac4159824103622e1a550c62f09651e9e3d385631f2912ce7b1814102ba12cc55091070bea3b82883c9bb09fa3a82770cee10e361c8c32e8959005a453a32ec72309fa1972869c723229d32fe11f8cbe9ec71dd483842a184820a840348f629dc33bec20b8ee09df7141c15286649dc33eec8384ea1847e4732551c56d0482031475f8f42954312cc77090708e8344f43be44b3896605741bc86070b86173c55087410c6618c475090711e1e1dd416f82e11a2a2a8a750c15d0bea08fc3938ea11df615ac2b1878b21a6472a77dc23f0a0244bc64181a700e23bea3a0c15d0bea170c550823f0e4e173c259910720e2419c3ba82df225e15842b291c90e8144be2808503082e02f402b510782ba17d42e18aa1047e1c9c0a091070a021e2c3b79070a20f455c05e823f082e015c0d382af05be41c2550c5f502ba42046ca89591541426e06182b6a0eb09043934ee18bea05747758fe8896717d4259815d158a16dc8968ee10c3a33ac8388de920ce0b7c7f485651e0533165e3869d19893f9622684510c093c4e2dd909b02a20032259c15d096640fc1c680bd00ae41c4775c2df0ee917ce0d38128896718840ae85f50b8644b430e85cf20fa25642838df30a0212cc3fc87270be641c43ba82a522e11fe638f823f21b512ce7ac823f096517d623e85f5090a1c9438e815d028218d483e8f130e4217d423e85cf1c3a107430f8635075641f431787250e3a05740a083790c0e441c3b787a50f9e1d3c3f28d5f1dd63f945268a81152229dc6ba913d0ff13f966af8fe50186141412d854d1432423c5078bc71c52247a7f2cd5f04b6286489e8a0f1c52247c3be8a130a9a41d484d81371596237441f91789dd711f46af8485118a3f9400b88d1121e1a6c775510788fa3e0a00ec80d003a443a789c9bb1e25436e034806b00ce43e25ccc431140d17d65cc907108fa1214579815d0eea11f4310838f083a41f430e85cf090a1c9439081411376441c83391c721b6158428282a5025217d42f8912ea20f1c9438e872122ee0adc09484fb0be21e8a789c02d1e252e66838847d23a20e3c20e83ab20fa173c242872102ba2e647878ed3238e19048e28547225e2bcc0a1c7250e42050a5ccc47d090a2bcc23e815d23a241f42e783790c0e26ec5cc8baf0c6611f4551caa3068a441c54d4b9988fa41f40ae89bb0eea1c9438e872102820de4303906722ee0adc09484fb026e1e8c34c8345173147460ae83891f7a41c28e7c05705b23c428e6c1b3056d050e00681432135472e006909b1a2607dc38a51c9801a053c84d51c7818615942825177854a06b48bb9043238d45c6094891aa1b7173c2e190db22e1426e84d800ca2e31c748b4917121f1471e2b6800c864f0c9c47f51c5937601ac8e0c65f22ca1b828dbc47d228a128a0aec15d0b8646dc8e0847d0a5a32ac3ba90cf0e9a128c07380890131470e50989cf1aae28128e0d1b702ba18d42e785c31c3a2c5c029805507c60b9c3ba51bf923e283c714c89717c628347148bab2112225c8bc4f7d96c6440c50b87311efa27bc25b89f4972b1cc44f789fb13ee27d44fc8b9519353df639889ef13f627dc7be89f4a37b12dc5f851b7a36e41428ddc47d228a40fc64191b980de09528dbc15d1f06170c23e91b58e721c9c11d823d1f9624525ffd165004e2ffa6c0cd8102ba1f3c655876f0ee2108c49581df0b8638728d6c6590e4d36060ae8f830e6a11f42e18727235a360450b51ad9f9642aa32dc4ef0f464544369865b046a07928c8ca2d0e6227aa85ed06321793e2e39285071be63152746c7350fb23a320aecf8b02b946062968f93227714b41a250ef902e355a6dbc6a311b5360611d823d122920365438a9514fa20345294afb95f646044f54b8780ce3c0a0aec15d20e21dbc6c0861d170e1ff4822838d21f52e1e6c086230c3a05745c390710ede1dd48d687a50b86181c3f6919108fa40fc89d902f0a0236dc641806f04aa38842568a1521721cb46e290eea16b357446d4d8182ba2e1c838876f0eea46b415c87a50c0e42d45158a8d150a2a6c35591b514f646dc1c6903f166a02ac6c08a3ea36f2a6c5468a5106f2181c53084c3236e1a448cc51b7950a1aac52886071dd62a4a8daca9b0f4a1fb48cc50b582ba2e1c838876f0eea0ae43d28345071a40fc59a80ab20ae1cb44f589ed1e5e36061798d9311b52e1e83891ad0b8605045c390b51b0211f48d9d02f142936066c08a14a16b2e1c83891ad0b86050485a847d205e43ce39689e8a05f1cfc81787269b6f11f450c8db71e6d42d66c090b4a1df24041978caf14052e1e0ae90710ede1dd48d687a50b862e1c31990f3071a2cd48d98a2b14a22a1454d8a93147e0bcc87751b38ede1dd459a87a520ae453439689ed05e644828a6c72d13d536ce7078db30ef92e1e3b78775235a0ae43d285cf0b86181c32086910dfa) (ReplayFast.packedGroup 6 0x18bc31b80150026170c0a0850901be031c02b854b00de01b407791c1037a1d1c3f98f9d0ea60d540ed83588e8f08d4885465b8b1643ea1e3ccad14310d062e785c30b16013c093842302821d1c1a086351c3a3a34551907d09061f3c89943418e8e3fb42e785c3024e05047e3892b21160b7c70586390682336c895871f0cb50d060a081271f8e24ac1e0804f15e613dc1a043c18e4a13d473543418e8e382c1c08fc71fda162c02781410a1203141a0871f047e1e8c03580690db90d061e383c1024e24ac16f85c3009e108c0a08adf055e114c0d183409c173f1c093892b0e8e149c7f685c30b16013c211814120fa0e3c23d848306ca14240618e0b047242ca705c2df15be382c1574e2994b2118452247479fda173c2e1858b009e049c21183790c0e1d1c31a8e1d20fa120c62e850901be015c8958f830a4e41dc5078a191abe28347148555123e34023a3cfed0b9e170c2c5804f024e108c0a08fc7125614cc29382df1b721ff43a390cf07820f1c1c082a10a8e43341a0c38118360d02867d07d071e11ec895848306ca151c28484530186003a866c45309e613dc57943418682030c78880669fdb18bc2e7858b009e049c211863120fa0e3c24183650a12037c06180571f8e0b7c6dc870b0dfa382c7f650c38e6227e27e3c58b20b530968d3891a8b173f1c2c5873508fa0e1461284b302b93f1e2c581270a463f1c2968fa70282170c31a838502ba0a848484fc78c5e162a150d12b035613dc1fa8f111cd60a841594e0b834644a2579c5091e2239ac12090e28b174444093404f95e6187c02742ad8e6627b2027c58b0ad615b40a08127055a1e9457987350f3a1a647468423009e18bc2a686070b86173c31b86351c3a357c00786d31f8e24cc7f88e0b20f6420c3e68a31172e28e2841c73313e941ee53b87cd14753f1e2a590bd00a203940758fc68b172bcc15681270846013c31790770282170c2e786370b16387283bcb63126644622c5c0150f4a13bc293858b0a5215842c78f131a3a015c8e0854720f5013e093852d009e049c29190cca01307543324ffb9ff6297a6c0d15d15292d3616d82b2855b41dc57981270a9a142c0a08379055a1cd47468b4d125614b449987cf0ee21e7416f81d50d32360456490091eeb181c31a8d5f1eea45cc3998fb99de227da7bacd5f1c1622c440c889515ce232c8ca8ed9232e1ccc73f8a4496df2dbc4664e0b9506422461a4b4d9f060ab4027c1271f4e0504579873509e213b4612838502ba3c44120804f1ee924ce3f38932855b049c7dc85271256420c1b583c90a5a41dc579854d0a160de4303861f0c6e18d488e82ad227a2d343be891f17c6446c30382ad227a357c7059193086246a25a6c1271f7214b483b8af30c3e153431a86070a4e24ac841836b079244741568d5f09e205041bc8e6b04722d32841c12709e205048614fb9a0ee2bcc09384ef0846170c30f8635210615cc32f90cd1f720e3a866c12709e205041c28fa7218705747888e6b04823192841c1270a463e0a83dc21d03e60d5c0ad81d5041141de3178af2a01315ac2b68d6f001d400e3d790cc9fd341ec8c387cb1e471f1c51e4af3a1f60e1409384f109da108c0a0815d1e4241c4495852d184a3c441208af29e2308fc0d382b6896708e47914127824e004c241836706d612cc78887750ede141c6f990cf05463bba7e3c7350fb60d5c74fce9f0f393ee630f838121493d8e22886de9e2715842b2800e9e23049c1c28f829dc31ccc5314ed9a1e228ea3a3c2db0e8e015a494c927153a29fc3e28a428967049c1b38483002624a425985071be6430a6f8ca45099229626b7c73b1f8d2fb639f8df0970f2a8454d8aed95261edc51f4aa1a012400a3d9c7b3153628fc3dc8a7a8f672a843d987b1146d2a8653f87cb148524a609383670906141c05e84b307063ee43ba47478346456a263c4c7149117d622184510e2912ce89b8126804f120c6f9802722ca003a093c14102ba17d425981270f4a1dbc3a38ae10a0244bc5518aa12102320c11f905d034e01c42e7892895471cd43cf4aa182ba06ac31781411a3a2e1c16c8cbe8e8f057425981270f4a1dbc2fa8aa31b2a25643a387351db208fc612474782ba17d425981270f4a1dbc5518d951be625642a681411db208fc82e8aa11a3a2d8c2b0800d035a0abc16d86070b8618d41c68c5d1426285c3d482ada1d635ba093c4b30bea057415681270e8e14042819081225e2bb464182a520ba077c03889298b8618dc5f64747824e0ab425985f502ba365428382a312521dbc3a38c24986330c43be4e6d9efe10c2494c15d024e17d41568d950a0e0a8c25989290e6a30962e18726925305742fa84b3024e0ab46ca8507054624a4152854d0c0e170c2e7861f025204dc612873120ed309650089f7188a27e25f6cc5d2105049e15684b30bea05740a08775024e4204897823f1e21049e6ca89591be6049c2b58ed9047e309400641279b2a141c05e8df30a9a18bc494823f199a0abc0d381ad024e003422684510ac2372402b83790c0e18d41c68c5d220a357c5a6d13d237e1df2494cd9512b23b62156c4b30bea05740a082ad169a2b8428085031fd22bb406182a503be24a439a879f0f46196486749298c5e0fd40ae8b870b7e3c4c4944b878c5e0fd40348bed0b8619825a6c2ad0966))) (q (ReplayFast.packedGroup 6 0x27f44a787ed151a2a144e089631e8644f4303864113c61ccc5308e1f095a41b462290df186942565a2810714563d0c89e8607147e0bcc46d8921124a2b5440b90950c72439a84aca3f152641c430389e304321bb43348cb9057209c41994f4d92561dd25a2cb450c723d0c8388f4d129e1fb439690a0a0cb2a2c53b8d750dd53d365a286391e86402c48f8f4ca0172f8c7e3c72d02fd3d367a1913d020e1cb46f0d1ab13d52d167a1913d020e41c402786070c822d143348b430a66378448e88e3068a11f4253914507b21cb432589f89bc31d042a6834508fa129c06d8b66968b2d1448f8b69068a387c256874517a31cb46f04b459e9a1d042a6913b0eea0b94171834508fa2f445a24cd1a1e6285265cc7751b72149c3fe4c2d88fa38aa083d071020e2d0c1708db90a6602f47a1867f0d2a19a43038fc70c7230b411c8973056a0ac43fe819703fe0bbc1888ebb21ce00342b08e830a0a0f6489e8cb9123a238c327909e985b285489e83450e5a32e423e89f9123a30b42834cb9997233443a04fc7a0e2041c5a182e1017a3d0c33f913d0cd219047e38a85151a285411c82b50562065c177864d163e239e47389209f8f36e48798973064f0c9c3fe4cd18a9a0bbc66885029f8711f429685c097332f8c5cc4f43a0e21a2408386910c6218cc02786071e8646647a6c269068a1cb423e852d094227ac4f68f2f095a468446d4f438d1216c42ec82370ede36e40ef892a9db71a242938b1a9d57142406f8e4c886f16d46c3442f885e10dc47a8be317552b0e3518ac29c17306c7d38e2a9be312b42588a6108fa2b7a027c5cb009d337e16d8c24997344f43bf42d985b2075c1574c2d87b2238c3254c258472402a60dcfa716cd2b461898ad0961f3d0c5704ad1862a24e618b8f028cb7196c864487d801a06da43cc56b1db51c2e1cc8a528dfb0aa42cbc3f10a110a863638714820f049c83881070b6217640ad8237219a0a6c4958de905c2015c1f7895923890a6e2d881df22460a846f442378b6218cc37e8f7082b744543b74107a10a041c838860702b61c6c39182371f4a03145468a850536419c49582df1cd636e46f887fc8537149c3b78ae10f4a15342b08565188a002c09b8a15061e098211bc10720e208dc14d9067125614b416f8db90ffa1cac65c429b82b641c409385270ede1c8414d8ad115c10a6e2da85b3127108de08390710c820c9c89d906682b7041c89e9071024e181c2ec829b150a056c31c812f02662944495876f20ce1dd417080570e1623fc79e8ae082b70a6c83881270bb2041c2a3864112de08dc833892b03be04c46dc87470ffa056c47f423792de149c3b787750fda0b8416f823700ae04d42358117142a10a41f38c2d098b0c44187800c853741c409385d9020e1314097813302f20624495876f20ce1dd43f682e100ae1c2c43c829f053621f42cb842909f22b462c6834490fb2b8482f850300d21c747e1487990f20904242906490f301ac033806918491c2e2418fc707d6165c72e44c5a0e2049c2ec81070c8221e4098892b20ce0c9e447834482b725bc09a81df0e8e120c1d0815b06020bfc0074107a10a21f4391871b20e23c3c34887b30c62181c0838fa5151a2a1450a83270a9a311409b826105de439a193c0c515c224ac87382ef1cd5041e43e85c50b6a16cc391871b20e23c3c34887b30c6218cc0938607064e2c3c083876f0eea1c2c17082df00ae10a427e893921e613141888ad0898b0adc7558260820f142c495852d09e20b7c2628e6b19be425c89a89091202242c0058ae7065e30740834b0f80de01c40358f43018a2cf44958b0f1cd50c9e2da85b30e461c8438d87b31e9a0c9c57087750a0600b414f8e0a864f14c460d83269e9b01ac0628ae1125614b473584c5161f0bbc7a6487da10a41c478786910f6618c4303887d150a2a3452886ab20da2c3a43ec633024e41c42ec896f1e1e1a443d986310c0e21f4098811712561dbc3ba870b0dfa1c34170805708520f9c61682ef053e425407c8574a12b2d9c2628f4da12e24041978f4d212a2c7c8934c2d847e0adc10480c3001921f63199071024e21e62ec813503be44ec3ba4747848230b2083c8d1118a22e443e8879116e243c5d58ba3020e1d1a0adc13503be07644b782af0b1608e4061815aa19b120c86650cf85de1dfa866c3f706ee197c22791c0a167270c5464fed89063f1e2818501017a0fac02b4f75818a2b8473582b10a123e9c3ca80eb0832152a705c2611e012d1623e8fa71689056e0ad8209001d0e861d0806a8be70b6466685f29be30bf450a458b92de162c09a4dd5801637526c8cd070a951e56292879498b3364409a4af387ea1af432f4adf8a46128213bc7450e5209dc4f24ad1861e002a499ce6b1f4d1d1e1c98d2c8cb70fc403545c387e2003a263c05518b113166f884c5098d0c9e2d985b5064e1554487458b83be0aca1a0ca8517562a32093c04f0c3e049a0aec483001e030c2844127824e4604093911120b5050636487a0809f013c0a0865b0e8e2b4409387470a4e162c1a0815d0702013c241865b0a660d9c284862f1266004c063806f0b86142c1bc91c12142445c89e8f750e66155452c47478cb60d040ae83670906162c0278127084605043a38e8d22651d1e0938423009e162c2e7834102ba120c1b383810cb6) (q (ReplayFast.packedGroup 6 0x16c47558a150e7a409439342ab809e43fc1b485b1037a041c3208a150fee0aac81644f3925613cc3439148a2b33d5c8ac850296172c2c43f51e9a3ba477c6ea5199942a40b639e87f7205a46643d151e78d2a04c42ec51e5888e3f3a1b4c36908fa0d128f1c44b07f50da61b48503009e30b41a251e196861dd42ec913b83be0b9a7e3c05307f522be0828a768e0324245738fc686d344ec8384235802a16cc62841e592561a54299853121161cf48ee91df0f360da411a876b018e079438088ae9ddf14b48ad4ea38fa6149c75191d723c61c742428bb70f3e3bbc8f08bcca3c7149c3e98ca8a3c3112c28250e980de43a28efc73d06321e8a8eec73d06361e8a063c06f00260fc40638508a3b737a428181df01ba015a751c5270fa63a8c6544da58faa36928ecca3d057627ea8ebc06f00da1b728e8c7e1114d46ae29191d29e0f1f8478342ab8da20fd44bc87950555460e284914922b133be3688ceea2ef1e547bc85009f9f136c7e74eab88fa3aac3418da12297074c56450ffa1fe416a755c3f71eae3aac7a150ff88fa3e947d38c1b1d4e14041f786029f4b04cc6d04e75a296460c0344ce988f60eac6744af38a5e3e9c7268da103a619824bcc3f512f11fde39e87f70f4507966d085d923a20792386c73d0f3e081c8bb4705844e0d42155c46700de114c8218bc5078603642d241bd95e60aac5428107037a321c364804f0e0a285439e91ab0f391c163c587930e1a1c143188a510732321c3648563167a15343198607142a39d409b85e58bca237441681669ceb08244c185978e4609820dec2ab020e06f43e8908b1766165a0ded05b020e06f42e2c7d118fd06f61558107037a165e50a873d046e001c18d8dd4846f1cf418c8006837b0aac08381bd1a4a21e20dec1070556013c50a87df0fba01c4037823708fa1cf400391d30a5e14ac0de87270e0231542cb41bd8e1a1c1431885b50b8a3e940de90ff1ce908de2d886bb0cee47342ec82370f410aae1558af3820e41c43448af29d9f0c5c0338ba3890a2e8a579c7d102b52a9e2d88af28557041c15587d118fe0d12155c107055618c431986070ac615b42b5854d0e522ea43648ecf154e279452082730e8a240400f9142855718c4027810705561a2476d87d1229e422c5d78bb1176624ac298853303b6077c23985d90e2a1c6c39085b30d92001c747c36907f63a3a8eacc2d16cd03be291880b1d4e16a407782548557041c15580070e7a41327c6cddd058a3e328e6c6bb0cee4732155c10705561ca48bc8a168557041c3ef87dd05de18c431986070e52290451689e514a629f413984c90e8a243440b82aaa3a72d9c75380f504a947462da81bca39b16c485686612397264c2ec50eb87ea43aa8a7c7d10d7619e48a7879aa3930c2450a51bf8cf62bca8d0d1a1142a46ae39e831b063221e46ea51a19a4a001a8ccc3191ba93b3e50b873d1d9d41b64da906d13493e8e39e8fa2a32b0c4c39e82391f4524ce27889329fef1cf47fb46f78a4e1bda5d9cae90e7a01bc03886c7063a1e821b4c369001e2eca37bc6f70e3a32a237bc79b0dee2eba8bcc73d10f245e28c0c3190f3945e639e879b000e1b248bbc31b175145ce2b68f46a2e30c54569806897bb1cf45ee515b88fa140c12a84a692730c4c49c514fa29e24ac5d740278b7a0fdc013514f80a21aec38d8f9b03aa2ec289bc00b123521162418844a26701846b95129a28a3a9a444c889163d30966128a14a24f2afc299912395ae1dca88ac4a3212a37bc81f510b982e11dc222865ea20f09bc4f55105818a01aa87dc2f508b143c61fb8068831b077c0ed818ca1d725e457650e788aa1bca7efc483090a3f7a6dbca95148236dc51650df8a4a11ac2d150d3847e0ad2868c1ff05612f162808bc50a0943360d182ae98ff14b45ae848d0ede00fc63f80dd207e3a9a864c1970ca139960078e64a13f0b6c17f8356a12b11f42504c0d84763032836c07d00ee0e641dc44cd85b61332825c91f10323fe625881669fd712fc5284f75817a02627a1c0150b7a3fe26f8c3ef1375375e120808e9973030c7358c1a95a716fc11f8ad2974709047ba46b58d6a0e7c2f04b4586220c3c6ea4aed9f4e3faa56fc00b1bad2a86236842892f708e4430c4cd19b6412a266c2b1055e02f426648458b7a25ea266c1ab00ad0f861f7842886f711f42688ade86831fa43bb43279c5a39da175c0ef217d086e46d8219099a2482083c107210904fe1bd8d2c820f41c408387a5129e1ecc76d8aa115d9041e838804f1e86041c09f85b10cfe43342ec821b150a2a4c51586a305d618e4097813314a223fc0da892b090a0fbc6f4876f208a015c3fe8a3f01ba236c281891f0a9a20646f8816685d719fc2d889e305d627f44b787330cca29841f7852d20890bae5158a93147e236c179892521de27f210dc04f20e204fc33f85b10bb2041c10d812f026606d449583ef1bd2015c0738ea70689086e0279071027e19fc2d885d91e86190410d896f0cca0fbc89d9044843719fc65c81df12560c9c3b7413f820e3d0c838860709be44f45a28a85152628ac54690950652253c3f68a7b20da058431c8a5108c2427c48f891d12422f8c4718ad506822e8c22e86f3038e0e4c1cb81e90436218442282eb027e0f840ce8650a13f253c3f691850e8141b65a29071212a) (ReplayFast.packedGroup 6 0x3a8e471885f0e6627d44f689f91dbe27347ef85030a0202ac1ec8295104e33fa712c235222d37b66258a59146629742aa89190db137861e38f830a161f943f387a50cb208d46259117227a37848578c4b222e378439991ea9bc327d44f68de10aaa24625e2cf1d23d50f1e11a86591f06001c34883c70e720cc43ab8263223236e415c911722d647ac399908313ee27b490489f88d23149c5db876f03c62f1464f917705cd0f1e11a86591f06001c348876f19521dcc38e82b90eaa12b488d80ef1686037464290c50226446450183c723d6420c889913d195e155448f891d1246249440c885f183a205c00084ab052634cc83c8a11033639da348c2350cb23e0c00385310a66446c6dc8b4322320ae4433871b0eae098c50183c723d61ccc84189f713da280490389f88cb33e0c00387e30cb216c48a746599f061a443f186590a4e2edc3b78c9f007e038c06e85a908d23212639c7e31b721a248a7876f0b6624ac0ef81db19163b5c38c4c1f83b6253e38c8ced08e519667c187e3000e36e4344914f0ede1c6c495875503b6077c26c8719078a322a11acf830f9e19648d58f830f9e2a8c63486590e6a001c3ab827d183e08d47518bcd089636e40778c7305721db44338ffb0e421424055916b23421f3c55182ef129e1ccc4fa89ed139a37b476f494f98d21f3c5518bcd08960bbc52c8a3313e235146dc80ef18e622043b6885f10ce43b43908e248cb33e0c00387cf18d22a8c103894f1f0e0c7407a91e50a6214cc495817d1b2e2afc0ea91830cb2219a8d0cff10e6640668da89fa929f3e0c3e78235129e3e9211acf8318d21f3c55182070e6a21e411a8ee720320c6c8d042359f061a4400387350f9e31a45518207063a03d411a8721229f03bc3448866846b21e48a78234a4130bcc903c1051111481690286130c162782902ca4f0c1a2752901c7311539480620d85d2a3ff1a8c8fec60b1c8547ee21185d2a3f31cd43ed8756a17f16a485f8504a3ef41f470151f58cd21baa8f9c83d11f947c683e91efa2ca47b64c98664a3d729645198a651a7627c28d5c73523561e6a8f1d0e90f45457e3988ee6846b140c284841907f645e411a5043872211541e64c7184fa28224a2c427083e1c62003c007128a31c423e8cab0a5a1d342518b670942036c0938abf237531c64a2800722be18bc639852718e131ce3e780ef1b722a8c6348ca90ede120c33f8b4323c62f3406e904298e3001c31a862f22be357c4a2863718d21a643038ffb18e631c48f4c73314b531c63998d5f148a275c7148c7098e727dc4e689ef18e627d28f2c7cf18d21dbc3298504a307460c3908664a3bb29d43e68a38a36b27b43e689f4a3572a8c18d82070da23b9c80c91a18a32002c823518989b21d628bcc013090a478c284515f800e25148af87e50a4e2edc077876f0cfe2d0c8bbc0dd01c63214282843f0b51457e4a28007223618bc88c86370c6a181c7fd8c3d222e1a8c8af89d1143a288c50d839908c208648b3cac111e21bca8afcd5f214a2fc41cc855518660bcc51b50a5948a36b639989ee978b2edc2938dad166a2bbc210916717893df66ae8b76928b25146d2d1a5150d25164a28da5142d0d6e4fd89f513de05fc1ad89f89b4b42ac4a2c007009e3e0c74789450c6a3df431b86071b4a42f48af8a2d14a627944ff8a7d14820e6425b90a4a2bf001c0278f831d1e25147be86350e6a181c7e5873113de23dc1cc8b949f9711f42d88eab1f961c9a852c2bb204f2a5410c8a7d204e013602689769efb001c31a804f128a3e0c23e8e8f214a3df42d88eab236943fe8cf83b8a05b2a543518a9c9f9f01bc8af4fa58e6a2a8c3cd90e917993c8e89e869b15213a3e23e852309a6128273dce7b0bc138e6029805507de14948bb8bc49b4b1f6c4534cef822e00b2419c3991065251631780068f7b2514488445794a629f486a909906d30e6425b8c3483cb3cbc5004007820e07943d28369000e115c29386f78cfe1dba22bd14f08ae2a4c53d87cd1b4a28fa22bd14f0f7a369422b436983ca1e94083800706d218c408381e50f4a001c37b804f129e36e434480ef175e2ecc299892b08e6076c0ef87150bb21b2438d87210b663a3c4084cb788fa14b465447bd8f921f2c53c44579e4628da1b4cea3129e3fa2077c6930a621dba003d05b020e07941b48457000e1e9402780ef0a2f145c50b40ef846e1bfc07740078f4a45e43df80068a2f1ef45064237a3561e82003c73d114e08dc0038879063620ba22bc36903ca041c7ca8d9d23a20ebe50987bb142d0da61b4810703ca1e948d04369953207940838e39205a3e520f2c1e520e10aae1608bcf196e1d920f2c369020e06f41558ea314f62a4c0f2863914a211848458a3f150a2a3434d804f1382258c30383af167a10c446e8be3183a23d437981c7020a084422b85890a162ae428b85c114c107961b481bd0556013c0f291d71dde3e4a0f2c369075e06f4320810705563a8c0278a1523ba07948f4915b0a0210fc8f243af86d211f47c942ab809e0da40de81070b620aac33f8cef0bb23e94320896f159219843328a150da60fbc39e8dd5075e0c6c812879f0e4e1f4c23e910b1f9d3e962d8867f0bb23e94097892b1e8623fc0da848507de476a155d189055540b68e88a148557041c1b4804f05561b443698dd520b6)))) (q (q (ReplayFast.packedGroup 6 0x1d0c64e8a5b1d661adc3518ac1a452299235bc743193a3acc519922915821ada5b7c94b0dd12b063a18c9d14b2296c532860d13ae25ec4928817124630742aa89f11296312c374c7cd04ce04142c386e906720cdc16582cd21f525ee2aa87cd24351ade3a18c9d14b63acc9148a6523fe2914915875f0c6a29642aa8be314661f344f884df1bda275c13282191c5a25ec6258a590aaa28cc3e689a91296041435b82cb15820b344614ac188be2dbc20646b7867221fc19786b7158125ee10c8bcf198a23c452e832f0b6219fc3c285d314120bbc1c4897a9bdb1d0c64e8a5b17c628245c6cb8d1781230e5198a590f9a26a44a58823008623ac46186730a42190c6f6522b94ca28cc52c87cd0dca27c453187fb059e2544492881714123ca48c55229a44e3e0a627c6ed189e0ce2913c7cf244b36e4911c0ef1f753ace4f88eb314bd48863988a62a43f09f47ef8c5c8d6f1adc73b521d8202160a5e0c73904722f0290dc78514120bbc5acc73916b1486634d84611386182c600521784221bb290acba91ee70c5c90a4ebf9ee609040628ebea42b030c750921380da15b4767921187ee05727b9c6d303623dcc2de83f70ccd483e13e825a980b1ce411c825b180a0982905c7810efa0bbc34c8ad29ebb16f47ae51e980da030c2818509083233d4263854b056a03a46eb91e907f600540db51e987ee06cc03350b189ae18d43ae46f7a31a1bdc4f54edb89ae201a37bc9ed046a158c50082f313ee15347c185270fca3b6c37b876f176e42c44fd89f90cd22d0c3c380dd123e24745f188e302fe33fc26b863507b21d5438e8506a16328040f2848d1b8d327664e90b113f9381e2d88e06993b463464e50938662280a64ed0b113ee42c44f590b123d2483c11a920b241244642a689fb193a28044fa89ed139a0bcc84991ae993b4824905823522320f2464e873904fa30342a68a0113ea27b417991af106612bc48f892313de206460e863f09560e44082825704b6161c391823d08aa261c1c083d102ee175a907d0b113d1482e9048235241a40642a6856b0ada1f3c4f48937132a27d44f689fb1bba12bc5ee88f713f23bc490589cd0c1a086461a839f073a36e415c897711062f8c6968acaa41b1cbc4ff520b9e5209f480ac793202a469a904cc731f05481e39a8319230547a64f890b1a0d642c237bc5270fca1bda8f2c27f0c7e1d7285bc4d70c6a47c2857c67f152141ae8f490af20d642dc2b1854d1f06446c3f28c7323c947c64d58754a3cb1ccc8f251e78eaa1d7439c8280a3cb28cc5328a5f05e61a8c3c3891f124a2f8c40b8e1113ae46d452291bb8c1610c28dacf29141146ae26b847118fa00d47984c9786622822388c717192e1c4285bd1e9231a42da794c7391e512f4e1858bd2a343285c13d8256a31b446c7c151898e6a0c2c8c151778016003c8bb51838fae1b243ce50b7a16e42ba8b8c00b001e003446250b7a0d642dc3998a5f1fe247ac3988a630a9a45c28bbc00d126945c63e7873514660aec52c8c4b141204148a789d723161834442888715aa30742c1850b0ede19a433f8bcf22d71a6c52e514f84fa4624794c63f1e51442e2d88677215942de3998eb38e62298c639c7e30c5e31cc759914ea13b30746615095802600541214cf1884211da28cc00d047614646788726a0d708d4858421b8d3a086a7f0c779216d032e00880ca9b871f946e147f984821fe2119c7c704653e1607c8fe08edb1db46674f238c623e12708c7b71c2134be3728f22810b08f40424bbb8e7e2eea5a5ccab1a5d25a63f6896916962cd282fc6cb0e6a1f643cd85630b6e159c3ce80f900fe372404181ff0cce42b420d8f7a81ab1f0406a42ab8f860aaa10dc7c30435375e0628dd69f5b1cf4130435b8bba0d6a419c4b71065116e3d5845a81973eb40654dc389a6370a5f4c4c317d140a62968c2c8ff31c8c3fc45f3847e17ca7fac5bb21393f8603690288edb1db47fa4d838f6a360a579c5b115e52ece3e88bb2874343141d04fdd893e46ea7d0c0f920bd3e46241918c9eef1db47ee487b802a21ea74ac0151f2131e63d58c7898df143463747f58fea3a526b5cd2f1ad53dce36991709e0f15a47834f238bba3c8a0bec17d1ead021639e80849d8b1cec7624bbb8b762eea7b0c5af1ec13bde2138fa09deb16d47bb4955896e255276bc73b1ee5343e2df8d0e9d4716d48f34e858a5a4252737c44d07512ace39f8ab29c4b1ce47f043f380e20fca345c5af0d150a8e151906a954f0d9c77a404583c60112400cacd10362ae455388009b7b01e403d8338995319fc6de4aa78d4a04f609e85e283e31a940f885e28d6f0bd435b87848cb3155466042ad8cee2a9a11ac0071f0619641568ca9046937865248a3116ee27ba654cf870fca149c5db876f1952327c55f871d01ba038c3aa85050b52135c1fa8474846b3e0c1568235000e2f162d8867f0ba647c42ea4235846a3e0c1568659000e16c433f85d30712442c7c3911922d619fc2d885d30712219c2ea83811f0e47ac5e287391bfe33bc6f087271dee3f8c13e875112de0f54659844f1cdd378611d8e849b130bcc46d8d8921d90f1e390848316090ab68b58659078e1e947c187e70fca38947fd823523d6463c6f082ad216e247449288171d4641e2156c2f305593a8e751827d0e6627d44f68edf1399) (q (ReplayFast.packedGroup 6 0x33bc30045298a0a321420b9200853719fc65491f70ba508d604e861f0b5e1cdc43d923315c2056c7f686952469056e1d4802d0c01027604e829b0ac608d474683170e6a1f64749815b09ae0d0c23385a30b5614a4086415b853602742b182350e6a3a343ec815b10f20d0a0adc29b013a158c11a815b1d1a0c5c39a8e930fb21e6c1a186d10896111485f879507ca1c9424190c509ea2c5c09881a71e2a3c8415a43e58a1203141548f910e4d0d0e18b83151e99087613e8c0e813b0a6c3a1821d0536027426b909f07ca3ac431d8471235615841a186f687cb0a6c84f809d09ae393c1f282ff06021fcc26b90b10b2a0bfc180834308ce3c0a1f2c29b213e1fcc04e84d723ca18d43aa80350e3e0f9437b85610aca3cc4235859905b60d5c15781f503a221f237bc4d70fe618d43aa871f0e36479486f82db0dee2ffc15780bd070225bc02b82d91c390f961f284cca4bf075c3a35257806a0f5a911c60d179d469e036807120fe04bc0a1509f8536027484f8f82a2ab28143db8a12a13f135c3f285270ee60b847dd846b01e5421e2d9906b8b6a01a277ac23f1dea2b4a7c8c5b30b6a01aa790d11d24590e861d0838100d5215e120885697ff175c6be896f17fd027614d8743013a0872720c4690ac21c5c11583470f2a16a204ec09d05363c3c7c14bff847e0aba175c2eb0b512dd611781d103b60aba37bc71d1e42140a2c7c0151af913f639c8ba31f222dd2276c00f001600348b8888b15be23441cc86132119027614d8743013a087683586f6813b0a6c92b85610aca02743f984ed09fa163c29287951e06087484f44fd853602743f9806124ae15842b284ed0a9a13f45049087142e284c3d492631c812b6e13f91548b2b158478144fd813a495c2ca83e505b616c414d85650ac21c7438f8bff099a41f427e82ff056a00340d58ada8b2b0a6c04e85b124ae165427c83f71a8f12cc393459587ca0b6c2d8856112b22ffc8e0809b09f6393408580ec89db1fcc72782fd04f616541ac8d4703ee469a04ec29b2446149c68e879524ae14a427784f109da153404e925f24b716c40d58e4d0cc9027639c823906560274047925aa4cf08e439c827d178201fc12d52658fca449a92fd087142e347492f52238536488c7c15263923e206425a917aa4bf1d0492f891ea4b708e439385b300c6496a92ecbe324ba443a92dd25b16e9488e3f292230ee549860f085d30836015a723ce470c95497e5f1925d8e6205fa92dc2ef11a2231400b88b911de0e6492cc60b21c12dd6031823918ba16cc5ba4adb8cae2b6a0f0c5d703c2174a92bc29b24ab056c7c15253a38e030c5d18ea100cd471e036806f2421056e3f28527176e056c03082e11f76108457785a9238e0432928c3030f3d47a603791e8a4570894182922a92b7256c4dc8acea49f109c34b524d84fe1fc431e8756a49701bc03680c300ce05740db841916991db63f3876d00c1492619191a680c716d403150d1a1a20ad2923c41f248b1c6438781fb045d490e3f1815b1e1614cc01f4df7847e37da920c7e31e5510761ea83d3083a11da841d08314b122be4578a3aa47f287476489d0a47b01d40c85205a40a2a0c4ee8619149548ee0db82b29aeb09f41064d0b8a12342c28148af94ee22bc6ba8586981f08e41878c0ea1c343845d552398eea10a47dd52378266176a5bdc58716f6330291ac5d30eea0e0c7dd52338a6624ac5a1923182661752917c1fb032548b60f182eca24f449c0ad5229805a09725ffc5b117fe48a4283512b895e44aa915c35906a6038c087522186061f6c16e80610a623fcc3b6518d866228421f2d22107c90a6e8c6829aa45302f472643e58b621a041f783e5218a4702910c6811be1487e39c80b184f602c290dcac11e99483634d8a10a413484c7a64ecf8ada3b3a8e2d1c5150d4476029911ca38b2a545299219151d447602886969d8f48645184bdb97b61d5a1f2c5b10d020fbc8b291c117fe44741f28509018a471227bc5d9024e1752257c4f70565117e3058ec68537117c6148743193a12bc14d8f829e9b01d40078f031bdb12cc5c5429b8d3231cc9138ded152e44f42d8867f053537b69138c730d321a6c3518d2f215e16c414dc29b0cbe198483e81ab03662b6a14dc67f0b62489c31a8ca90ba60e041c4829b1f763d32257c45f095e420a45ece6b036d12be3a18c9d245212bc48f8743193a48246f68a010aaa254432c878513fe27e417789e90b6219fc39c82391bfe21847ae8df1117948264948c7322313f7e13e8a12971b11845c64d478e7208e412c4b8d9cfa1bca257c81908be1d0c64e92090dca48346f689f5140215547b589ef095e18344e689e90e7208e413e8f2917823f7c90f825b0ff605240a285b30622351c45e44af93ea24dc4ca8b8d139a2f8c25788190aaa12ac1ce839f1a5a178a5c6cbe3171a27a26a3cb0f018a14cc6a3520d88be1d0c64e921b244e4832635c39918d5486e3a18c9d244e1cc487a52099bda48244fd4eb38c5e381a6f6c73308bd2b062b6897b862e1e7a461c7d71e56283235bc7d71e56285a22fc743193a296c4f88eb30d6e220c47a891f08be1a8c6f68a6488bf28cc759897b13ae183452c8a330f9a275c10c86f308be2f3c4f884df2316486c16582cd059e230c532497b94b225ec560521b93e237b691392208d6f) (ReplayFast.packedGroup 6 0x21141548ed7001d211636a83a70bf50d0e1128e8d013a158c3ec8b7f0e6e0d0a3b6c7f1066108d60228712844b02742d78235044913f60368067048222f2112c11109fa027407c82250eda3e0a27ec22509fa3e1c7c144fd844a044404e87371f061db46df82fd05fe13c487c8f6309fa113475786f6844b08d411246f7889a11442fd42258222027439b8b75044a1bdc00a823f20ba13ec5ff806d01f23a8436f887d1d2e211237bc09d0e6e3e0c11281110dee120c86d926518c91bde04e87371f0608945ba8111176e030c07c80670dee187c60746f78dee2d92607cf8318ba04445ba8bb70aca446404e8737044a019c2a68cb107220e8c1b68d5f1be6142c6078a7f152e358c52a4c0f9abe30625dbc111176e49942ba4bb7813a044439b82250e4e436c2ba87e50a4e2edc7dd82a307d6141a5ffc737001a06b415b82a9040e18a48544bbb847e417245ec8bd056d07de0fd81f70bf92e8e0fe82010bf92dd6088809d0e6e01c47f2844d08a217ec3158b750e4e31746304b7580e201bc39290c509f6054c7af4b4197fe297a562c59d0ea919f60d5867d0cc1044692a811091cf293c34e8a4c8e8f0ef42d2454b99ea321427ac05319e504460888235a4863e0a0aec4c70a9606dc075874682233bd47c18235047e027439b8727022236fc27a84fc8223044411a809d0e6e08fc393815d00e201bc19281530b321bf4473829f09ea41843b948e789fa141237ec44b088e2eea27ec23f0a6224ac7dd81a7834e0ad211ac11102ba027439b90c5044a1c9c37e806a82bb3bd4088823502ba13f2299c11715b113f62629050846b044404e8737046a0c0420c82a8846b027430f82348833187c04e423582ba044404e8737055208d46588419099b120c2428d908833030c04e91e90a120db43fc42358186471c033848504690aa61e0807f15f217f211ac09d0e6e140c284841907ee152c6c880e91bad057604e85af013a187c088809d02ba08fc82e8235069a1cdc2fe807f01860aa21a6c2070dbd0aa604e811102ba08fc82e8235023e0ad47dd85310a510a9e32588e70efd08d611f8f9909e606cc3ba82b5017a2afa0aec737044a057411a8725090641fc86d802d00ce3e1c8939061064908d639b822502ba1c9c62e82a90a061424299823521b60db460782070406372211ac2a71f0e13f47cd80671d810896242907482bb1cdc6c884830e4e335415485330a1213f41b68cb0822308d49218ba3013a189439b85af022201bc03886c30b321a9c2fd83a7088201ac11f8147023e333415b80bd02ba1fc438b834b0ead05763128b7510a2329a088c09d0c4a1cdc08887f102ba08fc5a0800d01860ac43ab834d01f505763f89243174602743128737158a36442418cd5098e492c1e0800f07460894362871082230274312873702ba08fc5a0887d001a1ae406182b10222014c0758c848223044407d415da4862e8c04e86250e6e2b146c8848319aa13341b6815d0a121b1405e85fd0a9607dc213841f0e253646016802f0c013356280850301860f041b6802e958b2e8c9298ac50d7219ec0418985017a41fc42144cda486131c04e86250e6e18042fd86c5173a06dc0618cf5056508d604e82350eda2e8c77a8eb119aa1332683c3a51e3d335603884c70e6e187c2cc8cd5249e17542e98117084606dc6c84cd58e6e1b345698d51074e2612266c4cd013a08d43b68ba31d62131c92787370c3e17542e98cb106ca108c3fc802f05b63352266ceb1013a08d43b687370c3e2b143408e4d099a02f468387250cae14223b6c76d1e431f9c5814f159492293c36c8a4c9deb16bc04e4eb1846a3e0c6dfc7e700c130662558b151a012b165d19253158a003c006802f183132c630085fb040a1b7a60cd00f22d1303e36f8eae97ff1a7452e49719b7e29fa43ec5fd02a2047c84d8fa8908b1cdc6e49169023e426a37bc5311f7624ac2998abf035644aa2cac27d196113f655f8c18878318045ce85fa874318ac39b83a912e2056a11ac09d0c3e16bc39b82350ff62e8c3ab84fd0b320f041d283a112e2054c14044fd813a187c39b82350ff61d5c1e0859505022e8c30f85af09fa3be403692530dbd165611a87fb013a1cdc5d183c10c3e16bc8a78595098e33d437b924f0baa174c097838121b51bde5d19253197e3c0c03483a3070221122cacba3013a187c2d787370b2a14a40618f03234e052c03185010c020db403445959746494c7ab8f031dea01a21e0c09d09b22c9a14dc5af075216545824235813a187c2d78737046a01bc038859910f60a6c1d28fc1088a1bdc1e08f1f15c20e241d08fbb19991bde2d79233028e431a14dc0710b5e0a6c1e086f690f7112c22385fa878314c44958fbb078244b479d46f795c214042418cef078d16662fe844f0c0112be5ff8fb50ba50a6e2d7887b2466431457085030a0202f41fa90e324c108d604e861f0b5e1cdc11a86f7095e187c2d78737053624ac0f083c107021fe4393429b8a5202f45a185d305361dd2257d1270cfe32a42cc876b12de12bc33246f78b5e48cc2cc8529018602f487c8b43234e174c03190808b3319fc6f485d305370e247dd4235813a187c2d78737046a1bdc14d85988def027430f85af0e6e14c449583c1225a1c9c0f0838f21ae3a522ccc5af15c214a405e8b430baa174c91a90d70b2b))) (q (ReplayFast.packedGroup 6 0xdc2d7861f1bfe36443ab8385009a35f2126c3191add07e611d905c804b05340c8401d98fe07e43eb87d90e6a007426a88070c6a0e2c7f1889b0799007663f81f90fae1f3c3ec87a505061cd423e8025150e2a545208a7d14a60e6425b860b003a2ea46fc8a2d0b6227fc6ff82bb122a2dd41c28eab04fa3a9200ec1f90f9e1f640128a7d0fae2a545298461150e182c25b83990506290463f87a5151e443c00e869b17c60de473d88f500623b244f2863704fa01367528ec0804b31fc0fc87d70f9e1f643d282830e6a11f41ad8ec71bf216c43938dff129209f43a7824d240a345c6be802500d24094709897d002e22dc48783791f1a12dc2308219009a367a4a4cc7f0e6a0d6c2d88dff08fa1c9c6fc81f90f9e3b1c4a487930f1e263c4c3494983f21cd423e85b118fe37fc6fc87cf1d8e3f2c1c289489d8f0c4c75f8df7004a4822760ce0b026606540ee85da9c1711f47054eb184762baa752c56b0ada40526e4c56b0ada003a5d4c73508fa3afc6fb8dc917523a4e23e8e929d2f23cc9114e938ad61b441fa90eb0a1216f48824dc980de484a6dfc5b11f0131fe0fc87cf20a1235691e8b9d245d0f3623e84d51c120e2c7c0852b06e211dc1e6435b83f21f643eb835a87cb302c2c341f983f21cd41008bdd11aa2b0418983e491ab11f439a81f904022f7465588d50f3e00948b948d58e6a2f7418d88d50f36001c3688757001609348d68c6291ab0c6c2b58f4690f30e64230916687cb00947a64201995641420fcc73508fa07e42b58aa30f36112c1f282008a33471453e420183f215ac65b82830e6a21e423e879b0896140429190bd0d323e9400387550eae135413e920506b62a5452089e514a629f488788d51d9107e639a81f904021b743cd879d0ada146439a8f4c8a330a0c655831d22be2ea2100cfdb18fe07e41008f2b0e6a14643cf879d0a9a15b434c888b22e22b7c6a6c4bf0732184c61a451986363d1a100c1f90e6a486c0fc82830e6a11f41008519063a1e6407a85091a16004c00a837518a1326e14087568a331e7c2b68f0284031cd457b879d0ada0c720fcc51904023f6c39a86c9230607e43178710968f11f4253914501320dd47e34aff8b8e049a28cc47d0a463a3c2b190d884031cd4100879d063232ac39a828f168d0d6634d8a0e84031cd4147873508fa2bfc0368699040e2e7410083591936146412b806904fa345e1c28d7d0ea6405a64dccab168d2e6677982b295ff01b434c8207173a08041ac87231f5a3c021acc7350506215c6558aff1bfe0d645a3863f89aa18fc3aa4b3788fa455c753435999560a043ac84d506b12bfe6558735051e2bfc6ba8b4695ff1cd41478723050632ac7d18359a17a280c50b8a13142219ac59b82c115fe0d6259bca391d8e28da1acd205142219ac1ac89dd14ea28e410c8105189d0d665089205141a2e6447a8c9b140d0a0e3ed835905062b6e2b58b7e85071f6c1ac83f119ea0a0c78143f1861635ba1accb3707e236fc3ed873506b215ac74988a70f36001c368875509aa2d1a1accadb06b21c8c59b83f11b7e33d43ed873500160c2c5e9879d173a0a3c6a68b46851f18d41474b47942e0d6e8d2873106b52b6e67a87db0e6a11f45a3856b1d262b6a5a3c35919ea0a0c781906b0b660d6259bc7db244235ca1f8c52309a6158c7468ea512790d6667a87db0e6a11f43938359002208fc1f8800d0ad62b6e3cd844b18c50fc639a87db19ea0d641f8847d0e4e08fc655811b002236fc1858e8d0f3a07ec56d8b370eaa17542eb911d22da12647c54adb9dca02621f8cbd3001a15ac5ea43598e6a11f43938cf50fb60fc40458adb06b215ac741879b0a5645e21acc47d0e6a1f6c67a83f10e4e022c56d80890026002c685830b0ac61e741ac81fb166e1d546be8499207d2cde23e804f094e12947718b3695b72f4c005856b168d0fc667a873508fa2b6c2b5806b07e23a4c6314adb85062b6a600cc01086131ae25d860d18d50a0e67a87db0e6a0c2413d82830f392b6e67a8dc904fe24f4781835984fe1f6c39a830b15b608843cf835901c6345a6e4c73508fa33d43ed8f03061601a4746879f0f3a07ec6e483ad18a611f44d3804f09de129c2508ee50ea640726e4c37f09aa405a6dfccf50fb61cd443c9189249a0034007800b17fe246c694c735061209ec6944bff8c4a2ffa67ac7db0ada0c3455148758d9e21d2679c3a9078133565828d7d026a01541c74c85829a09f47cb4c658fca1d52348c7e50d21306650e8a290c322742607c6690ba5152e3678666805b00bc01680691b2217fc2db86de818f142428080df018d057604e8737044a0574037856d062e030c5608e93206e3a343e78c0f047e152c1584c0f81860c5c2b6806d00de3b3c24185030a96131c91d4bff8d823ea24dfc31312e90f1e00a800d07521b5c4df415d813a187c112815d0ad6027439b887d078e002c18a88570b5e2e8a43ec5bb047e003482486d710f90f1e112815d0ad6027439b85af1b220f04007837d06ca17f41a1c14b1af905761a18225013a2d940ae861f078d057604e822516ca004424280c515c2002c28486d507ea0f9c634815c96cb0c5476b43c7813a2d942dd82250e6e003436a859910f61e8c3538117078e0f925dbca592316297a5baca4113ca409c5294b65844a027439b85af1b22) (q (ReplayFast.packedGroup 6 0x7414181bd08fa013c28180bd04a611f4840912f10a20c762da81310ba90a0e21d847d009e140c280804d003a0a0c2e2831d0cb6094a18ec30315c202f406185c3117208fc00683e7239d0a0e21d847d009e140400e82830ffe1464129915122da097c3fb831c8a330134141801d087611f402785010a062b8405e80c30b8622e4006844b07ce31ec02b871b0b822b0409885d50cd21ca428c4283803a226c1418fdd09ba3882462cb4300ae1dd40ef85d49137013c65b801d087611f4281850115c202f406185c3079a17cc44d878d053e1c9c3ba85c70b81226e1578fbb07ce3ce22f9c2a515ea1dd22e2c7d5196d10ee00e847d009e14040388c830b810e8639e8eb0846b11f432d8282809f013c0bec01d0b8a41c2027c01d0ac62cf4026854d009e142c29687a702fa06b63948a8714a60e6411a404f803a158c23e889b0ac615b42b5804d003a10ec3d383a1009e36541c2838d207e256405e8057117208fc098800d035a41242da85f30baa48b415748b991a2005c48788c511722454335921882fb2a345498a990cd605f221dc563009a007423e8cab0f16018c14183791b2a0e144ac88d1002e243c47f88c5087622e2129c01d0505068e3ea8d7282fb29445468a7b15264864542415b8e5241ba045c0c11a15013623e808b009a148c2b1880b157a3d5c81b80f5075201fc4db404d81161b2c2db873b02b601342978af3034646fc86b8252809b022c026815b206e05f436585b70e7611f455e91d30752094e56085fa82b7022c23e8add0d9616dc026873b0ad615b44c0815b131e0ea48b48ac101123a9a0d1c6cb0e761e6c81b85b7003a3e9c2968979130a1ffc18680828117013439d847d03462cdc2d7872704a6022c29183c717521402129c73b0d821e6c3d18b2f0bfa1f7c1298b6481172dd439d85af08fa1c9c59b81a3009a00744c28ba90a0214242978fa7011631540f0806f070a435c8128ab518c218025d4c5af10f6320c2e9911d24c12dd62d78b3703461cec00e847d0a5a1404141887b19052d9639d87a312922d942dc82a896cb1cec3d1831d1292080c1d485fe965f1cec0378b2e956b2d3455a8066969b16e42dd8066966f00748888ac10e7611f42d7872703460134281808b22b63a9c05b809895ff2a544f28bcf14812b062e58126930b1cec36b8ed70f360c2c3ff43c78fa632da0d1c1a302b71cec2b5856d078e16bc0ad83851d49226e1d0865b9fba43720d1c01d2222068a11aca9514fa30ec52941a3803a158c23e82351136196c0d1489b803a321c2b5856d0f1e32ac88f42358b5e1b5c39d856b0ada158c00e847d0e4e08d41d4889b22d108d623e8234913702240458b36809b1cec02685b70d963afc0d190eb206e0c5c04141a38e7615ac2b68082809b068c30e804c90fb0c545d480688cb72bfc2e041a3809a1cec00e847d03462d942d780630c461c9c120865b1f4e14ac296852318f61b54744847d00c600741c2800f15820c5c06187ff0b162d340eb85d88cb71cec23e8727048242042818f751d4d0f3611f878283471cec00e847d0ad615b41e385af0e4e09040d18c871b921e0c88f41a38e7616bc23e8727048200742b1856d0ad60f1c18a8d6f00d2068c11ac3850b81068e7d3852b0a5a13c40d18b4d0ffd013639d847d009a087e2d7838500c608d4393404d8e7611f40268b650cb60f3436087a3062e3ea4422821f1f4e018c43e421f8a022b8410f487d80d60314284843f088e17fc0ab82290e26078c92f48458e7616e442243cd809a1cec1e6465b96ca1cec7fb831304721b5465c8f4c843f1cec10f43cd88fa16bc03185d303c21c9c77b8fed046b09046c8421f90f616ec32d404d8e7600742b5856d0ac601343608b751f521e4c1418fa70a5613c40d1821f08e608d4159415b8ada15ac39d85af03c2175c75283c1026a37241be814b206501362b6856b0e76056c0268f4d0dae05541e685fc82b7056c1d0c01d0ac60a0e23e85c082b70c0c39d856b0ada21f47d3852b09e224cc5a687230482068c6e4815a809b158c00e8fc3003a1cec2b5856d10fa158c3ff8b750dae372489b401d809a135400e847d2055013600e828308fa01341d086cb113631fc2b5898521ae354263fc6cb0b6e1cd481b894902fa0ea44db85fb1fea080c75749858742226c00e847d15ba1b2c2db87350ad615b44c083c70106129c8a2808921e1226e00e847d15ba1b2c2db87351bee3afc1208e93130a372490843a1809a0074141873508fa226c2d7861f0e4e31fc68b83851d4a252468590d719e6022c300806d07423182752c56b0ada33ca68bc47d03c2175c7d3811b094e3246044824298ff1cd423e801d0b5e1c9c30f8bbb244e09046c8838503c2175c2e98d7d1f4e05d42538ec5223a02625d4c24112652dd66488fa89137007439a847d113616bc30f8809070a1c9c24c903f01163644090859921ae180244dc01d116e1cd423e889b0b5e187c0f085d30eae3e9c3e784a70d2e106c8a24b2f8f4603d46858509130f0db459749498daa478a45bc7350fae34fa44dc01d05061cd423e8bbb0b5e187c39381e10eae09046be8fa71c161f5c3c780372066196c2b6814b24790f362ff85b91cdd0d6e3608af683f33e9c1c29128809b11f400e81f90e6a013413e85af0c3e37fc68b8d90809b11f400e81f90e6a) (ReplayFast.packedGroup 6 0x1cd42b5861f0b5e35442fe8155029605446be90d7077e0a044044209800e3e4c0038344837738a452f417d8b86292c30a8a828097297c522804b14b5053e0a68faa82930524284401d8e7a0c640a7823b04c1001e0be8007071600720a0c73d0281013e39e8dfe803b094c8ea804f037600742778fa70a5e16c45798e4d1b421b4c8f6401d8ada15ac00e8209055b3ce464342358c723f52104c2090e7a00746684209809e06ec23e8ea7228a0fdc00e85b10e4e022403483a119a106f613789e8837715b42b581bd009f001c00e847d009e1e9465587a71f2a148c26885010b46119c641837a809f001c23e804f0a46158c268880b0a0206ec641806f08ce45d42d141bb809e0dec003404f800e0e2c027801d222247520c5c6210b5e07820a4c44706da342a060d1d701ea1e8a042c3152199013e00e81bb046a27f4027852d0e622a62027c01d000e0e2c2b5847d1d4e4514027801307f6030485d404f88fa001c1c58ea7228a0f6400e8a8d1526321c2b5804f168e082477983fb211632ac3ba801506da28fc3c9878f0f1619a40428727150a28540c5869b19fe05244718e9713c508d600e81bb190e0c54003838b08fa08d44998241055908d600e81bb190e0c54003838b046a07f41ba824120e200741758caa86eb001c1c58ea71bde00747798359970a28520ddc25303750ab680b84ef1f4e001c1c58315210e0ab40f083c3134d0d0e2d78f58837700740dd9070841311f41c58ea71bde141c1ba804f168e014488e83fb03d6176400a8639026906ee23e800707163a9c6f78507155215b42b5801d211632ac3c9878f0f160d641a180c107f6004c00a85b30e4e090c0dd9069041237240c581490c121a6c09b826916a61d12104c72d13f106ee39689f681831a4c060418b88fa0e2c7538def0a0e1c8c04491e1009e01441fd8015048606ec12b8209050e062c0c085d68687188456c8f61022e0d0a1acccab0f161e4c003838b1d4e11f46f7856d0ad6018c1ac8dc900160f3445e4359800e32ac3c9838b046a1e2c0fe837706b2319c508437798ce284a1acc00719561e4c1c5823503fa065c23e8ea71bde141c2b6878f0f16018c1a1908b07b22aa41bb824104c20ebc48188e306b219421d7caa5075e1d121bbc47d1552001c1c58ea71bde141c1ec856d19561e3c3c5806306861e4c11a819721163bcc3ba8b850cd20ddc1d7c72d15590dde55287451206238c1ac864e846b215c11a43438c4216bc7b083431f810bae3c5826114290ab62788fa71e2221f211acea71bde2e620d1c411081615fa0a0c3192035031e1d183768183068c64f8774810b1cec5f68c50809f014c1c38374809b16e42dd8068800f001c02780850d760bac1d78141003a11f4291880b1c721f7455e8f570a321e6c6ea871b0cee39d2003c04f010a1aec026814105d6001c2d88677055a35ec33085d50e2607d44c94085810a148c026814105d6001c1d7804f003a11f40608085009e050423e8523157a00741d783c71baa1b4c8cc4085803a0ebc175804d0282001c027847d018e01b42d880c10a5e3e9c726831d03c217541c2813311fe05640428a1481833d5c280850307de02dc06080571c9a0c7447f40c785d6031c026801d075e0bac0a08007009e3754369823523310bae1d78141009e00745768ebf076a0bac7b98dd48a333d5c280850307de02dc33d8da8875f1ca428c801d075e41c228cc141009e2bb475f83b505d6485228bc5b103c10ed636883f516023a4a063c141009e013423e8abd07ea031c2958ce8875f01340a08007009e11f429685030a0208d41f780b722b2015c55f831c86eb026475342eb8a5a1a1c775423588fa14b4777838d23b632a20a0c04f028208d4152c7d51a6105062b1804f003a05043d291250a5a12347f441bd9d7e06b67a6873d1e0505060be801d0ac62cf4026854d009e05045288c8714f62a1451f8a930732182c23081ad076a0de47e187ff17ba28520d6c461112a23345c94141803a158c59e854d009a05040de850b035906f6026804f0ad615b400e8563167a05043ff81bd054a183c2a6847d0b820de439491431c2e2032152d17117ba281a0dec88b17ba283a0a0ccab009e05042968563003a06f41f784dd1d0a38842d88de9158208de07388c4837b14b426e91b682831e2c3c787930a5a15b423e8ebf161e37dc6e487830e4e218432e86850cc6141c1528774809f013c0de87a5196e013400e847d0a2e148c28083d902820bac11b8a51151a2a1454c851915250bae23e85230a020bac00385c485d7148c23e850110160c0c8bf8c2c846f013c28b81bd0f4a05048e88cb7075d050623e804f0a2e148c28081bd0f4a32dc026801d1b3a0bac0a0846f08d2001c1fd8c8306ea08dc37d85d28a2f007402781bd0f4a32dc89288a7142a013c0de87a5196e007489288a70a2d17162e2915123a917163f0847d0a46140411b87a11c82320a2e1c6090c1e293a28cc69b0cd6391c4e1443b8c1e10c20a0c80b018611f429185010fba0bac237846907f6170c18a814085d71f74405852305d506f600e804f037a0f1c83841bd803a41c40de804f009a007465b87d114a22a14549860b151a29ec230852d08fa2cf41cc89c311ba20fc1da83790b810a0e1138906837b06f4129c52d046b007483841bd837a007411a41bd809a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c00b8c091116027458289ae883b3d4c49a402b931645c46ee8579098e0034007800b005e00ac31a841d09aa411a4c5c00d0016003c263801718fe222c305898b200e1a8c736498b801a002c00784c7002e31fc445860b08c215e42b88c09000e26bc2a789551162206456a88cb0afe142c4c589150f9e31a43b7869923e931fe006800b001e00bc39b837698c709ec62fc30904ad131e2638f02967318f459c4bff8e6e18946c544c79ba6131c5ff87ef09a63cac31791e697ff002c006800f098e3774732857118be001c5ff87d71fb626bc4458f2b22e2153c56f86131e2e1a643988c691229317e4178e65020a002c006800f0e72131c03a8ddd1812401c3dc8c5f0aaa1cc448a878304c20bbc19189111e1642744914c5f9bba1f8c880448d8a6e1232611c00f001a002c39c922904724922604cc09097e45c2604cc09184612b4006800f001600bc0158c5f18c61d3c1c583d298f709ec7814c6398c630241478c2298c730243538c2298bf308c6288c0898ab1ce47814c518d4e20a2604c00d001e002c6044c3b9e9214dc0f18ed2985b14dc2514c2389823752604c4b512692fbe3448bae97b3134429b8dcc97532cb432c45198a320652576c71115da40025ccc66f1c612dd639b85af1aa23e3c3004b6b9e6201bc68f85ab8b4616ac5b2c0e502192d4e39c8bd88d5b0f74356864a969b1fcc26b91e4968f011407585bd0bb2108c1b3900900ad2cde4d6800713912cbe2aa854f1432001c5054b238aa21df2477c8ef18d52c3e10c860b08c200cc082858911962334146889715aa2f5c1dc85df08bd2be6351860b15f12c162ad8bf095fb2b047474af99e6a10c257ac4d31c952bb62398055045d2b6e0288548959705746914abd9ef6197a4c3c1531f2d01364c3804d10f639a2026c5bb169a01340358fa8956b11f457e4aa99a322a72552c8971b3d263e2868c22930b0bbc157919c92670ea47fe80711265260650d87ad145925e62ad878692b31df44a4c55b141524ce36190009257348c5f748918e6e170c3618376911b0b043b24439911a224440180430872071a487ce6b18120ac244fc89f124a205c47f489f9422284c5028a030d3a227a47fca0d13d228145bb8a02834f08fc0d348ef9126234600f89549173134c632489b822e355243ec68911b121d61c584d51c1212a439080910bae2186095824a872f0e446a8439387260e5c40248578fe22daa422c5132439145628a8a7114fa1434531480d8fca202e3b8876f05be14ea3ffc7370c561d5a3fbc5af17122acc1838af88fc30e8c1c083d08f4f015c5a18cb48ae315c4003857484432a4c5428acb1519041e00381068297052c11081928f2705cc300478b8b5e18842e9470d888a11442d546c988fe120447746a78c6a13547cf467b8d1a174c03881fb0cf61c3a346c5d319da1c6433dc3c51af517de13e8a188bdf1cdc2d7861f0b320ab22b1c73113e514a6090871f0e4a1c8c2cc85fd0d9e194c6f9800c8a4f3d2476980e7168514968a58f428347400c86540218346008220cc7ed0a4e44ca104cb691561013e50c80078a4a082439a804f0ac61f643cd8007013a2b6c077815d20be1a4420c870d0e5e13ba292c2090e6a013c2b187d9000e027456d8cf516460dda20cc0070412027402787d915b6158c077835b02ba417c3488e8d0e6a3a04292800708320822292cb270b5e2ea429484d70a1214943ca8483071e0782266c73b18bd131e7a9917686fb1b4c8ef429b8e7a0c4c3cf4253801e002c00688d084071cf418c879e81df1cec36b879a81071b24175404f800e094c1018209013a013c3658d510536020c077429b800e02741d285ee809f001c104809d0e6a187c129835b0b5e080c14d80ef009e3be436a837d098e0c6c4ba84cc81df001c07790f686fb16bc30f87350d4e0df41bb429b84a60824003809d06b60a6c2f7c007013a16bc30f8735108a16642fb8b05009e33ba14dc007041202742d7861f0e6a080c2f784c70906121414d44c7800e082404e873501de187c5d485af04a6140428484c7249e02dc8fd80568bef1cd4003815d013a2b6c3ed89488bdf003c679437ba38627a20a4c36d075103be0038209013a094c3e78c6915462dfc365814901ea187c2d78db901de14a40228866829305240038209013a094c3e78b7f06f505260038209013a094c63486cb0f9e2dfc55187350bee0df42f780f50eaa052424183a9077e062c49585288cb7030c68545c58d1a1c4a2e1c5af0c3a17ea2e0ca3914963b244ee448b86f2122a2b6c7df22f915ae08f81568a5729645198d4513e1020e39e90370d9616dc18d80828a33045c0af44ef8e7a2dfc277879e89e31cf452f881115d213be18d917688cf034c22c445d83a606da223c2170cde1bb2208c2bb05e2066c6f58d568817116437943cd8d42350a1d7c14d2065085633782150dd9080e0038209013a1b5c1298ed704061cd4036815d075e01c436b8ed704061cd415643c78b5e3d921e1cb070266015a1e0ca15050e3db21dac45d17190ebe00985b90c0a120c1b68c62855b16bc7e44253800e15ac2b682531b92002c006802f055a02741bdc73506ef187c2d783c0855b094c2b6856b05590dd62db862b10e9094e003825306ea02743ed83f086eb094c003908b20b50bae39e918084a70824003809d0dae) (q (ReplayFast.packedGroup 6 0x3dc2295ca3305e6236c49288170a55385e2d8866523de25bc7dd83251bd12f163f2874b178a385a701cec91806236a5e2c5b70c3e2f14654867f1f76174c3ba907d064a380a70bc7e3148a297c3e78a650f4a027452d8a5718631a8c439c60b17c91d2e70b8f8310e6027452b8a5b0e96275c40787cf03762992407c6850ede2bbc21180fc8377291430987a50fc61f9c3f2854314be06ec51982190d4630c23a5c5b1148a1a143a5863714b2174c48d8ce106f21f8c34c8a5f0376182c4074e2985e620ca70bc5b11f06014c02a86350f4d384e2b4800a9c0b139c78d877c97cb10c45f28c9890e73e0c2db86850c3e33842e985d50d9e105c21186650eea04944b78c851411210642088729bef00542dd8d549bd749049014bfd97fa3a6a11bc6431bd637dc2d885d3071a1cc454e8ddd0a5a388411b8de89b7f13546df4df796a628626eec5b10ba617548f7896f13572a9c22586608d9326ac32185f719de11f43648ddd1bd71cc48578a9c9bbb06cc2d885d31b922a9c4dd4cef8b6237dc1958d7d04820e1403346bf8eb61d6431d87fa8b1f16643008d5521ae163a2f8c015002233bc2f885d48d7b1af435f800a97733de46f946df80222ee477c844f0dbd37563108ad9031616bc39b87e7167e446c393828f177a04d2417c06f105d34fe39b8d3e9b931c846dcc661089619926d6c6610cce106c1fc4da98f361e7464980f90015368609b8bd69b2312ac2a78a0a9b170c3c7614d618dca15e452191191d91333e6b089549597444c5328e2514312aee55d8fee8a871f943e78a590aa22992192c15d0a862b2c3b587cf0f4a333c2858d231896445c20e87331466296452b8105064a282220ecc4b13ea27cc4f6810513d20c962c18239083903d615a82af01ea0c926b3c6a319312b2e6b3815d0a862b2c9208f1c9acf05742a18acb18e349045044c29949e1f345184acb959635d45064acb98e230a456587370c56359a614cf291e392b2e6388c291abe05746388acb199e150c2858dad1b16284c6bac7391ae9362e0b38be911621f34573863712363b6232ac655126135ce39989f298e335cc63887fe9ae72b2c6678ff1236a06ec5228a590a16296c504815d14ae1ce413e8759095a15fc6a1c8cb10322552565c54d15960a6c8c742538f9a11841294ccf82ba150c3f38ccf084e0b747f982fd231d0b6615882d901be015a68fc4d3197234662518dcb1a2f025c0334d0b85ba0aba67acf5715c2019a676c3850bad210e241884299d306cc869430d861a0c2c005433d867a398246ac19100da2352673c48108fe019c3908ccb871608d2260c4c11fd532e629a8ffe996f16dc03886cd1ea91e4e43186f0830b06143c9430186020aba65ac6cf0015321e180800a98f717f42cc86de80d71214241806680d31a74549406780ce01ac034800a98c713742544c5f882a197a28cc0b70a0d064e31e8f2b006e14640c946c38d8a1b0c0054c558b6e396a118c7db066107460e8823096cb004c80b45a396ca168a611c11702ad30262ad882b10992f5652180071469053e18c831b029e002a5c0c9a30ccd2de65a984ad0e7235d43d287790c6e053455983af0b5e32142cc83910d321c947098b8106ca0db437c81e116f228d464c855b10552de65bc87670f2a1fea5bcc5011be62de25e9cfa722512e0639189ed1c2618dc2e983850e6628ca598c4b90b052c3631b91f895bf18e40f54ac58e6a3c1c3ec8bd31017002c2b38bd48a7b202c5a1853d05c21dca4d7c55b2119262e30c8b49112a2f5c67383b6926b1fcc3ae491b8b6219fc48ac76f0ba6241621188669167277c13e8a1091470c6c00546ff8fca1bfc562488ba2d6297a43bd0e90f3a11443cf482f80e20c923e1ca7f152e2a44544921914a913b65418a75176a292a263c4a109461094301441d9192231c437832f10ed10666aa836f0c01094e08284cb0b1106b634d9222831f015409a40fd8cfe16c470240758e76188c586402d96861a5433f82e1199500ae0e8818e802f2afc3ba400f8f8e058a005c00b1e723752005cc09001e003400584c7002e00ac63f888b005a401c3da87b70f521a8c732882f122a01d45a691710c1610c446e882d177e228c20c809c80eb0034007800b098e005c015802d200e1ea448a87b51cca1edc4178e3518fe1e94604891b189207cc04e84d7170213b2016c075135e003c006800b000e00ac3d284c7002e20bc3e687c31cca245459881ad005a45c407e867f0b622d2c76991ef036a2c5c6d040fd8e6a31fc445802b0f4a0034005800f098e005c12986dd1d6e2e5a016c00f0016003401584c7002e20bc3e68e650ef21e9485b402b9bba03f4803802d105e00ac732800d0016003c263801700ea107456f891b0e72308c482893511b622cc25990cf04c124d648d873904ca005c10c8925102e384445984b304c20bbc75e89151b86411a20ecf0301fa00b413e8c2281fb00ac732800f001a002c07e84d308391d2e31b867f101a2f1207ec02b1cca1f6439a800d0016003c2638ddd0eb21ccc39889351b862452017c0fd1c7900b6016802b1cca315463d8fd0805b0034007800b005e00b43a58c5f200e0ddc4c54c5f805a1d4c03a8c5f1e0500b603a802d135f318c781402d898e003c006800b200e262c39b802c93170034007800b0056399426984d722e2) (ReplayFast.packedGroup 6 0x8ba277c6ab17c90d161a2804a87ab19bc0cc864c871f15445e343818d3219343258f09033606641ee8ace84071dc43b986950a75012e7c18a610096080c52f86250e6e1f8c7668b9f0702493419885af0d12174c2ea83d50d1a19ec115834b184604d43bb8601002a108c1df838e87ab16bc31286890baa1f8c1988737249a1fd471b86c51846163a1c0ca610096080c52f838118e216bc31286890baa174c3f18e370e6e2e7c140858f02a6335409a836503be07642e187770dfe1c621c0c04b0406297c5308b9f1d9a1f8c31285af0d121a3433d85d503b20604117420380961b94101838114ca0f543d28ff11412093427784878ace384a1eac38114ca3e0c53087cf009616bc1ea800704061cdc3a584870a7a1454295854305361bdc7c285708a871cdc64d452b977a018a28acf830702299453087cf0a29121e530838114ca3e0c3e78a1f090e275c28acd751411121e1018a3313e20aec1c08a6514c23e0c3e783d523e212b402585af000e295c37287370e9629744a5816104321044504824d09de153437b800b0ad20c6c52c84d9176e25d40828881110e35f44378c1d071237d42c3886708b219a40cc812d10490f56025861f14c10e060258a610c3e0e021cac6191d910e067c183d5124a205c1018a3314c227c41c087e50a7a287c5048e111aea275a1c0c3d5123e206452c855507020e4462584aa8703080c51983d5123e20641ca851513ae29843a58a5d0d3a1edc02587370a56287c0ae8f8314b216bc49288170ef21b946a88cb1088a341c1c083890ff23eec3938487011a39cc76f451594b215540258c4b09562824278c39115650e5652c855500960f544918c1d12422b5448f8819040628cc3db8a610e96297434e894b135229146af83951bf612ac1c883b50c32275c5598a0887ab080c51987b714c21d2c52e869d11b62f1c50f815d19c9080e530804b0c3e3e0c3f38c9683771b646018d82809729840dd804b0406299450486350461080e3a58a5b09e2222c52e851513ae297c1018a590f6a183404e8a570aa22f1c4908ad5042a282470b874b14ba1ed42a88bc7123e2f8c35a8049123a238c7848923183a252c4d481f3095a0c9e42288008097298452d851509e2297c3a589d70c1a29740258a6114b6027452b81bb0406296452288dd105a2552101c9691f0506ee5048f8314c213c451981bb04063fc43e782030e7213c43a583d5143e102c177809d14ae29642a78a5b0a2a275c2788a5f0c1a1d2c4458a5d129626a44f88c4b0822355c61a888317c60c9a205c7cf06c30d8455143d586260a6c1b0c79d23ae0cf6228857084071de43ec82030a2a275c1388a5b09e2297c306874b1116027452b8a5d129626a485b8a450066012c1cc8b97097e156446b88dd11be39ec471883f107a0edc5eb86e719fe0d8469642038fb21ce452d851513ae13c452f860d0e96297410181ad11ea2f8c2a187550c6a012a101c7d90ef2296c28a89d709e2297c306874b11162974334866b14c614f43b88a1f13e242dc5228f3d0fb21ce452d8a5f0c1a297474c879f0406475c36e82ef067a1c346ab8b0b0a8506ee28a89d709e2297c519821914b618343a5888b013a295c52e8a650f6e06ec47a891f035a468c5e388db0cd2298c2a8840a837713c452f8a3314ca1edc28a89d70432296c306874b013a295c52e894b051a2f8c8208f8303760f54256854314b215445e38cc5124619bc60e85510f6e04145bd884508b1150e26b804a87ab13c452f8a330f6e1ce428a89d70432296c306874b111629743aa89f10c6a29145e5824707aa221443f8ad5065e06b476488db0cd2102e52c880d143d0f5652f8a330f6e275c5db8e110a7a287a0ddc51513ae13c452f8a33043229943db8a5b0c1a1d2c52e8be31f062fec1c8840b09e21ce452d851513ae297c306874b1116027452b8a5d0376150c4038635178e3f8c49083d515aa439a205ca5b0a2a275c2788a5f0c1a1d2c52e8be3208228cc53287b70432222c04e8a57129612b45b78a590aa22f1c6628921124619bc56a8c1d108a102a278c4f10fc63e0a278c4f114121ce4317875489e328243a58a5d013a295c256851513ae296c31d8a450c260e644d78a650e6a3e0c26c86e5125e020c005856909e118ee25686e50a2a027452b8a5b0e96297426b863b14b200d42a78a0906623e0c3448e1d14ca2ebc90384f117623c8c07585b30a8a34142368ed09c3b296451981051f061a243bc87b916f647ac22a8a1f1e1a491248ccc03178d145604e8a5714b628246ba8b530a2a297c5b789191c2f1f9c7c14b6f895a1e9426b87d9148a2c14532491994661d2c52d85151116297c5048b53095a35d43d2809d14ae297452c8f830f9e150c5328bc71246249460e88171232311409b852b1782287a48ccb6f13e114565048b53095a35d43d2809d14ae296c3a58a5d0fc61f5c3f887ef0a2a29945198a590aa224646604e018fce2cfa3a5c74b1f05356639a87d90ea92f162d886771ab11d2e3a58bc5168f16c433f819f0ede03ac02b81df168e38725e2c74b0f9e1f8c3f28a6514be2f1471886990d46296c2db87370c5217f42fd83a31c0232a433f81331c2e268c3304e318cfe1f945e287e70f9e29943d2874b0b6218d465485d30702385c2958a1e9c2f385c2d8815d1f760fe46f4844b064a))) (q (ReplayFast.packedGroup 6 0x26465587a50fce1f940ca8e851d5212b43a684d50e9245141ec87830eea19a45a18695012e382c2a683c91ec601343e1913d0e82247449188e3183a192c4574783832a3a1404c8ea919561d343f387690bb60906073913a832b090404c8cab0fca1f9c3d2852d0302001c7ee903f1c4202ac3a6875109aa1d2401b838d101e1e0c3b480dd21420b9c46281df03b60c7439181951b0e219a3c1c0070a5a40fc4078385015611f43ba85c716861c9c05d878321423ac4433ca19140644f46c44241813232ac3f287e70a5a06040038a3d1476290c51b82411fba40fc710874d09aa1d2436c891f17c63b64407c52d08fa0e141c685af1aaa2314393812101761e0a120c09919561f9c0c0800714861f9451b8a3b147a11f47428ea9095a1d3426a874914621b64230891f112e2f8c76c89c315b216bc393880f0112046c5bc82428133219c3f2852d08fa001c454874911323aa48ea8def07923a0c2ba8f330482026477980510566018c0db42418a5a004412048998a5a40fc05e8898915314b423e911491330e345a18fbc848311f400380c504822b8474183c90aea3ccc45e486799560572077caa316fe03bc49c482b9f6e328c34a8f0c904b08e4189829b0f3a11448eb8fa28e1b1f9429e45a38c5e31da086c70d088a168a078c10d01e23e7240ac72519090e061c0826b1b4d0e064f68271139904367ce8381021920462a88cc0901f28e42d78d85030228f44e980330c32367c1dc83790722175c6368d7c901b0f747d947598302134c6e187588ff3244c04f47f583ca3c5a3f1c4cb144517961cc85e48e97122404f472b93aa059c4ee4719925e156404188a28dbb28d41798a208d23277c5d689d4811f023c033468d89aa027a2cec8ff143115664b2848710210f1627290ec86971e7407c879a83031f8c3178689078a156438d87570ede1dc407581db0696015c211841f1916060492245598d1218bc3f189148a2b24143b743c58d1218bc3f18719078a2d5443344b589a6027a1e2c6890c5e1f8c38c871b0eaa1dbc3b8859d128a03ac4a78057078a077c645448b8d1a14542ea441d8e6a1f6c60343819f3a014c0728e66868b01b491542d9884e011416c4341867a1e7215fc53706810af617882bd057d0c862db8f3685170864082869b035a313c47988fd11c6205c326828b1dbd027e1a287330e56027c4fe4225902a094a0c2ce8710c60e5209fc6451749027e7c18185068a1ccc25a86dd139a04fc4fa8207013e19ec3d287e70f9e27b45008219020a0c8440b82251dbe25dc4f982f30572143420e89ea8643234c4928583235e14340ae89f2813f0d14399813f13ea081c25a8f83030a1b943a5809f000e1cd43e789f30eae143419088d317c227b480c8bea8643027c39a83450e6604fc4fa82070e963e0c3e78757030a1b941908de320310c8640b809f0e6a0d14399813f13ea081c3a58f830f9e1d5c00389f30a1a12d419088191196160c0828be113d90c861a28733027e27d404f800713e61434103874b0e6a3e0c3e787550eae27e436e89cd096a24dc4ca81850dca12ac4f48391046227b410c81051dbe25dc2c182ef057223242058d6f0f3a25d43b9877111c616bc4a08d7d08461514334802d019a0e044f5409f868a1ccc09f89f5040e1d2c4fc86dd006a273425a8f83030a28043da86d9123e248c49288a91032307440b84ab072208944f9850d18de2f9c2c18455214a027c24583d0844b28043da8225223627ac4f6821905e6311a103c3210aaa001c500413f868a1ccc36e89cd096a24dc4ca8f83030a1b943f2867b0d22001c39a89f312d227b413887f50a9a1564634879f040e181c30f863513ee05fc852839911ba237c019813e840f081c1a28733139a27b413887351f061f9425a8937132a061437287570eaa0a0426b8ee70636429436a8899006627dc0bf839911ba237c09fc83f107a0edc09f8bd68feb0d143998f830d221cd436e87e50cf612d40c286e513d21d2c3ab875509ae3bc44fb85af0b1e054c1278cd51ea235f23a5c3450e6612d40c286e50fe91a467c186dd0fca19ec29e83450e66280434883450e6612d44f481850dca37143a587f58c3e18d47dc474b8e720d143998a011f061f9429e89eb0dba27340c286e506621d5c3aa89ed04c6135c3db852b05e64294890891f0c3200cc2d7858f051a368236ec3450e661b7437fcd7513d11a462a6855b0d2227ca36ec3450e6612d47c181850dca1e943f387e50f9e27b44fa8a01020a15544f486dd013a371c4f9898f0ef91b766428ab304720e4441591ae8cf7203c5a34569872215a231dc54f17d117c630c8e028ad31a646a8454381f215c2295c7b711b506161a28733030a27ea192c3250a9e29b2192c00720e506167c183450e561ccc4fe852b0d120d14395873313fa1f8c19281850c5e00d42b485431916174c2da8d8e8ad318bc3f18e3f08e2135c5b54543864a0e241a287330e5627f43f18c730d121dbc6b48770830b18bc39b85af1b361e2c5b98e37078a0efc346870f0c0206140ec85f102690c961a287330e5627f431787e30d121dbc3b88325166a0b8c211841f1916174c77f853b8b6a04d2192c6890fc61dc43b7862f0a763c3c16f8fbb064a491a29dc6890fc61dbc075862f193e0b9c43381df0b662c5c645452ba48227a228ac67b03b2) (q (ReplayFast.packedGroup 6 0x1f3423342e985d22a7257ac7cd247d2b8605c826095af1f346a2440b8302102a0c2c7cd030924163e68904958b182c6004aaf88fa2f4a060c0f70181109e2138f9480831ee4020400f8992003a27ec0bf09f90e563e68394927301ac8404481890224e2293c5370a4d297e003907694bb08e46c54a458d962f7a279c47f1b95068e3a181a2890313cc035423da02602e2064c47f047902e611d80c880cf02e403340b38166019a05fc0bf00cd0316062806681130224033408d811a019a11ec48100cd021e0438066819308f4033401380260322008c0110191204e54a881313c924161388b0e9027204c52948618ca63722086c7d3021a3a62364cc03174d194e33f857520e10df6038806d0ae20df22cdcb53142d15de5a990aa8aeb03a404f453994e2153c53e44278f4a2cfc85e410b89660caa074c65301b2111431b800d0d063934340867f0cee15d4085853909a6109c25184c716a635640738ce91a3a11d42bb80e88aeb03642228637001a19fc33b85751aea2d4c3d284ad0b3608c423a88610d9229b2430c8611209166e06c857516a612b46ba87a50ca616c462e8445001a19fc33b86691b02166c519d15314f9166e4c7854f0b3625244ebc52914a5166e46588c9103221b48a185110b35263e2b18a709293153c2308e9b0b0e1444421490594ce29d45248b0514fd2186364874794da29cc5348af9148d1b2639889fb140227dc58289ee8ca7036431b867f0b62120423f8067025e175c2478b5320a1169636480e88aef25248b1891f103245ec25f85298e6227ba23aca95153a2a1c5388c3114a5111631b8ce71b7d036604f86530e8e218433b867f0d02393429485750e72027c4eb898f001a19a42d8920501b21114543902d1b6e300c57f44458b6219dc3408e4d001a14a42ba809f0e8e0364430867f0e72275c4c784450ab6158a222d2050222247c5f1873113ee371c21889ee82231df46d98cfa81b3134c29c8739047231745b0848100ce036408885a508ea10fc2228b00822306cc11c811101ba02d41578577200a2412088cea10222112426240d981c60364674474790c219dc33f85290aea1ce404f800d0ff60a3c3a348618cee19fc3408e4d0a5215d439c809f13ae263c00686691892194c9028861150e29c48168be514a52186902886093af1e945b18d1d051e042a4c7c67f0a52440a4b2c6a7013d24f601a8e7882171fcc29c84d302163912430c73113f627cc6e389ef13ea154462645298a52027a421ca7d020a2902294c6770a52194c006867f0e8d1e563ed81f28e8f1d1c8a987310f29202e5d38bcf14611e564fd89f313ee273447789ee8e8f2a545438a7113ca29f44778a528ca718d426a838b006a39e46df45ef850231422cdcafb0ec915d633f90508a531cd43ec8ac50176120c04f82811279120e5ee831b1015109e29c8d1e84871cd43ec80bb062e0c5440540bb8fb21cd4551879d0da6121a05bc8191b21003621385b10906027c23e8683012e01342e68fa7001a001c72687370c3e3824393859b0a52090c05d8c1b016e15d22e6c73f1bfe37e4033459b87ea1b345c08598816f393405b85190a06194c7378d508a970fd465b44f98b322352241c67f02b607e633f86771b0207e424144858fc62872241c00d012e32720fcc67f0cee003404b86831c9a19a47d3804d20e23694003910308fa38240038b6303f20ba63518a7d14a63dfc8dd4237945e287457c8a2283f31a8c23e8e0903f2248456a873122a63d144f741f988fa1df42a68b6701761f0c11b8066801b003421341af8f2a2ee2084c0bb00cd03b6097916081371734094404d88fa0fdc0fc400d8d061e5404b8e4d0cfe16c400680110026121405d8503155e347c2b2809d0e6e187c67987271c6e02243f9859b05d203b2006c6830f2a16c4006806709063d5c1fb8f131a3e027439b861f1746152a006c00d0d061e5404b8e4d0d0216c430180b715ea027439b861f0a521c9c27f81af0d9a3f9c2cc400d8d061e5472685b101361c7423e809d0c3e13e428283f50ca601346108d510bde135c08b800d15b204243a344f98aca158427c81af98fe06bc2a5409b8d061e542838aaf1ef2194c00582370bde027404d8af48bdf00540a885ee8137393407086830f2a2abc04b80070d0219fc33b809b1c123a3c269847521ae16b46a887a50fe646748279120846f1ce475840e9846e280204bc6831c9a02f4213815d08fa3e9c0748af51a3e025c7798ce882233a848028b0081d303a472680bd0d060442213c67f20e1044623e8fa70a0e3a0c1fb86570966150c15b40e99c9a02f40748ea119d203ac28283f5098a001c33f86831836044482a40e99c9a02f44218cf500ce03a42428dd686a71dd42ed82b910c10776213835506a603940ee8056864b15e419244378e361c8c21b494b8a822d0a4a2c693071a14fc21449418ab6412c42645678b4e16b42b38474927311fc29f8ca30d0e45240d48dc907f124be49782df15ae328c3b7492f8ee615046cb490588922c0247fc737185d22a607c82a89133135435f48679bd62862388c63d04fe31f43f8822d09aa064c0388710901f27a41338a048f872cbc506408b88fa022c28490e3202d1c5e40b859c82f717f40bd871681171214009806f01151e0e75c913e832b09f42a94099813e0604003847d0a5a) (ReplayFast.packedGroup 6 0x121a175c79b05d6121a50ed01106960bac0054a1b8b5e187c3608ec51aa205d486b8ad893a319ac0d64003833a000a4e5c26b13d10dde2c7893f00e201b40a88cf306ee267e1b28d7c927f35942c749358c562e22449cbcf1093300c64c43458c4a1fc413d83451a511d763f784d30eb91f8e22a8b7c8ec71a6421842a188d20a82077c7d70e6e03bc2218da88b2f1f7464984870f350c1e40684e682ab1cfc0aa859717d901fe361807f0bfd0a863ef82a0860b0c14183800a8e0f121c3d046878e3635022f4c57f0b06103c5cd448d8fd212322e6c623020d150e0108b6a8a3b19a43bb44f9801a147429285d4890b09ec49a44398892150a010c09f13d600840c08ba2846f134c7654021846e1cdc30f8021144622e48c84021945213e401a89d1046e187c21c8a1b00421cdc2bc83cd143a1214129854b9316233227cc2370b5e187c21c8737232206045018e25029a0ebc13e803709f1147e6738f808a3b16dc2e64439846e10e43f3861f212510e601082370e6e28b430f85e914520d7c51187c1087209fc67e8f0512fe12b45178a1d1406118476a83af133e231a21cca2d0bd228a411b87370c3e0d7c51187c10b5e00844e88035079a287460c8a03090a00cc2308231145e163c76a8153119635f444b837907750f3630f84d507160f4c1eb83a508ed0d7e26988488043464411b874b143e008426987e5164d0086010870714510086511874b143e142c11b873706be28bc21c80210a3a143c5168a2108fa02642db83cd0d0e280c6fc902f0a963d5c1fb8b72879b1d2c50f82370e6e288c1af8a2f0872008428e8a2d0a1e288423e80990b6e1c9c28583cc88731d2c50f850b046e1cdc066851f0a2628b4510847d013216dc55f8727079b009c05c8a0286bf288c3a58a1f0a1608dc0038a210a2228b43e7876f0ee619a42a7804d143a0d7c80f8a1a86bf12dc2308237168e04142c388cd14062b5417c89d104fa1ffa17cc61918e900863a58a1f046e10e450d8763145a1f9c010804d89aa34d2010c43914361d2c3b18a2d0fce288c88d8a210aa2142c6958a27009a27443da86e5127e267450e8c19090a118401982f91b3e0ee41af81bb0db219bc4918c1d00410be634e8a210aa21ed449f899d1126225c19788f50f0a08541e682f88ec7288c3a58a1f0a22288423e87630e96287c2858e088ec701344e88a03143a1d2c50f8a230a22288423e850b046e1cdc3148a270b6e17346fc8f5707ee272c5b946298cd606ea113c5cd1eae0fdc37b8b72809b10e450d87790dca288c3a58a1f046e1cdc13f862b160625fc0398037145a052c2888a2114062d6c0a68349044e09642d780b9009a31ea21cc74b143e10e450e8629175a2742314ca23020a08dc39b86290f6a24fc0b08219006a12ec2aa89eb0fc62bd422a85870ec6232c34c869d1032289c2db8b2b999212aa57ac23709aa18a459547e3843204143da88fb11fa307440b858712ee3b7c16590fa8ec71bc43348dda8d53045c09a44398fc61d2c511846107620ca43da86e5046e1cdc01b8485020a10e431585550b0e280c463827d065e009436c8375144d10e623083b10f6a1b9449f899d13a2306457a8c7500661aa43b1889d077210e466b476384e200cc10c8105107620f440b80a91eb625dc4cd82450ec60b5a3f1ca2308c21ed447d8c1d0fc604142aa8586944b08f4642498b84e200cc2d78b49131635b47ad47098fe638da2afc55f16bd08de11b809e8c77143431d45e99ba6280a11bca250bd227445018237189209ec6e98a2318a228a43848a1c930318d40f54237846e26043f29190930308dc4c08a2f17c24642588c739090602ea4c0c23714061ce4269875515fa28841478a1d144a14ec5148a1b0f6e30c229dc62f162108de50d8707145214ec50e8a23140617a44e88a25179628bc11b898114591c1e0c091908a7717a426a828f071618d401a83d707a6110423b870706e207aa23bc38b19e211dc0f585db00aa14ea384cbcb17710a3e353828e8bd3280c31b8a2516a609f47128d7509a628743d2803714460e646008a2f0aaa304439180b9070a174c3348575144e330490c891f14522f8c3848cbd0bd130462698a23145e15545128a1d07321ce44278a2701d216c42e9848f0e4d213e660891f17c6213c2f44c078a222f4a600ca231aea1e945a984ad04fa28940038b0d17d21f3c5108a291a8625225f4c7d71e552f863ec87350eb12f7e0828bd38a9e30444aa4bcb800e23bc5104b478f8a1f345a38a2c977328bc3da8a1d0af208dc25b8a2d160a446c51049818e7207e44c08a23176f1f943ac49819442289451489d10c1a0864351898106522edc4908ad50de62bd422a863509aa0e2c92b41f98e721d0c04c81f90a5a11f401380b906552ede2a88110975b38945014ba38e6228b2467c73d119d2e7e2c98c2c971b14b423e8ea90b1a37bc2814b818a5a41143fe876e96e737cc2b847198e7a1c625b7c6a905ea1dfa5b5d1071455233e3e9848317ba121c3cf46278e76233c31386c1167621dc1a58487115201fc64785b90bfe11c47fe4981865226047c487b7168f06045144b2f92da1cec87488a9099902ce059808e923319ac34e855112322e9a58bc7cf19c517ae2f58153161f03243934b0b94fa118454a43b58f9a0ed257fc7cd17191fd63fa89f688cf)))) (q (q (ReplayFast.packedGroup 6 0x16bc6a882c70bf900a606a805f148629544b8802913ce00cc13880a100be29544f38619096e11840aa8737044a1a642d78d510b1e0b1e1c88137058d00a602f80d502aa089434c80371432006639b8029126a053413e8b570e4609640ec801881ab055439b805f044a0354782827f00e6280402f920281ab08940aa80a100be035413d8a1908c628322aec5d7022e35f2231c27b04c60ca46bb87db164e12b434c873708c635422a5c44d18d1118e4e784610d3216bc2fe81370722186401983b9113a20f40b6812b15b2435c2268e9d20a1035611281550e6e1a646a883910142017c039880923f22d8c54e84ad152225ac4e48a5512e2279c350869f08c2186401983b9112a225c46688f5173203543988206860f28ec526825314ed0b1e1dc8b2917ad084e3e7875482ab028402f830702aa2d7c39a82250f9e1d5410984d511161ccc47b42138142017c183802f04261a6c0038a6b02aa2d7c39a82250f9e1d5c57882c711de22ca109c05f01420c1c0aa8b5f0f9e1cd41098825141d084e47b805f01420c1c0178699044a05545af87350f9e084c8ee8b6b0eaa12b458b82ef18d2153483c8733110e296c60e84d51169084e39a8b25141d055639888f68143017c1128a8b152e1a640508d80822b02ac04740a18e6a1f3c3aa84ad162e0bbc634854d0eae0d2c0178a79000e29b44de895f13f615c4509844d06120c4c128827d147a00842ff89e105762a0c7fd84d5149e42249028955006615ea02fc54b1426152c4738a9501322dcc3bc913d0e6e08945a08b251b5e277c45c8971020a154402f80a105de1e044918c1d153d028602f854b11ce2a543bc809916e6089489e8737164a36bc4ef88b912e237145cd8a290aa204145a086990976160c46588c9103221bc11c8cd309d20e444ba80ab02aa22f202fc54b0ef2239c54a809916e6089489e8737164a36bc4ef88b912e237145cd8a2904ce15440828b4115161ac435989bd12be1774289850f174615743c088a51036017c17782cb109616544f08213025a25dc4418887051a21a440c8c1d049612ec66985870142118c1d9811497471de489e8737044a152c4738a9513be22e44b884bb123e20642a588e7152a02645b9913d0d320e5c6694b9b9efa01024efc77913be37125a0c54b11ce2a5489e87370ef208943d283311b8a446445c89df8e662d02473c77911cd152e3bc869d0a962a3c473c7311b89152e34e913d0e6e1a6450883af044a02645cd809f227a1cdc45c877912e22dcc2a88035079a1a744ef877912e236bc3db913d11ce132c2a588ae97371a7411287e723190896112861f22792dce536869d14d50896112861f141e08949068a1296d728f451d869b1471222e4458a5a916b2bc43e684ed0d3622ba163cb73149d089616382250f9e35d41128699162e0c4c0108c6906120bbc2a6802f0132181c31a861f11ee2dac4af89bd1516293c54189e114da29e451e91d9211200cc25f89550af722c445a8819112a205c6b883b90af635125b5cb7315e2107434d89df11de29aa20ec4611472477456b8105096e403444342c7952e187c18342258c3e18d4303913d16be2dac5b98637060e001c01782c715e2107454089dd14d228e433585110432089220ec69b13be28ec68184cb12090c1e6978a88858f18d45b58b7316be44f434c8b9b15122a044ab89b514d200bc20e866b0d422bc401087c10a222ff43b282c9058e153c5f388c910de0c1a5cdc6370d3629ac697802f15e21a6c4ef88ef16e7292c34d8a4c96d744f45098a970e6a1a645b58635149e2d7c89e8a97005e29e4265800714da144454190bd17be28f25b5c3090fb61e725afca87152a1a6c547465d8e7208e47ae865c968f40b4543465d88fa1ce462e8df919ea031452e85071d06002c7d0865c9623284c5088bfb141d2bd630f8d4a844f09f440a87ff029a1fec0a585af044e31ea571cae321a2140c283844900152b8e0618ae2957f1c942504a21944236722aec8031d5a157255ac4bf177d243e6f7890e945f1cb44f64a238a9e15545ea4a218ebe3474017906292f70e2c31a84d507ae0f4c220847690272ad40ae47d99afa175c2e981170df230823caca37000e28d451e84610996274c0198d5107220ee444a88cd12910d0e25983428b571cec30282610daa228a18dc3850bb1090e4e78a07072a28120ebc72d1429019602a869300c90436243897b001503c630b861b0d1227ea05dc1d7056500be25a802f0f2a25a4828402f896a356431a87d9164e1cd429d802f048602ec58885750b6243a4856848701e100be01787d9096a2c9c4fb87310e662a1c5f08a5a805f12d46ac86370c6a181c3ec8b270e6a14ec0178a3d146228ec4e9869b073200cc25f8c351cf6153422a8a050b5601b48eb831b0e0d00be25a8d590c6e00bc4e6873114422792017c4b51ab218d401785291442294a017ca23096a356430387350a7628bc55f802f0fb212d459387350a763ad44ff8b97143a15340868aa2805f288c1cc87d9096a1cd429d8d590c0e18d431b8a2f157e270c46f883d11ba20e434d809f17c2204c5cb8033097e09242a68e7b005e24b255fc4b50e6a14ec5108a94945f1cc44fd8a279cc6270a511c9f914421cc454742c585720b141578020821b12d439a8bcd23ae0432510cbe1013d287e3ce879b062a) (q (ReplayFast.packedGroup 6 0x1b3e2db8a64877f219c48d83bf13421f9c35043bf8652058443386a1024f19fc65485b70e6e060445a894912de0efc5648127013d0efe33f8ca90b6e25244b7866115921b3c1df8117184601ac5a743bf8e6e16dc33f85d30c020efc2c7499f964a266202ec6ef00ba02a2450c73f1331219e30f86a1938217de3968994876f267c74a424599a629c2116c5b1001a2a440f541fb8fca1d5a0fcc09f02c73764122816309a607e42fb875a83f318dc122419382c6134c12287ef0c7a47c20b1c24502c61a8404f83b703f62a5c0b18a7f048a2a2431b80e90b6211142ea85d314aa04bc0998379070a0e348f8860b0192015c45087a51a2e225425188cd1596328c5544163848a280443382450bee058c39b824503f60dd404f84d5032618ac01b80251431064e50081630e6e091413f862b00e6480a0b1c09f09aa00dc122816304fe07e43f8822d16721c44102819283f328040b1809f03f63f4c9014163848a280450c8deb02c61fec6ba4163848a027c5008a191bd612b426a8a55151229fc521810503f229fc5398d2312aa302c0b14bb587ee12ca554ca7f14e62aa474d4bad86da1be41b28c149653184c59445a98172023a1a3c5b109ed0c364b1880485431f743d0830d054211a411583470a6a16a2185c79d0f360c2c24342eb8e7a0baa5d1c5b10d7619825d0c6331e592e662248aa70bb12dce68b84a68def1bdc4544b6b870a123c38b4b6197ba34a25afc197023e30fc14949cb9396273a5abca351ba6282a5a7c5b10e2d2d063e087a91657272401789b096530e643558e7a959f1fb46984acb800e2b2c5678a9c82bb1ce4003824502ba08e423e832b140237ac0fd4af1860a3962567c00721c92b2e296809e927301ac49c8d950a0d2af66f985710a012a7e2e981e10d2d2a46310810694bf448c3b7468587de1a142988efa8a3301ac07580e70a320fdc04745658a46030c2b28b6694b700542df88a48f0b14b43ba43c983be039c02b420188fa16c427b85250e2e001c1e482010ff614b4710874984821dd2100c5b109ee149423e87170401049e23e80070e4e046c0448e21094a1fec09387548e2f02e489c43c987920802084c12f0266015c0848c1a879316c452f84f723de0fbc292847d000e1fec3a4852d23b61c9c3ba854d079202e409286610d3228648ce87850e2e24924f3c1091a2e40fc75449ab88d60e241eb495f932601c455342158c1a247c4908be315aa410410a8ace929316c4654867f12de174c4d58664848b252412283b703f6027c299c5b10c6a165433f81ea876f257c50042459402027c122895f03f509164f3826b14aa00cc4a48a7f096e1cc454e81811fa619fc54b8a4322320edc082889d107620f440b80a91eb609146bc43b7929229fc52a84b713ce0edc54b861908c231ac2998d9e876f16c44f38a550066252453f84b714b62f14759896f06f20edc3098a8914cb1ae433045338a662a2252dc39107322ffc544497192e224a24efc55d0b1d25c60c0911882c729fc54b911902c525ae4048c57050125264a48a01152e257e0c0920292931b940fd88b522051696500861f0b4a2022473c0b91b0d222e39c8c5d04722d8406481b3114a372444548b58fca2d2c33d48b38472204a452c6610cca112c1fc488b89ea1e5202fc69900be2af42fd484990921bca436ccab0139212e147809e8f2b0abc188830f00151d663f98b3e8d43065450c41fb8e9629940fd91030fca286439c875883f71d2c0fd91028b2b0a3c62887fb04fe15ee01a897a83f707ec5448a65044a2a5c04c857b006a279c5398a7f11de25ec52a457b959629546918f3e83f7299430f82250af616545658037143209f400c8b5703f600922cac73714fe2a5c4f38a19006a1654390847f0192054c1e68d548b2b165452a84d52055165652186191ac2118e23188fa8af71f9c6ad453386f22bd2112c029005e017c872815580be00a401781550e6e089454e88b9222d053e0a7827d047a2d3a014c02902aa089434c809f072f1cdc0508f60858f1c9c064809e84a300a40aa8251013e25fc7128fe312f5094650b802902aa1cdc02f82250d3216bc6a88f61074a028488b80d58e6e31a44548b1681431354815838b0a660322014c02904a2001c5058699044a02840aa80d50052094416390bd000e281c2bd84b705a6232c40c83971b2115ee1288a0c85a712dc4a442c7800e1cdc6348213162e1f3c2a682ef01f215c403886f710ee1c8c2dd82c685a312b464082d114690b1e50684ad141627a416388d3140a281c168c7cd17690b1e40b8a05140e1f340828cf708c20ae42c387710ee6232466c850b10de2fdc15a42518052001c06a81550142089434c80370032094485e82c7149229345188947134a27545238a530d4212ec082821904e2153c33585110b062324469886d10de205c3b284e705a60b4440642c78d3208940aa802904a228cc06a8699044a05540148251006e006416380d5217a028406a89d30c3200a40aa86990f29094639b8c69162e1f3c18c80f90eae002c128844d0bfd0b1e26580a108c21a641128155006e006400387cd020a0b1c4ec854f0b0e232c40c85af000e27642a7873716550b1e05084cb08c205541128699006609c4163446384e200cc30c81050996118441c883f183a02a46cf825301222e82163c6190e6e) (ReplayFast.packedGroup 6 0x17dc4e081a180ba26445a9899880ef17dc4e081a1135a027c65587e51362025459b8181137a0ee402c803b00b600e401e81fb171e01744c884bb22de266446680771c4a182c4d241a1813e0ee402c803b00b600e401e81fb171e17dc4e0805d132210644e48735005e1f3c4d8863f097626946a181a08833027c2fb89c1030226f41dc80590076016c01c803d03f62e3c02e89911862269471289988773016401d805b007200f40fd8b8f0bee27041dc89c5030226f455489a1083227243da89b11c6a256c02e8991169a269488d89ad0ab62e5a20cc05d132217dc4e083b9138a06044de8aa913420efe13f8b0c877317dc4e0805d13222cac5a089a1137a09fc31e83b913621eac8fc89c8877317dc4e0805d13222cac4d08b41137a18f413f875d013d07ee2fb89c100ba264439b81fb077e0ee44e28b2b0eb226821dcc1fb0f4a0ee42fb89c100ba26440c08b03137a1edc4d043bf83f60ee43bc805d132217dc4e0862b0e6e26c44b887ab04fe01cc4e241fb932a07ec52a437f80f201f404a88f9122107ee02e89910bee27041bf8553095a18ac39b81fb136201e403e80950b0e232c40c84ab07222aec4cc437f80ba26442fb837f13810ee602e89910bee270431587371392290c4e287cf0eae0dfe13e8998857f1a2459a82be85b31c8420c42c599ce40aa086c7dd0b2e324c363810c84e7339c6e6406185ba1c7c03082d90ee107ce0338056834326c42a7916e812b153c2aa8b3680ef2b5444a8e3b0d3201744c8807700fa1a7435189b9136a053439f85b70c0a2e241c8862d0772269203dc0b906fe2afa02ec6a100b200ec02d8039007a01745c78a43138a06044de81f3134a09cc4d4809d135a01ec4d08aa9012a2724017863b1361025652189c5030226f403d89a115520174139809d135a016401d805b007200f45c7860d0d4638ec478832f0a561df44ce85510e1a26c203dca43138a06044de80590076016c01c803d00ba2e3c04a89c90d4601ea04aca43138a1f9c13989a900ba02744d681f3134a016401d805b007200f45c78181137a183403c807d005e26c4261850d1332068445380950a9a232c2c0407b948627140f989a500b200ec02d8039007a01745c78181137a183403d807700fa0b14256809511ea1bcc3da89b11c6a2ca44ad42c5948627140d0899884e709cc4d884d3058a393c4cc42c59486271413989b10fca017443689ad00b200ec02d8039007a2e3c0c089bd005e2724351860d00f601f44d08aa9109109ce0f989a5148627140c089bd00b200ec02d8039007a01745c78273135a2cdc88d809908fa14b435187b5134217c44ce8de90b621a147dd427383e6269402c803b00b600e401e805d171e290c4e2818111de26f20f9ca43138a07cc4e487cf109507ce0f989b100b200ec02d8039007a01745c78a43138a06044de860d0ef21a8c3da8e3b11e20cbc04f84d51c3e14cc4d685510e8107ce26b802f1392290c4e287e500ba21b44d680590076016c01c803d171e06044de86a30c1a01ec03e88490f6e26840f98998812b225c02e84ad20d901764ca85f7138209cc1df85f713820b144d0805d0e4605844de8aa9012a046c30f8d7d026a174402a80511486271404c8515118a1f942a28385017226621dbc7cf0a2902562fb89c1077e26f416289a1132a025402e87250e46058454888fd0c3e205c6de82bb133a2eec89683b709650b164ca899f0076016c01e805900720efc4ad86f5058a26f4112807b0e121f6c3f387f3139227144d8866b198d1c2630f833113311bd61628161006a26f430c89a50e1205ae4bd809e812b09ac4ca405d80ba04ac1df807b00ee01f42d78095134a17dc4e087370c3e1bd44de82250c321eec6da816b04c604dc47f875b0c021e94256839121fe38ea3ddc61f0b5e01ec03e8855051a20fc47a86f30dde1e943348b270ba612b453f46f58bee2704162c99504e7060452a409584e6017453986210b5e04ac04a89c10e6e1804050809e812b26f431085af0c2e0254450807b00ee18042fd81370d3205ac8f98e3a84e7027c53989bd0c4201742d783bf00f601f41c58ddb03c219a477b827313820894026897f072e38243d2826308fa032437889ad023223d4478899510d20cbc43a8c9913921f3c3c882c5138909ce6ed866914e626f41d2805d025600ec02d803d00b200e41df895b00f601f430b8a8904e60a3447a86f5012b1eec3e487c7012a2712139c07b00ee36d40b5826304e604dc4cc89a1060a0962544cddb0cd226f403d871d0e7640e44e489b1034615546624a73951227040c089c514e62ce6310804d072e1be46ed4a899512027a565c0df011d2a262d7887d151101764ca805d133f1cb44e04095934225a44d8405d80ba19a4565405d877e290c4e28181044a26f439b899500f601dc03c807d0c3e267c4d887e518ca38dc0fd88b9095a269413189a90c32025402e499f948627140c089bd0e6e2ce43e6899f13412ce652189c5030226f41df8099135a1cdc01d805b007a016401c895b152223c447d832f183a187c4b0854f139234cc256821296571f143d68b2a959716bc7174aa98f6e1f345954a918dca089403d807d0de238ec33486071b812a2639489c494ff0de472a4a738e5e26a2532c3970d9614ca52ac73113890efe1df89c514871cc44ca48678cee))) (q (ReplayFast.packedGroup 6 0x19a45a18689126e27e44fd846112c227bc50084fb01b627a45c2833713d513ee04f838b06521cb43a184a7008e1c7439280c9139a06b414389e913ee13de0a9825c899f1f2c4658f6902b5131e1c686930851131645d8883020a37d431d8338866f09d4082863b066e0af419c449f8336067437a42998a1a0bdc14c819b0b01126e14984e3098510be082800e883711545c94335820a09d419a84ce82b71cb41ec815b083610bc04f847d0a5a141c05585010a9a126c1c690288937001c500809f0a5a1dbc3d28785057241147dd89ed235e27ac1798d92885f1cb44f9441b82b61cb44f9872d0e860f6404f800708fa14b4280850716861a5400686891956036c2638cd11d4e164c1c585c7070a40bc85043fb8d4610bc3be891f123a2f8c47185e1086633fa1d7c0c512710b6e2d784f680d3089403440f98d3244f405dc73f075d025e31c80ef008f339c023408f8472002c18888bc81173c9c253406980d22a32013c0c300de11f4047808b004e12cc24d8e6b056e1c6c7d38df3012e0fec27e841b023213da04bc0c3056239ac1f78ea10a32015a013c0bb012e2b2401381ab1f4d02ee1c285b3002a023c04580c3017603e460d40bb83c2173405d40f9802a01b423e8fa7036e37cc253893107d63eec07382db05d9023e061806d08fa02dc031808f1f4e306c6f980f904be129c24d83eb07ee015c0db80e71261126e031810b09f9097e23e8385021640fa047c0b7018611f404783850966042c12f8e6a811f11f405b80630186023c735872303c218dc05dc58b0bb2078c05d408f800e1594061847d01f20c445b384c50a5a187c31a862f1f9e2bcc8518a168117030c07c8c1b08fa022c04784c5020e11f407c80c31836022c04784a516ce159424d408f818603e460d847d1582097c1c2809709660c74047449b8932062c26e408b818603e45b38c1b08fa127c262810708fa030c60d8b67093e131424d852f1e4e3d3c045810b0bda2bca262c06f03c2145c2d9865a853f1a9490b411d851248947dd82df100a04743d2876b026a1734406822f80d648943b4876b1f761a142e989390706031208eca2b100a48943b48fbb023a2854117829f082e13fc2e9912d020d0a7e402811d1f7648943b48df1151a08fc11784c5053e045c3b591410a01131617092250ed20b7c7dd87a5000e2a6c2a684fb225a2a140838cc10ba61e9c48f838d14a220647fc8a60845f20140978119047e0b7491287690ed60b7c7dd8007056e131418783e7045e141422885610886419c72e8712901b001c54d87210e4616c42d785b3023a2a3454280c50d56141c28183d907ce15343be891d11c6194450a8197168a0ada402d2250ed61da427b85b10b5e16cc2da8107018a24e42ed4803813e1e14838480194f646142a7800714dd1eee5498a8d13fa3ae43d5c84704951ea623e8ae280c31f5418180608eef1a8c646475d8b2a027a39ccf6b13dd19ee6b586370cf51cde39b853f19462cd434a87708e6f40843b747358b021432388c9f3156a27ba384c2b500410c3618689d913ba278461889d4861b27843d489e4807300e4186432780720c9a10ac03904291bd601c88048bd300e42f446a7807220321c9c03907250ed601c83b48d4300e457f469d8072200231ec039103918ee01c8e7c85ab00e416a42fb80720bea316c039158d17de01c8eac85af00e416b40a580720292057c039015d174601c8e7685ef00e417b45b7807235c22cbc0391571160601c88028aa700e441140438072010a2a5c039103d14ce01c8acc8a1b00e440d44d7807234b2261c03916d912d65118a3688334194540860b149902de39a81f90e721cdc70a8419142e060450986a3096a0084261911b016e07ec6578925102e446c2ce44c38e6a07e439c8419142e060450984c322aa1ed44b48a0c89871ce439a81f91416156c70a8419142e0604509873722c6247c40c8be3098628343f28965140e0e643058ff916222d2c50444c38e72282c20c8a1703021cd40fc855b0e6e458c48f88191c2a25544b28a06896b1ce420c8a170e6a07e40c08a13096a1e948aa87b505ba080c50644b58e72106450b81811426385439a81f9013e1a9c3868a07141a1f0c8de44198e7242aa1dcc61308610dfe291809c845730a452441fb941a28143e687c51426060450b410f80a2043a0e8c1f503a106864a787770456328a077cdcf01ab04cc65140bf8fde16c42ba8eb30e1e11a4553865e816f1f9443640958f6a1df203ec20713e901e630385d280ef06cc0d580bf016a0fb402b405d80da01bc3ca80f480b71fac698809e80b329b40c08a6e807b016431585b70d9600f449a8f05005e1cdc3d290bd165e34fc077817a80b318ac2db86cb007a24d450b86cb0b6e24d40038a0b005e18ac3658f050b6e24d439b85fb0722001c3e18a05141a144408284bb0b0602dc465403d8e6e17ec2a580d4807728dc9268a78807310644d685f7138207ec04e803909a6068201cc5f7138207ec20c89ad013a01dc4e28b3708fa0ee402c803b00b600e401e8b8f00ba264403c807d1362025425d916f16f60dfc46389b9065e254434c86a3137a1c444d082f31332267439c8cf8883301dc4e283b900b200ec02d8039007a07ec5c785f7138201744c88079083226c428884bb13322f4c4d28e25013d10662fb89c1096a) (q (ReplayFast.packedGroup 6 0x374c49987a50ea21f5c54e90990956206448f87bc86c716bc05b8607013e2c9c1b1853b0d162ce425c83850aae15942e185fd1a9215f42d285c582a6285a2d2c09f0192128c09a8d1501be16a450b457d80a217140ec8b068acb027c59384b9070a2ce405b85af0df21b146cd8d55022e308c06487168aaf027c59384b9070a2ce45298c7718ae02dc29d87a513ca27fc26784fb0d32024454e8a7d10864264265892d106a1df227dcd9b0b5e170c2fe8117026a076465344cf964e16bc05b809f10a21be468b85fd02a625aa25cc5af016e1f621b1c9e50b5e181c04f8a950c32294c1c581eb0316175c6be896f06c612a4214911d1e4d10a6815847d14e20e5c34c87250b5e07ac54a8b270f4a27fc05b8e4d0d96169453280e701b632641af82b5124a290486090ef14590d8e2d781eb0a6a299477b400f8e86003c838433794a629f426484df0a72450c81d86c10722170a18cc31911450a56529870b10a5056e05686a681e3176471185da80a716c48f785d8801f056c396874307b2027c0078053071627d429b8bd909a21c8423f8ce7095221f44b489cd01fa149c4fd8dc513da2e1c0788219140232644248893123a1154334885f098e0d8c3ba4053801e1cb404f89f50a6e014c3ba872d013e003c4fa853700a637a44fc8f49140227bc49b833716861a2406689fb1b8a185414a8969145d0a6642f886f11c60a6432642958f5e056c13a87451212240456a832f088e2dbc35340538e5a27bc49b833702b60ae40298669168619fc3448769019a0b944fc89fb13da0f741ed86150f9209d43a289091202243456a8ae7065e205c0bf8961140218ec39d8bf480a71cb404f800f13ea3f34500853702b61d0c1ec89691dd21dbc4f689fb170e09d430a87451206240442f832f00a63eec4f58295235d014e04f838d0852167c04f838d00aa014c65c846d895210ce79380c886c71cb404f800f13ea3f34500815b1f7615f44f5829589ca0ae459a8dbb05290cde3a184c0801f12e400740a788c21854490892315aa307437581c717f235fc3398513008623b2051c2410bb1003e1ec809f02b6153c053881916d22f8c39683370aae28043d8846d13f6133c1b184330b5e376c4f786150e8a003c34c865f1b89003e3d8877d12463074051800e88671cb404f89f7155a371c3a285e304c604dc4f482570eea0cfc39b43638e5a11b44fd815b0a9e029c40c8b69066e155c50087b1126e0f6404f84ab06c610cc5f1850b194606fc27d89f7155a359c48e892310de307427485830afe033c202869c89f7153c04f85af1bb627bc74d88c7065e2f1c3be8c4113f111b604f89130e5a056c2a780a710322da419b855714021ec41ec809f09560e444d3846d0eea328c27d89f71ed627bc31880ef139a03c484b44fb8e5a027c6cd84fb0266186c4e6446d8e5a28043d8815b0a9e0f6404f85650afa0e34214868b08da1ce44fb457d85721cb44f68a01126e056c26f8fbb13d646c4179891d10be21bc14a829309c6065c26189f90b6222922b2c2b913da280449b809f0a1614fc3b58fbb169627ac8d889f905e624742b0c85f10de130c14945578e5a027c28c84cf13f62ec45d78ca303be366c4fb8f6b13de14be3188dce8a33027c3ea8b330ee2145e29f8b34899f1f1c25583910e5a027c2678ddb09f613fe30a89ee899f1cb44f687c70dca145a19bc3d9013e056c2a780a7103212ac1c889a708662da45f1872d16861a4c33f8689019a27ec3e3851905722cd4170852f066e13fc267452f8e5a27ac4f689fb13f224dc0ad8a011b8a46c4179891d10be21bc471829905251466396868913f61f1c33f89f9013e2d0c2a080cd0cd224dc1ec815b0a9e029c40c84ab0722269c2198b690af21d0c28c8a011b8a258448e885f10de238c3268197053227ac7db84b3055e1ff417e89e885330f6c1ea84c309c60a6228cc72d13f6027c2a087730faa27b427f8517955a2ac227fc5410b5e1cec27d860701e2185430089cd13de051c68b804689f71d0c84b874515662aaa267c9f7155a178c3a289e9026e098c39e80b904b90cde34c88f70b5e1cec2fd86070c46425a053c15b0a9e1cb404f891f014e28bc19b8b430cfe1a242a082e513f227ec3e38bc717e6280219bc3d902b6153c48f809f014e28bc46588710e5a0cdc15c82dd166a27ac1c6853f08522ccc22a8a010f623b543be84e30d320a5c0cb86490cc627e219bc15b123e027c0538a2f11961cb43fc89fb066e1f1c4f78ddb13ee359c7488a00866f153c39689fb0f8e3a6c2858b331bd228046e2877c814f0cdc0ad84cf0a26101c28587cb0652247c2a7872d07b2027c27d80a7175e46c45008fbb0efa1a2c34c850503c9029e267850b080e056c289833709f6153c39683d9013e27ec05389ef1bb610d447b872d013e0e2c15c850b0f960ca446584ff008e18e46e78241083648e227fc7cb065223d444189cd04d215f221ac38b0b622b7c07e40a7923e056c2a7872d07b213fc21a855707ba029c50089f9148a27da27fc615126e23d41ec84ff0d421a6432289f90a0b16c432f44fb8e5a24dc3e588f502b619a45a1867f0d12039c4fc89fb07ba13ec27f89ee866f056c2678513080e142c3e588cb0a9e1cb46f4877513f20f7408283370b0d13fe47a86150c762e9219bcde90f96247c47a88830e5a) (ReplayFast.packedGroup 6 0x6041ec82a31a461bc4112802b0efa087413e823916a6247c012819110d22f8c0bf814501922c3c2d9802d098a1dd406acfbb071a129c048826706a500b611c8b430d2a1da401680671d7500ae0b1818107b2181c05b86f1044a0ecc04f88b900e60a8c691856f0d8a38044b881f9006e1ba4375875b123a24844718ad51fbe00ac3908725019211fc0c9812f0756151c2eb85d5071a19a43b4847b0832114c3268143032e0172015c09f00c600ac5a187671a3100ae031809f0dfe00ac25080d50bb500ae2d78723071a17247dd877519461c0c0af802b01e91c0e89a90cc8dff027c2e98727070a12ca378c09f0b6219fc2e989bb070a03246a342a3816e027c23e852d013237cc283832b054637a2374c09f02c6181c05b88b9141a181c0b18073076607e404f80b7117238044b88d230dd6249440b8923183a13ec37489e88dd702dc04f818122c634042d781930cfe087c2e946e9813e058c30380b71172348c0fc8181142612b400086e88d8b027c0b18607016e22e40398e01076625c40fc84fb030232ac5a58d751a46340448e8923124a217c60e88171056186e4b881f9004246744f48a0d142637848768a0b09c63a6a1d9c16300e613ec05b809f0c0e22e40c080070f9e084c5a587571aea20ac11282630042284c30d86691686033450687c307651a9605b857100164434551461b813e1dbc262cca3093248da1d9c9e9057612b43e6893b1422282c08283dd07b6131431d88190b52281c1d984aa8b531e4c2c344fb816e38040c08a3d1462182c51c84fb03f21f3c6ba8a0489f72de45024073813e058c30380b7030213ec1948b250fce01cc1478a130b5235da27dc09f02c6181c05b88b9030200d44bd920509f6166c2d78127044a026430d869d11fe1d6c3d287cf0b1e07e4691855d0efa123c4928817043e1a865bb80208d3b06042d7809f016e22e401a897b050219142c7824f0e4d186e30d89d28d1f12a42528ca31d460322342c53f0d1e0e1c5504649829a35521b1ca7b0a9a15445e18a6e82c70d8c0b190528c8b1cfc064815305b10456464886f022a13a22bbc00f1429064e38e81470191058e1b181630c8a027c39889ed0c92196c4fa87c5020a15dc25684d513de081c4f48be903261a142c185870a1614441d989f30956206448f8951235e1a6432e80bb1e5d1a1646588c710320cbc7b5895113ee1a6405d415d8e62081c04f80b713da04143e2876115f613c42c189e913e6231c11c847d02ba0cbc1958c5d12a216bc797465b816e134c29d4649813e058c1b187310c8a19242698b5313d11926510873113da27d43248a01000e27cc28884bb09e3027c08282070b0627a44658e25103227bc4aa84ab09e227da324c7790ff61bfa322c09f016e1cc4303827f249a20a44f789fb0c1627dc4f4818f829a1fdc72c416386c61cc4303809f031e13540b1859b09171db44f44163813e063c26983630e62058c4f687c513e9058e04f818f09aa0d8c398848b02c6166c04f84d5016e1cc430387d7139a27bc30989f70b5e163c360855d0b860e14499448b831e0d8c398864513da027c39884ad09aa134c4e680b70c0e27d44f789e9040e184c082845b13ee00842d7858f0472204c2ae815313e60e1424e848f091614441c885831816334a267c4cf1491191604f84d50971186e51886191479063e05b83630e62181c04f87550f4a063c017835f0a7607e430d838b111e27344fd89ed13e6183410c89f71bb60e5c33486991932248456a86f108aa495a30dc18f016e14ec1b184b98e62166a0c7c3630e620f640c784b90b3516a630c89ce89f729244ed861914f112e61ec8363031e1cc425c44cf8c2629d225cc09f0c0e02dc25c8385071a27344f7861313ee16bc26785650b8617f46a4857d00ae13ec064815313d113ee04f84a301be27a40a985a8899f02dc3aa87f113da27bc4fa89cd013e31dc0c983850eb6098c3d284cf09f61a640488105099600cc0548831065e081c3be44b98c0e02dc3aa859b139a27bc25c85ed8c2627da2cdc9cd13de18644fd418f8e62027c0c789f71672142601a83cc831f1cc430389f5139a027c1c580b70eb6177430689fb0a12063c73c8fe313d114263988c77140202dc42b89ed139a027c1c5847d1b9a3e04252898d1f4e1c8c2d985b5010e21442848dcf0a9a25bc0ef845b0e110d8e303800f07b2027c54c80b706c62a1c2f687550f4a166c4f286130c1a294c54a838b1fb61fbc42b8e07153a29f486a861b08fa37347c084a50a1616cc2da80870a12153401a88430fc60f5a30dc09f14a60e2c0078a99016e1d543f7893d031f027c1c58dcd1f0226342da88510a92063c6e745ed801e2a641b18a87013e13542698a530e16184c30589e5152a285c2e6c0b7249a29f404f827d17d22a74494909910660bbc8608c0d04720324195884f151d0d8e0078a990c0e0d8c2abc00f1532155c2d2c195142d155e50b809f09aa0ea401b85af04fa24d40a68ab3089e2bc446a43a9806e16bc50b8bc9126a1c0c795417b8b5e02dc45b87d70d82286c2e1844102f5051e0a38df686c716bc05b8607013e27941b184d509a6294c2c786190aba2a541c2849d091e0ea42e2848b912216bc05b8b7516a202e46e980b304b621443a8848a8753027c26a84d314fa12b405b8391075201c42e281570172))))) (q (q (q (ReplayFast.packedGroup 6 0x258414c891c80cf16bc1c28497205d00ae4b48a7b013e244c549838b071a124c5288193166a37a43ba89e30ee62a3433481bb0faa2a6a004c00f016e353a001c00f013e181c0b1802b00e62d0c34485411526021c0018067150a00241c58a510c32278c6a781468013003c015816300e61a245498b43013e1504043800300ce2a1400487690c0e175c097811b022e04640c884af056a036c05a84a70e3a16641544191801e058c039867f0d1200ac5a1809f0a82021c30385d703222a6c0348003022600243d28a8d0d2a19a41ec8a2b155e29bc1ef83dd19322474471864d03ef066c01c4191801e00ac001812f13c6046408b811b0256058c039868915262d0c04f8541010e019c54280090ed21e9433f8a8d019a19a44fe89630c0e001c3ea873b14de28fc2fe82190d321e441578a2b0576104435383d5033223844104067813e182c3068a511996278a001c16300e600243b48b43013e1504007802b0322000c515806706b1073e06384dc8007003c015816300e62d0c04f8541010e1a24549867f151a181c00186990d362a1450a8143813e032405d8c53205d000e007802b13fa00240b181910faa28fc15d80730cfe2a340038a6f07b60f7404f80c91686150404386891526033433489630c0e000c1788a150c761a9c39e83d503321c9c47481cf017204ac6764003801e00ac4fe800902c606443ea8a3f057601cc33f8a8d0cd2000c3268efd0525000e007802b02c601cc33f8a8d0322001c53783db013e2d0c0a181990005064604f800f02c600ac0398b430cfe050c06480090f4a1a245498a8d0a8227f44b183d9153601a40fb8a3f032228ac15d82f31b1214ac055891d0a0e217c4718a6f05260f541ed819d0c590646007802b02c601cc3448a93013e00243fe8bd914a2182c5428b430a82021c0c841f7801e058c039867f0d1201a404f80c900121da43d2802b15262a345a1854107b21fb453d8363178e247449188e3183a07dc5158c2500cf027c06480db1ece019a0fbc00f0056058c039867f151a19a4326809f1686050c00487a50d122a4c2a083d905120f54001840707b61014537857f095a46da0a1ca8d0a820d741ef89e714dd000e0b1807316860334007802b12c6152c33f80031519002603981631686027c2a08087001e00ac3448a930cfe2a343498607195629bc1ef83db00120e2c1c28a510c16186454289e303ee050a1d9cb350ee507de7db8a2b013e32ac53789fd02261dcc59a817f0e76051a0bfca3f15262a344b18a9b170e01a446d8d89123a18b447183d48013058c04f80731686150400480e70ee5002603981631686027c2a080870c0e175c007802b0d26129c38e872501921dcc0978117166a002450a4087813e1c842d985b50b8e2dca039c02b02c6181c007809f00e6021c5ae876f1dd214fc65181df03b6373c4a740878c0e2a4c48a8607013e16bc3b78771150a328c30581df1b9e2942039c02b02c6181c007809f02fe07dc2d78a8500e62a4c305860d14a203bc4f14073801e00ac0fb85b1151a021c515809f02c605fc29b8a7b0a5a29bc3b5807313f907de007802b010e28ac04f816302fe14dc53d852d14de1dac65189fd0c0e0f640f585d514a247bc0998a8d13c61864549807392262ec451f8a9b057601ca043c09f0c0e058c0bf8ca3063a0324007802b0ed615043d283d924b62a3404381eb0baa294409989e30c262a140c8d12d1429021e04f853714f6181c651831d0a5a29bc28585af150a021c6e78a510c162a4c5d88a9b0aa2204408ac91f10323daa043c5af150a16cc391809f019229ec2e4813303a6278c15a860d010e2a4c2528913095a200451f811517d505fe3d2800f005627f40b1860707b2027c0bf877505723eec16e811d071a131c51f8a6f0ba6176c22a87210256129c2508091095a167c53d8267020a092c4358c1d0b0e13842c4417f82c6181c1ec817f0b6247bc654417f801e00ac51587a513fa058c1ec809f151a1dd40bf87210b5e2a140c88a6f000e141c8a28a9b01563a9c355838d1b122cd451f4191801e00ac0bf85b50e42027c0b187750c0e064425385db0482077c19f81350dc628520c8c00f005605fc2d78a85013e058c546877505720e2c1c68a51166a182c51f8a93175e1fa454d807314f505fe04f8163001e00ac5468775057228ac3d289fd12c6181c0f585d50ba629441c688c5166a037451f903f14de05fc53d8fcd0fd22a6c549806905e6156c4b08d89123a138c2b0417f801e00ac51f809f070a058c0398a9b0fa22a4c3058619150a278c0978143819246ca039c00f005628ac4b182f30082154448e885f10de126c87e402b82c6181c04f8073005613541478ce71b9a1d9c077402b82c602dc0398e01013e181c45c818109f60ecc0fc8971005600840a1867f044a236c49288171bc205fc2568b53096e28320bfc09f02c6181c05b88b9076607e4015802100e638044b884fb0302050c33f822511b6249440b8de11246307448e885f123e206404c8d23006e186c0b3827d09da057e2d78bc903ee00920a1c02b0042027c0b18607016e22e40398e01076625c40fc84fb03020f641518d231c1e247c48e8923124a206442f8c1d102e378430d809f16a612b40b384ed0b5e2dac57a402b8d8a027c0b18607016e22e40398e01076625c40fc84fb006e) (q (ReplayFast.packedGroup 6 0x24310861d1526142c04f90710a6e188c09087a5028616bc8d94143801e29ec52883d9013e269c1c88b3d1002358a067c00f14f62a34549896300060f6404f806906c62df43be891d124221bc56a84e91bca033c3534121813e41c42a08b43194616bc3b881df01e20e14090412d801e019c004861d1526188c4f185af13fa41c41ec809f0cfe2d2c07e8a450cbe1e941c6838515361a6407a8de90243124c8d940f5966a3eec51f8a2b05e642d46ab40a1813e1dc428b876e80cf187c004402b9a3a00bc85e400980ce00ac0048003013e16bc07a8a33005e0d7c2698ecb1a3a048439885571482084c096858f01421714587412d813e134c7658d81005e07e42d78981111e0e5c334898f0d32224a090c0670056027c07a8a3309a63b2c6c0802f00120d7c68e81f90b5e000c4f681211302223c1cb82c50cd2263c34c889304250486015809f00ce03d451984d30b5e00244f48b530203191438b858f070a157207ac0670b5e002404f80f5131e11f4393802b0202058c050c09f014216bc2ae838502860574630410180ce16bc015800907b2027c61081211672163c6fb8d5502022c3c4e390950df235d2090c0670b5e0024300859901ea15e401583d9013e04842ab873113e6001c23e8abd0b2a3e9c86b81e0824316bc0c8809e81eb15e403385af0056002404f80f51032048409681910056019c09085af013e02842ae838520a2057604f81518c8a1c5a0a1c07100da33ca096c09f1672137c2bc85af0b1e15740968a530a7212dc25583911aa208142b28b6b091e3184393412d813e2ce43988511091627bc4f68207096e1f1425583911aa21a643608c3903f104862bc80670056002404f812d167249340bd83a912520482096c5790aae109c090c7310a2212ec27889e9031e27b2080c09f0b5e2ce41d481930e6244b44f440f589be019c2d7802b0012027c46588f5122e247c0a180a1020203d40c986ff043e19a42eb817511fe33f43d284ad024249341d4815d0a221d92090c5571b021cc42888e9b13dd03d61ec802b00ce027c05085790b5e0024001855d0426087c0648645091e045c0a8811f0eaa17543d2866901ea360409087db10161a645808028824307e4691920b044a048207ac09f070a12cc2d78c570aca31dc5838d5101ea435c06e882f056d0406033802b013e050c48f88cb0b5e002401081630aba0404398812d1b02122c4f6804103f231dc3eb8b3b06b62dac87488a8825b027c050873113de14443e08e9a8203019c2d7802b0286058c2ae83790426247c47a89ff036a360403385790056027c0508a531616259c09b85af00060f6413580330996367c44e883b107a05b40b7812b049204b410785d5125a19a408086a7151e1a0c4d186670d321b2c5b18164836b16bc2ae8021036a0a266e98a16836b16bc04f8a41008207e463b88b716d60a020b1c14d2156155a0a1c067005600240da81630286084e4f281c58e6227320a1c021123e16bc61081430d32245c47a88e50af2000c0e28557084e36043988511126e27e47b7888d0eca0f6c1ea864d23460b240cd863c838b15e49268ec512522c8c0fc41638012019c01585af18421a6448f84df0af2027c1448163038a2ce49268ec5032624a40fc912d12b1071648f85af1842050c34c891711ea232c2bc80030aae109c6c087310a2224dc10389f91ede1d9425d884507b6468c0e284f105a906d6004802b0af205840b141438d3215e462a86cb0285058e2d7809f02c60646284858e82c716bc04f8b390b1d050e0fc8551024307e45b1877c816b1f9c14040678056060400483d9013e16bc151806707160e1403980b50e4a032424782d90326054408f82130eaa045c4a481f90f4a1f9c2ea822512b21da4492898501ea205c1bd8020816b027c2d7806707160e14039802b001202d42a08ca309322d0c3aa875b0baa1f9c0998280816b027c033838d0b5e00ac46280b50fce250a05ac3d9013e16bc033838b070a01cc1c688c5019a00ac004821f0e4e0a8c45c8d550242050c334867f03f606041128a13016a1f3c3b982b9141a2814407800312762844505810507b60f7431d8c4e8287027c1c688c500a20a8c0c081b5076e02d60fc8d23113d019e1ec802b054616bc04f8009117206042e981e10bae2d0c349867f1946089405a81430e4e129c4c68067079212b44d3877307221e943e7892b03f1050e2d78725019211fc09781171aaa31446ea8280816b027c45c8181016a191440a857a816b2c9404f85af03c2328c0c08e09205e3ac401b89a71afa050c1d3827d029a2352015c00f07b2027c83889fd0b5e00ac51f80b50ba607842eb8b430d2619fc3448ca3025615dc0b1902f094e263489680c701220f24515877309ba0aec3d282670a4e2a6c17987ba82c715dc2d780b5013e175c0158725019204bc0a982871f2d02d600785af20e2027c1c58385142a01ce322902e80cf027c2e981e10bae2d0c651811b16e500ae00785af20e2027c50a8067070a00ac817406780ce003c50a9071013e244c2d785d303c23aa45a1867f194629bc1728a8d094e0f7c1ee8773019219143ea81130dbe079c01c4067801e285483889691002027c4898a930b5e258c1ec80670ba607843348b430d2619fc6518603019a0b945468cdf0ee628ac55787a50faa29bc54d83dd00d2) (ReplayFast.packedGroup 6 0x1da40c88a8d07be1a6c0ad82e7037e077c28681b514a2373c31c8f4113c506d60078009150a03d483887d115261da48598191801e41c40048a8500060f6404f818f8b6210d432f876314a1056e0738513001e258c001809f17f60e64528804702da278c33790410d4d04c60078a2b026603d44fe907100ce29bc0048a8512c6000c04f8b4b151a058c51f814302ca056c274850b0ede19a45a18689019a038c0738a930d3604c453d816d02ff29445d3812111e505b60078a3f0006027c02389e304da0a2a098c00f013e2d2c546813113c6011c4e18a5082b741c400780f502c6059464f809f16962a340048a850a9a056c29b8c3b1f9a015c34480e31526169c4e184d114a1059604f877112961dca0b1c09f02bb14645a185411285050e45f885b07ba0f7c00782bb21da0a5c178819d007104ce007907100ce29bc0048a8512c6027c3d2882b169628ac54683df07ba04cc3b8876f0572142c65181bf0286235c09e815d09d222fc42d8297033a07da0aec09f01ea41c40998fcd02b7003c400413d87b60f7c001862d015a1a9c357813c8287027c83887a5001e04cc3b78ca3037e142c07a8519147e1dc415c8fcd14f6019c5378b4b151a20ac515896310be04fe09f8293052e0bc40ad413f90de153c2614133801e027c83887a516962a344158a2b00ce29bc0048a8512c619a45a18689019a1504549877301c6039c1728fe90262278c0238a511386048446b4131801e027c51f8b4b151a1a6c4b180030432048446b88f307721bbc52884551641048634d88e307aa19340cd86a681eb41c404f80f50f4a04745a186930d1215041d98b86823b1e9404f876f014214dc3d940f5801e2a6c0338a6f00122a1400183d901ea2944099800f20e2019c5378009150a000c33f812081eb003c08e89e3153641c40338a6f00122a144b183d9013e0e2c07e8a8d07ba0f6c35580f502621dd45a18689019a2a4c10a8d6682630f741ef800f12c6000c04f853714f6154426b8c4481eb04740078a9b13fa41c40338a6f0012000c04f814301ea21f431885b51b1a373a07ac00f000600240338a6f20e227f454d8143150a0f6408e809f071603f454686ab13c62a4c07a853f098e1dbc232846b10021ff423b8c45079604dc6e68abf142a1c74650411d801e2a6c4fe907100ce29bc0048a8512c6000c1ec809f023a050c098813f0716339c31c80ef012e10d42508bd906c6373c54684ad14f61df41e483df07ba0f6c48f89211246131c3428be315aa307422a8a93038e0c9a0a1c9630cd22d0c33f8689019a0b841728a8d227a2a4c5158a3f07ba0f6c6c4863b09ca331209fc00f14a22a6c0338a6f00122a1400183d902672f94098c6990d561414546412d8a7e328c3b58c1e823b003c54d907100ce29bc0048a850006027c08e8a51025a142c6518537026604c43198ca909de2a32098c00f153629ec2a88777152504b6007811d14a22a6c838806714de002454280030eea37a4090c689227a2f9208ec161001e2a6c838806714de0024542896300060f6404f8ce717b20d8c07787751bd21dcc3348b430d122a3489e87410ffa033454983db188a331448e832903d2238c31e81c10c9903be31c8541168603ba089c03f0ee9036e3518892819f015456d406780ce41c204dc00d068d019e1ec809f08fa14b4280854d0a0e003c0038a9b0012041c542800319561e9404d84a3094e164c1c5838d14f629440338a2b019e19a433f86890e8201a43648a92819f027c65587a513fa02ac29680071536200c82280dd147e23146c485b10d562a32033c52d08fa39c4033409b88fa14b4283914501b6019e08e8b430f09002600783d9013e002403390710b5e026c537847d0a5a2b046f985071d4e09548968cd08137003c03380090c3a2a4c31189e30c422944838800307b2027c0968a8d0242026c06480cf022629ec0988519147e118c09f4131813e03242d78b430b96128425381cf1a2d044e04f81131f99033e04f809b01920484096800f00ce002430e8a930c46278c4fe907100060f6454d8069019e25a40988a3f0432212444984550cd2131c07a8774819f003c00480670c3a04b454d8069013e026c0648121151a0f6c1ee8a930c46278c3108a5120e2258c00183d914f60d8c23087b5178e2474490885f15aa360c0e38669019e1dd4833851309c60ae451582f721f9026e00780670b5e41c404f8015013646ca098c969013e1e945c3876f0227149c2e584a6813704840968009001e019c30e89fd20e2027c38e87250262044c3d2876f0ee62d0c1728fe9170e28542f5809a8227019c0078a15001e019c004861d152618845289071028625a453d8461022604b454683dd07be188c4f1800302ba2a6c0348849041e00e20aec30912e9050e004806720e2003c4fe81210262027c392871d022604b4546861d1526188c4f1862114a216bc0018a3f028617ac0ae809b14f62cf4400813f11ea20642558391003a16aa0aec00f00ce002430e8a930c46278c51f8219024204b454683db07be27f4838800307b2027c54d817f00d22124515889308aa19a42638fbc813716bc04f87d3049a3f3441581b90135050e0078067142904fe10c813f072904c6392871d0b5e027c34a81310eea075409485eb03ad04860339071013e328c09080c909263a8a090c067001e))) (q (ReplayFast.packedGroup 6 0x7e400480030c6a18dc3a790a1232e006c4f08a4f07722a0a00dc0091db2019c11280b700060f6404f85c10bc2178c3488391026e099410c8395003604ec4d380f50de625f412c82ef08cd04fe0b287e70f4a0a8c04f80af1a4607e40c085b10cfe37a48e0865f0cca328c34c844f035206ac3be89a7019200844928717195a205c4f48a13141a2b5c5024125815a0f6403382a3013e02bc6918181016e00240018125027e0284007867f0285003e88c809f00ce13542568d2303f20024001800f044a423c3a0891f1242248c5f18ad5183a3b648cb82d109da22bc1ef83dd07b6111c000832681431f9c050413f813e135425680af03f2060431b874d10562d2c01090a1211e04fc050d01f014104fe88c8111123e249440c8be3102e1cac7088ed8824b0ae405683d900ce0a8c04f80af1a4607e405b813f02b618dc0b185b116963f4c8b280fd0cbe19943d2874f071a1a640cb81250efa3eec587891d0042217c5af919d0525058e033815b0c6a02b41ec82a3013e02bc69181f90302002400182252142058c29f8b351f764464088891f124a2f8c40b8ed90d42465a0b1c1810c6a027c05790a1044a04fc0fc83e322321d0448f892517c6205c76c9197013e1a847dd82e1071a11b4250415b80ce04fc05683d90546027c0578d2303f2060405b800900061d543d287e70ed6050c112815b0e82428448f892517c6205c76c91970d423eec1c684a10e42174a0adce090e4207aa0a1c5b122ca199465486f1132504fe05b809f1eee1da43aa40af816e2eda056c3d900ce0a8c04f802f0f9e04cc147882b169602b44fa8a671492019c017800914ea28dc0c08225004202dc001840b05de10c446b885f078a3c5a056c0670f9e059415c8181013e2d2c112882b00420a3c099802f07b20a8c05b8009015a19a420582ef026221dc6ba8381027e0c94057854f14d104fe1c08067044a0024001813f015e3c5c52740af800602bc1158a31149a0a2c4ea40af88c202bc83d8ac4827f292c4fb841d150504c605b802f08161f3c0c086a5179a0d2a056c0670f9e060404f8b4b044a0a3c09983d9054600243b7850b015a28e45348a4b15060614090c9dd1aea283a056c0670f9e02b43b740f58486284a056c0030012019c1ec82a3005e1f3c099809f051e2d2c415802102ca0ae428580ad194606fc0c08225016e102c17780af148e27bc4a38a310a9e16dc5f1813d09d2210487640af800610c41cc84b711ae30d442f8325096a0a4c23087cd0c8e2b12056c181044a29ac5268a810a9e0da2033c009001e0f6404f8a8500ce29bc83880f5015e237441680ad151a19fc21a8fcd14a2255453d40ad801e41c407a813117de2a4c05788d700ce29bc0048a8512c6027c0568a7b0fa63f344158669168628ac0668120815b003c0048a8520e203d40578133147e019c53788dd105a02b44aa8a5082671f540b140ad801e41c40988009150a03d45f78a930d36019c53783db07ba02bc5f188f50266258c00180ad0cd22d0c37680cd0c7502b6007809f0716019c53780ad09c6144c09890710eea0ae40078009150a03d45f78a930d3604cc00180af17c623d4223806714de0f6c1ee88d710be258c1ec86a70c760a7c379864708aa0a5c91c8a2a815b027c09890710eea0ae40078009150a03d45f78a930d3604cc00180af17c623d4223857910020e2c46e8c1d11ae21bc0338a6f12c60f6427480ad145648e422a86f30b0a084408186a6815b02b40a185b6826302bc5f188f511be205c41e88dd105a04cc07a800f13fa41c40338a6f00122a1404f85410a6e2d0c53d8519147e04c4546813f15261a6c4aa8a5101de278c10c815b0a6e29ec08182cd08be0ce4528826501de278a0adc69b07b60f740078a3f013e14dc53d8ca3037e258c00183b50c761a9c52880ef13c609b409d8169048e35e209fc00f00ce29bc0988a8d20e203d404f85411686146451f853714f6328c0df850b015e235c42f89630fa22d7441582b9027e28aa0a1c2f10d4d04c6007907101ea027c2a08b430a3228fc29b8a7b0a1602bc46e8c1d00ce29bc1ec8b4b086a1f445288e87152502be007907100ce29bc0048a8512c6000c1ec809f028628ac09880af0a82328c5a181bf027a05fa057c00f028628ac0338a6f0262138c272813301ea1de44fe907100122a144b1800302da2a341ee813d03320b0c5f78a9304421a6c33783d5015e23a4478885b088e1bb414981e905f5050e07a800f1a4a003c04f816d151a002454280f520e220ac3e88a9307b2000c5fd8391134e12cc0a189c314a2088409b87d50e4e339c1e0414387b2027c0078009150a03d4838882b0fa22a4c001816d151a2fec1c889a7044204dc38d8ded142904c607a800f13fa41c40338a6f00122a1400183d9013e28ac09887d30faa28fc0ad850b0ece050c0bfc18f1519050e007814282b7003c07a907102621f5451f87d3145627f40338a6f02b605b4546814382862004274416da0e219fc0c8415b801e28ac07a907102621f543e88a930fa629ec099806714de0024542896300060f6404f851302b61dd46f4866916862a34043869b17f60e444d3817f001e28fc4fe8003013e0e2c0b68d17046a0e0414589e282b7003c0338a6f01ea41c43e98a7b0a26101c3e88a930faa28ac09989fd00122a144b18003013e) (q (ReplayFast.packedGroup 6 0x2cfc0508165037e2d8450541bf82ca29a40df8a47014200bc533832914d6282c5ab816914da316c53841578c3e08c459385af016e2cfc1f881af127e055c630855d091e41720eec6f712d906fe05086350462282a050c32901422d5c53640a18142282c624809e81431b940b2874314ce02845388a0b066218d43a34165941609ec47f40a194de02840b24169805e06041848168835f02dc2d7861f0b1d06a623081a2824b2f7405b879b024a2a8a0d1c3e51ed506865a5867a828701c4036857081cb1f543b9877123921f540ee8b430d2a03941ab8a150e7a09e474f411da196068c8844109823a38d4084411d823a2d2c3d2867f1bb604243f381430e5a43cc50089f313ea1cfc2a881a10e4a032432285eb194212046f44143953629ec53785510351047633f8ddb0a5a33ac084816d208a11e41c683e0821319fc6ed85af021206fc05b861f15ea06040a1887b024e2a9c0a38785045e0802084c67f0b5e14dc6f4810900aa014416f81df03aa478416d83851149042629b8de9091a02bc5a5867f0b5e06bc31181e91952174c396812f071a0e1408e80c907922e7c08441af8a6e37a424680af16961e9433f8ddb0b5e06bc303820501e20b6c1c68fbb023a1cb45178a0113de27cc4f5855b097a07dc70742058c0e14dc24680af16961e9433f85cf12de2e343308699040a1cb408eca6f1526047454d420593fa28044f789f3097a32640fbcb2d212d06be33f85af195225244b7847d0cc233ac0d78cb483d319fc6ed85af0c46174c1c2807313d106fe838867f1bb62d2c2d787fd0c3a37f435c88670cbe04644b781d31bbe03246518223037e264a0ebcb351bd105b62d7887d02d9073e39d80710dae0ab20e0c5af1136175208ecde905721de433f811d0b62027c71a855b03522a146b3891f10d230c4528838b09a22b7c6f384a913c604ac04889fd04da092a0dfc5af013e1dd47dd82df05c20e342e985d9094e188c79381348373024412541a9813e414c54c867f1696376c0d4871d0e4a03242408de9142a054c32280831942188c14341a9a0a62a643bc867f023a28540d0c67f0b5e000c04f873f1d6240bc1c285d30bb2188c09a896f00a2077c33080170d32142c702419990de22b20b6c6890fd61a2c30e8b35057e06820adc19b03321a9a043c3791549019e19f825a801f430c54740099a863a6a001c00f20a2019c05b800907b2021c2da823b000615d44dd865f22ca19948f7811f178a020c13d8261024b04943688318810708ec12e4003813e019c05b80871d6211f40d4800f0012000c04181cf02b60894398809f042627bc4fb8d81073205b46248b9482b7019c04f865b0352003c0048003027e019c3178dd30b461f5c0e04083950e294c547870b14e212fc4d781f9005e075c34c80291ba62fa431787d70105021e0d4800f00ce002400183d9013e03240df827b04fa084c0f481b90b66021c0ad802f0cb63604015816d08ea3a3c7258fdd0a460eba0b6c73113de27e44fb8a2713d9056e519813f000e168c1128d810056056c0b681d7950e294c29c8f16827f28cc0fc81f70e62115c543408780ce06fc0dc83d9001206a404f80c903d2003c13e821304f6000c25684d30ea61d4451981c103f2021c09f837903ee1cc454390d50529021e004800f00ce027c26981a9212216cc39180c910a2021c68b8aca8383003c033809f09a628cc256821303520024001800703821cc44f789f7040e3c5c77886990107020c0bf41c1801e263c033809f09a612b40d480090006259c5438a8f03820f741ef84d6827f28cc10985db12de04d402a81df03b2253c84882251b02001c4d9898f004204fc0eb41b984fa027c0648717070a06e43a98d7c83d3027c2d885750e2e197c4d3844f075906fe04f800900ce06a40078003037e18dc5a981cf0b6215d45b585d2839f027c5a984d31466073c84881e90e6207de4f782070fe907a604f8b5309a62a1c529870b0b99073e04f8b5309a628cc2568d750f4a001c5f487db131e08940e781d7950e294c29c8c36839f1cc428884f113d907065438a530a7217920dfc09f0012019c0d480c9001e02dc1ec81bf09a607042d989a7070a1c9c62e83ad1afa01c4227844d0c5e1d34684879b212107060338009016e239a0dfc09f019202dc47381b9813e0e145b241a9801e019c004809f09aa06a450b8e25006a06d631a818e8353019c0048731013e064626a80b7100e18d44f48fe3031f0e2c1e983d708820dc473c8f8082ff1f5c57b8aed088640020b6c7311edd05a605b836082c7224c4f6415b844a202c92e88f4827f1cc42888f6f055627b2092cfcf064502b62a988eb0ce5006e05b8bb7013d003e03381810012000c1ec809f054602b40fc80af1a4604940b287a50fce04fc112800f0e82247c4908be315aa006c3348767027a465c07a8ba7101627545a98a06827b0e2c70486351cf2339c01a401b80ce02b40fc812502ca1e940c0800907b20a8c04f80af1a4604fc3a08925102e248456a891f17c60a343f387750a1614fc65181bf00360c7409e80ef0af504f603381f90012348c3a08923183a2474437891f17c6151c112856f00060f6404f8ed9232e11ec07a8e7f148e251c5258a4d17f613a41c880ab027a281c4d38453004202e4047d0d1011d03d652784cb211d006e03382250f4a) (ReplayFast.packedGroup 6 0x6fc0bf803d0cb611f423a4283950e05fc52981679032059a0dfc08702fe294c01e8a9d016e29f484c8929142e43d40df847d05122a1c385828304720cac54790d5109e196413e891f13ca184c7214283807a021c494909914820a0c54e4289837e021c01e8a17125242645208a9d0b5e22cc141c0212182383c4928817067506fe01e805921ea021c50b817f14a629f425b8929054a290454e80b713fe2e6c5168239037e16bc1138c850b1e0b4c2ae8a9501b30e1406c41bf807a016454e8087148229f44ff8b9b145a43d450b817f14a612dc4949099150e450c40c891f0cb22a3c0ddc5b10ca6222a09bc5af190a2e245598815175a02e2043c17f007a06ec54382a7010e298c6248a16810f06ec01e81bf0c5e2d1c0bf8a53150e02dc3ac89e50c261c2c0438a9d1ca63fe4458881915ce247c3c385e705de04dc8d041bb8376285a113c8cb118e20641978cd30ad232620ddc61f04f60cc43f9828d02fe187c05b875b0b5e13645b585af0c3e02dc4ef408782fe294c01e8a9d013e11f41518a7d054a00dc1548a870b5e0a245858a17044e27940438c5d09f1021e54a8619096e2a3c36c81bb123e021c607422784f60a8c05b82831f4e089a154c09f054605fc01e82a785120ba454a42a582fe00f4317861f152a0ba454342a3816e2bf41af41bf8fe636620bfca1702fe16bc31a803d037e09f47f189e5013e135459c838b0b2a062c56c89ab0a6a25bc54f8429095106fe0bf897f21e905fe05b8a1702fe09ec414809e82ff285c05b817f1db6063e7f181be82ff1a3401e8a170c6a02dc35f8fe313fe063c77041658c6a059405b88570eb9059605b87f31cad00f601e8a16827b135409e403d807a05940bf809f053f13547128035031d08ae0fe856a82cb00bc14f87d702fe00f450b814f02c907a601781e904550a7e01e804d21e905fe31a803c82f7045c0ac403d807a1adc0bd817f007a1db450b417f93ca05ec0178a7d14a612dc0038539007a0a6454391430c2622c45738a17240e1d8c0bf4299805e1b041ad814302fd05ee317803d805e29f4529803d13ca2a54003805902f623bc543417b807a27945298a950c3200bc58589ff0c3e16bc53e80b70b1e12dc09b855d06f200cc1358d9f113a20f45eb8a170462290201ed0f5077e18dc017829f054616bc0bd803d181e2a5412882988547001c017853914fa294c26583bf05450a7e003802f0a7229f452984cb077e0e1414f82a3a286206446582a31aea285a14fc5af053d0a8e0178a7d000e01643d287d705a62a5214fc637016e35540a68a16853300bc53e8a5308c21b940158007006e210c26585390b52082c5e48a16852f00541d3873b206901b6036831711790a562d983670ba50a360a687f704ad0a2e148864e84b318ac3eb827d1fae053c01b802484ab16cc062422b816e08aa126c73100f9092611a8a74848f0bcc00182a684030034100424394ee08d62aa854f03f2001c02c40a1816e0282115c79f0f360c5c36386a48443202c5d389d4838f11845d3919f0775041e23e852d002e02f47388bb50f51029e1158d310f4a3f4c1108acf12261d7c3218107038e08d405389fa846b190c4898fd31a622b3c110822b020e1cb40e3c7a50ebe258c53d8a9314a22a14537855108c21a8c3bb877d0a26143c4908ad5174e071c05641079fa6244c083821084570a947e990848447234448040a78e5a24dc4fa89ef13e6371c2648551014e1df2110c9130c0e08461528acf1fa616c433f8ca90ba60e341c28b35170222946f481d31945078e29b80e703c6015c2128433094108163a18988834f1e943b8403f8a8200fa065c53f194614b47dd80cb034d07de3d28b5d2249028634c879a80b3028402c8a350fce263a0f0c1e10ba60f5c0fb8b550d2d07de2e983d707a61a04706405980b227ca0eece270b110166050805903f21f3c0fb41bf813e054631a84d5031d03662d7862f1672054204ac96f18b1017e2d880d9111501664f981f7030202dc04a8a690b5e187c02c8699044a338433f805e80b3025453480590c3e16bc0c08329141632145c48ab304fa053411e844f006e235202cc77901421f946918a6703021d0c02c87a513b21df44908ad5072a06fa04ac0a10fca27cc53381810e8601643d286a3012a276410c860d10f206fe52381658af6027a04ac74300b21a8c3bc80a10fca348c5338a0b16a6059448f809482cb47f464082048143282c6ba856314e202840b28a690c3e1a7447f416582ca07e45058d7513b21d0c2b18a7100b2212c5238619014228d43db83990d4606fc01086dd0be2438453388b514d506fe5058d750ac629c44258a470e8601644ec80a1146a1c344158fb714ce357c285890482cb06fc50581dd02c9083e71685d083bb07745518b7f0632282a0eeca0b03ba16bc05b861f0dee2c9c6ba89f312ea35f45b582058e66295a0fbc73114e107760ee8a0a83d30c4c6718451240e465407b8c0483bb05940dfc181131d05966ba89d9014228d4536821914d218340178a670f9a05941128879148e0a3c6b98a5682cb00bc53380a1146a02dc0d085b114e21f140df8a690aea282c6ba8bdd13b207740b2833d0f321a6435d80f714da301430682191bba21e431a8a4683bb0a6c092c837024906fe2d880b70c3e077426641658f3a10e432f40a1816e)))) (q (q (ReplayFast.packedGroup 6 0x37bc0d48ad90746031c7a7816503c201140bb8ca508960acc03a834c81c30384045838b035218842d781eb031602bc77b8047030e01347c084d50e4e1cec39f8f1903c2060e68b818283c3022c310838b15b20e8c0b281770bfd0386045838b035218842d781eb031602bc77b804701c2061e11e8c9081c318842d7804d1f020e2c0c584d50e4e1cec07081838f4e41c2070c08b0c4216bc0f5838b031602bc77b8047035201347c084d520722b6488e80451a2e03843b981650ffa061c0c18350808b039c02280468117078431085af03d6022c344804d1f02135482a41e18c4216bc1c581e1047635f20f0c73f0b5e0134393408b8c4216bc02680350716062c0f5816501162d0c65184a71a2e078439f8eb083c318842d7804d1f0213546684165809a40e41c586210b5e07ac3f080c7087e33c2045c6210b5e013401a838b03162b640f586a91afa25bc00a811b02ca3bdc88e808a82cb18842d7804d1f02135481c838b03d608b40b285ff074a36b20b2c6cd0e4e33c42fc83d0809b013408340af8c4216bc05781ea809b18842d781eb009a02be3448b3920e1013639281fb009a1c743108ce70716062c56c86a9063e00d405784d5042d02be1c5818b0c4216bc34784a90a6a0782026c7250c4216bc0f58ce70e3a0e2c0c58ad90d523d842488165009a07ec24a831f08fa032401a8f2707ae039c22a8477045e02bc6d88286845f1a64334911d0d96085c24281f9007a00ac02c915d0e6207144f68c99043238644904217850e0c14130416587161bec92b404d99ce05940268cd082cb12446738621071616bc0b2803503c105962488ce720e200bc0b285ee83f73e5c1c5818b0c422b640a686a8838f19943308fcf08962e720d4c5b5199505d66b7848682af0a745ae4107809e334205ac73b078d021e4138d78809f27a4827809f010e283c0278035139e1d7c0c0801b142628340838a07016a001c4778a0a820f1d7c00d818112f502d63af801b141a281c2658181142628643da8087141e1f0c5f84087810e041c3728157009e42ac50b809f02ea06a4026c97f016a01320abc107141a1ed450c82ab0f4a27a40ab804d228d06a6509804f139e281c30c8033016e285c00d87e71a62283411284cb0c3e16bc593858f0aba0de424c838d038e2cd428e417f931624820bac04f142600d41e6861f140a2834082804f139e02dc50384cb08c2262c46687c30b0d013e027810794260604828404f820e281c04f804f09aa0b12083d18f010e1f0c50684bb02fe118402790ab142e3c8450281050b0e234c40b88c7065e18ac05b83b1028e16bc0ba87cf1432167411386d900b22844117810682eb013c8558a171e42203c4f485af0c560ec40c980870f86283425d817f08c22814082858711a6205c46488e310de1b9405b893b0eae32ac48d8a0b14220894393882b1406425415d8d4505e237d46aa833902ea085c2ea86a70cd20a2c275417f810e013c3d28b0303f5013e0278a0d010f42ac00d404fa31e283c05b8579055a06a413f924d010e284c3e18a07009e05fc50b404f8a222be4027805883530ab48c781a90a1604f20d4c4bb0af21f0c50281050556283c5039051030206a450942ada0a215e43e182ad02ff463c0c08a1304fe1f9c698808702fd0ab68c784bb0af21f0c05b8a05055604142c188cb118e2064197917b0c7e1f3c50c844523350aae50281fb003600bc3d68a1883ef1cf41a088a683b71e948928fe90f66027c0fb8bef007f001c5378a7b0a1600fc65181df03b62cec2a78a850006139c45d88191ed614bc52842a98bea2eca0edcca303b600fc50a873d063217d4574429d9f623eba147c317062a002c3638679053a2ba4224828f0cc50a7633c871b0cc20a3e14e877084931cc400d4121987a28e4541802f14ea36943af87cf16960a3c0aa8a4b0492094c4668ad5072a0482124c02f14ea1f3c1478a4b099611845a58105000e29a44ab850b0a1e144c3b78669049204c42d4842b0c750a9e001864a854b153c598428d894e02441a94289921e128c25284230a92037c572418f816e063c4144283836632fc27a8a5a84bf134c05b85231d1e11f412f84f300c603120a4c87b029102fe2d7861f017e1fcc19842458fae2cea0f4c7d703d1023611c80b70f021df417786991e5e2b4c33b8eb30b620cac3308ab7011a06c460241bf816e1fc46d5417f9422281c5cb8a0e817f02dc3ac861f06be0dda00dc01b0079021e05b84d51d1500f605f81bf1f06134c40480870cb600ac54a85af0c3e29040bf8a53007a2a7405b84bf048a27944c588851242285c32289ff0b1e38441278a2d11660cac02c82251931091605f81bf1f06134c2d240bf942e05fc543870b037e021c01e8a9d14a60a0c86080bf0cb62a540158c32817f0a2401e8a9d010e0a0c860817f150e1c2c0df8a5314c602742588059048a250440c8d1d123e18bc05f869912f10a2601e8a9d010e0a0c8608a87037e05fc5298a8f21aa0a243f7865b1aea02744f28e531a990a260bf870b010e294c01e8a9d152a00ac92c428382fe294c25f803d037e0a2454e8e53010e0a0c68e865b1f050a2605b809d1d1e0dfc23e83850cba3ac41d7428384722a1c01e8a9d016e0a0c48f8cc1151e0cac543803d153a330454781bf02fe0a2404e877d08ea1a6431780be8513) (q (ReplayFast.packedGroup 6 0x29e402f854d049a00f43e7879f024a02841778243232e235c46f8e7b0006238c40b8cff0dce355a02fc007172e29dc398803d0f9e0682014c02913ee017c5418073830201b6398803c80bf1b943e681208053006c014805f000e01644aa88b115ce0414036803d03021f3c90281a1044a10c2036c4b70f8a301a02fca4f0302275a014c00700b2153c3e68029007a144466789d680531b94902800700b2003c010801b0f9e00a44ea8947034208940988a4d085627bc016c10509761f342a782bb1af2220c442888717c62b5460e8049088e103419340298f9a153c25b8461004f04140d1401d800e016400d8a3713a628e451889ed0e62255401e88b1030222546358a3c8037006c013801d0051009e04f865b004e134c5a9804e804f134c00d875f005e07e40078021016e009c01687311b0207142cd821b13f216c402f847d1c96148c04d84f30e4e046c044405f843200bc0fc800f0042006c16082f300b2213449288170666098c4049120805b006c014c73113d9009e00d80450e620642007c00f009d008e08c845c803b00bc00d87ad03f1004632f8ab707da263402b400f816e08e404f800f08fa0cac0078007013200f404f825f047202dc23e87270b5e0044014801d1fc6003c11c809f016e11f439384d50b5e06d200ec09f001e08e405b847d0e4e00442d784368023003c04c8007013e02dc712827d16b20bf431b875b0eae00dc26987fb00223e9c11489068023027c05b800f0472009c933847d0e4e2f0409182551d05003e11c80b7001e0c4c907800f0626027c11c801d0022008c3e78b17055a328c497845100da0b7c0428c7f0515008e04f801101920074007921f005e02dc067805f062608e44d9826103fa056419081b68023007400781e90626487c017809f047202dc06580cf004600b402f8b850182037c008405f81d60bb2011ccbf0b7e06cc584401d801e0c4c90f8023003a017c65f8ea101ba48b4141405f813e003c05b8239003a00bc0648add0361007600e800f013e02dc11c8b0f0192008c189921f005e096c4878289094e1d441b5829b0f3a13f419e401d801e07a41898239016e00b4130801d199a301406e80c1002100b64df800e80470c4c017809f0f9e2c5c15682ab125e0cf44ba8f84801f027c05b823900462c3c2d7818f001e00f40c080b70472027c01180c906562c3c2d985af10560a7490f801b03f2348c850805f0e8209f410e8cfd0c6e247c01684c510d22f8c3ba80d51db1017e007803d013e02dc11c8023161e16bc0c080c90656151c2d9882b053a487c00d805903f2348c2b783ab0e82247443780870a161dac29f84e907fe11ec0558453011d008e007803d053a487c0c0801b013e08e405b80150196017c2da8aeb1c3601cc09e808d010e06cc43080231965021e01e818100360554043408d816e0232043c18103f21d0448f8be31db2249440b892115aa481405891970b8208840438690816303d453c4073808a187c039408d84fa020a02fc00f0036027c11c80b7007a048c393856f023e045c0a980cb002a06047db805f027a3efc2a383ab0ed21a4c3ca847b07fe114a007c0b70162003a02fc09f047202dc07485b1161e06cc0e3402b8006139a007c00f0ebe027c0dd875f005607e4493800f00b2027c02f85950ff635d4902808d01b62a0c54089191495036e0fc8059240a02342a885110ebe249c3a08923183a036c1838a8a81b71d7c0fc892700b2481404685510e82247c5f18bab12422b541868ed913a24222046c75f124e29e451b8a7714ea276c33580da80bf00ac007809f011a017c8a940d99c5a0782046c62f053d017e00781f900b215443af802b124e1cc44fb808d162a1c42014c75f0e6204fc10985ed13ad003e015809f047202dc022861f0b5e1914642832b243e003c2c780d90ab9003e3af81f9124e0164014800e8057016402f809f18921d7c11b802b09a606540fc80b7008a187c3228cef044a003e6c084b9038a1d7c0b1866b001d058e398816280bf027c62484d30ebe07e402c80b70e622d4c29d818f005648146e389fb139a017c7b781628047008c37041e9862609140f442ad8f9e0a6a011c30f00450aae3e78a5f05150a763af801b243e25c2147c4b70c1630da145c181016e1f3c412427fa3fa247a11ec021145508ee0fc8a9a845f15fc255842d0bd108b633b85b10cc2236432f8ddf2079085e2df8c1282e3185c0b841fb8b660c6a0abc7d102ad06ae3ba88590356328a0e8c6bb0fa219e45d8828f0f3a3eec170871b15de34320b2c6bb0fa21e743d087150e3617d40b28472833f0d541a887eb03a1018616e87d506060184928879d0caa0cf2029c7d50cfe067c59a8aef0712014a0aec7d502b907ce3ea902283630df40d840cb8a82032a0f5c23b09ed01b607b806c83c30e4c2f041b182b22e2a0c5c73d09061e7a0c3c5af225a188c32241838006238c328405980b227ca0bbc4710c621c3a03bc1b1035601dc00583e907e607ca0b2c42118bd038639e8a1c818f0bfc64340af8c7216c428f40238472008a03ac7d30e7a233c50f88250f3e1b5c243405980b21cb4537404d813e011631085af03d6011433f804d1f0213548384045811606a41c586210b5e01347c084d5031607ac0578ef7008e060c07086210b5e01341c5808b03d6062c0578ef7008e) (ReplayFast.packedGroup 6 0xbc10b85b10cfa027c46c80c909ba0044085402f801a16c435d86770cbe00a4003803b0c6200f44c985d920fa00bc0ae9070805f16c435d86770cbe001c014803d13261764553803b0c62377c319861d0c0e00d4017820500b240f45d987a504ee240400f804f0e7a1ca419b404f940e28344aa8a0e807b16c435d86770cbe001c014803b0c6200bc0ff837d03ea0594826403b8cee16c42ea895f1c0d00d62d886bb0cee197c01480070892050c55391ca805f16c435d86770cbe001c0178415087e377c1fc8631052900be2d886bb0cee197c01d802f11b2027a017c00d14a229ec1ec8801005e2a147b58199006900ee01486770d761f4402d903c806b0034003805910022a6469084e6805f1cec2e1861d029100a633b8ba2804f05e40c48f6c80430034838401d8d820baa00dc00d145e28fa00cc72d1dd9003e437802a801b027c00c80210fce003c00d83b1017e28cc007801900360ec401087a50fce00f43ed81f9009e09ec40484ad0fe200740e287311b0218a423089f9001a01641138c7880430064007861f0662013a007c019001e374c027400f801e00a4010400f8042001c00c911b007a07e400d8027001e27dc57c89fa801f006488d806c801b11f4007809b001a14945a74027804e0082014c09d05460062013c019223601ca010c09f00321d0c014823b0fb6009c7e98020804f1d0c014823b004e15e401e8035007600bc027403b804e1f048ae403580b2009c01e85110af2093400d8743005208ec027802f234a333c8ae402f803208c45f483448053013c02c80270aa21de400d83b1003202dc01481811fa62c94303802f0f6a03d2017c01900523f4c0c08059004e15443a0892115aa247443780b7164a181c3af81550fce1de400d83b1000603d42738ba70a16349a014c01904f600f40df80270036469457c915c804f1d2c02c801b003202dc0138029005e07e412489f10ab60d7c30387f480530164013874b003600643a18a5914ea29dc1cc84bf005226bc11d815d146500a653a801b0762006419480b7099e182c01d89da804f1d2c00c80290492009c4f840298e96006452c89f51fa601b2010c169009d006e04f80190036008452480279892013a010c4d50032008413d804e8037013c00d801909aa09ec010c0b7100d006e00c804f04f608d42bc800f004202dc4a3801b0ebe06047e987e71aa62c9412884bb0c0e009c5258169186a07e41cf839d1e2a247424f8182804f00643f388fe803b006413d862b0ffe053401b8b5b0692095a00dc52900790066027809f003a3894045803513de006401489fb08c212dc00d807d2032009c4f64035803a00d43d28d74806b00740148019001e00843a18035147a4764043823b010a3602043c2f31a6d00d600e8087006a35d2043c08b003a023471280290036003c0568089010e0162044c00f004207e401480190aa202245cd8a3081170074046802900362a0c4fb91dd0115023671280370119022e00e8e2500521d0c01b808d0116048411d408d84fa00a405b862b02bd022e0078021003228e48c98d38806b1f3c03640338c5a13aa00ec08b006a00cc0468151003902360148a3d1472006411a803503f21a8c0a8828f146100ce01a808b0052006c00780210066406404681f905e605448904033803208d401a808b006600a400c801b001e00840fc89711b663574350408d806a022c019c1510065022e05b808b0c3e16bc0804029813e00a404c8fdb009e2fa40464099830200f400d80990052189402781371e5500a60c0809f0052028402780ad803625c40fc800f007a008400c8e250e6227b44fb8e2913dd028600d8029030200f404cc731042609344f681f90032003c22d80208053027c7ed87d700523cac0274029803200a400e408f800e0162044c6a304fe0442012c64d02b6192a00cc01b004a29e400c89db146e003c01089f5011207e44b8805f146638cc53a809f0212026469140898036022400c8281004a00d4047861f0b5e420c4bd81af0c8a093c7ac408f803628dc00c802501120a0401a816b006502363128298804b006c0124089811207e400d800f004228dc17989710032276c1388953011a29d40478a790a363f8410c860d123e24844928be315aa205c91186f30666034c0e6840f058202b435a8214811f006c0468a75011207e44b88a37001e008405b81810c5e00f43ad872f049a12b452c8e0f1132247c0b38a48811b006c046802514f1023640484ad11fe187c04481f90036003c0108a3705e625c400c89db016e1b943fd868d024e29240bf87828113006c04488ff0f9e01ca044c01b0112006451b8c510066013a044c01b016e2964397803d0f9e2f6a00cc01b003200960c080728033006c012801922a600f4042c7cf1ae90066012827d003602dc00c87fb0419006600c800f00361d0c0428059193a021e1008098810b00640fc801b12e2009453c8a75186229247129082804b006c506401980360094461801b004a2834315827d029e1ffc01b82590f1e0062012c01b004a01ce8a9803c804b006c0fc800f004228dc17989710c56009404c8059141a09f40ca84ad18120e4455d4025803600945128a0c804b02dc1ba8181006e013c315827d0049017e70886a31aba14aa019c00f0042006c05b802914ea276c52489f5099e00cc1cc84bf00e6))) (q (q (ReplayFast.packedGroup 6 0x57c11c809d0112196401d912d0b7616e406280d9917a050c0bf407d82061cd2026cfd9025100d6044866b00ed007e010801d803a043400f804d0b72005401a89f50e761f4c0708a1f01b201f200ec10d139a06640278269003a03ac026803513ea007c4f6808f0d961b5409680210fa6080c29e8c9f031e269c04f412d8d3227ec027861707460dbc1b2836d13de12f4613890915aa2f3c3348c14821b06644f6804f04ea013c026801f025a0e8c4f784bd003a27ec30a836d06ca0dbc08686cb13f203ac3a2890311c61a640018b13182904b6096801f009a16e439d8f24825b188c00f410d803e188c00f804d0b72344200ec01f006a00744fa40eb803e01342dc8015006a27d439d819913da013c3e487bf13f627fc360810d0ab204940a980d9a12a40c4393836f0c09013600f803513ea01344fd801d8fba00744f4407d8e760362026c01f009a01f206cc1750f3d01f600f873b00fa188c2d7864913d101f601a89f501b219a403e40d9833227b44e68219009e185c134803513ea007c39d80d907621f24372809f00423f347a485370fa603ac5a1869301c61d14256856681d7243440b890915aa1f4c10182b917e9036606c801e806b007c01a80d9809a27ba01ac199009e00644f687cb003e132406c89f9006a19a400180210d1227ec30a832d0e8a273448188e30c961a6405d89e8806b081c07589fb006a023c0968151801e2322096c0eb13f600d402784c9033227b43e58bea806b15e4047850b175e00d2075c04f0992066400c89ed0f96023c30a8745121630742a7842e81b3081c0cc8007009e13244f687cb003227ec30a874512163074217401f93ee007c0ab80d9013e00843448fcc81b3001c4fc819913da013c49b801913ea1f2c04f80210fa21a246158bef1a7a327c0758ca31912077c0a8852f13de04b4239860f0c661c543a289cd0d322424573904101b1055e00f802102ae027a00fc01f004102a60c58bdd090d007e00f89f5009e06644f689fb0f92048c4fb80a913f205bc334800319fe0824472416f93ea3f3404f40a9919e27a2045c5d30bb218e44b7407d813e3f34010401f809e06644f689fb0f92048c4fb808f0032007c4f784c90063088c3a2401f8332013c2bc801913da27ec3e4812313ee24dc04781a30062022c05489cd0432081403e8745121224044858ad51692007c60e816f02e240ec09d85df17062f3c0e5822f0a261162054c08f034206640278579003227b431c8d3d020a1d14480890b003e30742bc804f00fa40ec82185868117068c018808f0246013c0cc89ed13f61f242bc8019095a06943a2890b1072307408280a90122022c152850b008d068e0478123009e06644f689fb0f92068400c81a3095a1d140d2863912163074480801f095a15e4027807d20760e4420d83d0834b048c027819913da27ec3e48579003212b43a2890d102e242c60e8901003e24245a489f7126e023c4e6821900fa40ec58c839d020a08cc4bb86db108a161c20682bd09ae14440e482d68347023c091804f033227b44fd87c90342068c4e68579040a01f484b89091202242c56a801f183a40ec1c883cf08aa305c63a8b830afe31bc33488f7006a10d44f841a38af218e44a683d7083e09cc04f41a1809e0e2c82c406195ce10ea029c96900c2014a0ccc1330041056e0ad8fcc82a704940a940718daa01c203ac31300e9065626f85448027137c009419189be2ef20c7c4df07f9062626f83f88307137c20040598a0e01620c0c50100b105fe2818058818b031402c40bd817a0162061c0c300b105e6296805882ef0fac02c416b8a6201620b4c3f500b1059e1f3805882cb0fdc02c416387de0162035c06b00b1057e23e805882b7078c7a44159802a07020aac7b91a6d054e3ee862682a31f44154414f861207da0a4c7b71c6504fe3e58334827b1cfc2f541378c660f0a038c071052d02ce05c80b280bb0c0402e400180021bd203acf0f00e9033e0d380ce8213042404f40ed8b6a03b2098c6230fed02d636080b4819708fc06540e18fa60382093c481019104963e8871882472ab4027400d801a3742090c00d03b500fe006803e823b003440040e5801a0392078c00d01e104660068c62821700348424039801a00e2080c00d170d03d600684c081d300347f440df801a1eca06dc00d21f90356006811c81a7003482940cf801a3e52060c00d20cd02fe0068fc48103003404040b7801a09b2058c00d167902b60068286814300344f1409d801a29ea04dc00d12c502660068a3e811b00343fe408b801a136a044c00d15190216006828480ef00345494073801a2a62036c00d14a1016e00684dc809f00344fe403d801a190201dc00d150900d64ff851113e900be0a485fa805300344c44011801a2852003c6bb000e16c433b80290cbe00bc3ee8011174200d42b68449154e260a01ac6bb005e1f74008830b007616c433b865f02ee47343cb82a120f9004601787dd0b621aec33b865f0052001c81e8469154e0044885800b062e4732008c02f0fba1aec33b8029207a11a42d8865f000e11bc1b983f90f421c1c2c881a50022027a017c02f006a00ee01486bb0cee085c2d8865f00ee001c18187df174215b42c58b98806b027c00680350e3e1c7435d8677005e16c40e8800711b208b426e878d051100d600686bb0cee) (ReplayFast.packedGroup 6 0x1145ec802900461cb400e8035824627dc4fc8a0113ea2ea43a24023804203bc0d480470b66345c5a1876f0f4a339c0228bd90c720e2c0448077009e04741468865065e2f1c011823a80571cb4015855113e9003e334800f0022014401a80730e96012c29b8fcd047625a43ba810101ee015401d8969013201a4044853700ee03fc5ec806d0c1610c41cc8ae724b224841798741193208f42a682391f760b840c0817f02ce05dc06185f3018a03b400540ff99ce057c439806c80ab19a4007801100a200d4039874b0096022403b80f7007614dc3ba82b91f9a25a40808099047601a405080550e3a1c94027805f034608f202ac0770142086401d860d0cd23f3411d809b17b201b4218839911be2b9c92c881712420bd402a83390abe160407f817081ef3f344b48101013214dc11d806900ee01142d7873f0bba08ec07b80a10102188c2cc807c81ef0114036877502c2186410c80d70192057c3228015009e156c424814908aa08f47df8fbb1cba1bf40c140d78b5e1cfc8178eb11b1a07ea068c5af00c901f62d78ab30c46435c2e9405584d6013a028c669001e014458d80d080a3027c007853701a100b6399804e801f19a4007823b00a201f401a807700e6027c06b806d004700441c5815d011200b431c80ef012e2b7c2ed87751bde1c8c12081410626008c15b402d811e047401d80a10c1a057409080990d3602740148105186a0e441cf802d002a07ec4d3813503be0f643ba850b00a900b601d80a10c1a1cf40ae80990d36023c04d80b901ee068c027802d047903de05c873d02ba0e840568d8681af01f40288089007601dc34d809d023a0a3a067c775016b0904253407d813e01f4007823b02ba008203ec00f0476023c04e80990242027c01f80730a22047404e80030052041402ac4e710ba160a01fc7d117de00fc61540518b5e003c11d873b0cd2014430e8d9b016a1b042e985c300aa110406b40558afa1c4c0b986a880a3013c2d7800f0476023c0448669006a01dc039866f0cda004405d80a100aa17643c580510472046c11e813503be03943ba80cf013202dc28584110576086404e806d08c2026c058818503ba1a7c03e40518b5e19a42ec80bb0e76023c39380f70322019409a805103be06543ba40f78b5e1cec39386690f1617640ae80c91d46328c3ba81a30482046202ac5af0e76023c02a86210b9e03dc05c8727020602fc0948191039e124c7df8fd90ee9040e2d7873b058d03de0fd809e80ab02ec2d7808f0baa145402a80b902360e141c180f7026901563ea85af0e76023c3938055015a261a02ac1350192015407bc051032a231205dc5af0e76188c05d814d1566174c36a836506322b82038c47903062512009c82b0e76023c2a080cb0a7e1dac064834300e207ec1c28ad1031e25bc1598c15002603dc3d140d7877a35ea069c73f029a31ea007c09f001e03460398731009d024e2da8c94808716cc1c285d2801f024c04e866900860b7441587750f4a1fac28581790196154406480d1001e1d02068c5af225a0042021c0930cd20344021803b02da01a4069809d0aa205b43bc80d50b5e1dd43b782b905c62cd4027838d0ba61764311812b026a1aa400a811b01ae1c74650801081af129c81780910efa272c3d540d38b5e057c3ba8b35071a129c0a18177205e0042021c08901a208f43af8093013a026c33480430066057c0a98775166a0b9419f834f071a129c2508f2700221a1c0328adf00b500ce019891d1021010e3d2876e8067154400186ab10de238c01584eb1bea1944209819b0386067414880430a66116401987870b2e248c1cd843c81a3024c04487790cd2328c17180d10076034c3d28b5d01a9034e04e81790aa2142c660800f801e2472068c09d02f2154465182e30a1605b40228077019e01b40a88be6814b16bc31192308127013c0528099013a04140698073024202243bc809b04ce0344086823d036a266c0d38cf705de00440818239035e2474492800d11c605d4021809301ae02ac00190c9056d05d620181751b45069e0698073021a08f404480a501a2026404e81050242026c0d381b0836b043411e808901a601cc05280d1013202740828121013621fc443832f183a040c58f8155007606c402280b1132d040e0908779013a02241778011035e040c01d410d813202740908d3a81a30264133809d020a04843bc86e5011a20ac11e8b7705e60aec4438889183a00ec129804500d9029606980730ef219a428580a5011a1dba052c0990112034c02782670826027408280730242122404d86690dca06c406880430386266c440887f10de238c19780030ca21acc35885f7118214842a880410149034604c850b013a0334068851302be1dd40868fbb071a129c6f78f2702fe01640088f85089215c2086c04f047a2ddc179810d110105ae0b584a683670ae4167877500e506c616582cd008506be022818a834f19a4201840f0826102433880731f761dd40bc85510b0a217427341039022040a0d2c99b0085068e0648fbf0343045c09780ad04b9062e2d7882b011a1874322912c822b045432c4175832e3eec15741718cde19b42864043808623b433a416f82be37bc25384a302d70e2c02d4157833a00e20a9c7710ede05ac59a4143830244c402c412d9b2a320c8dc817e821b217c06d410382f2)) (q (ReplayFast.packedGroup 6 0xbe2d886cb0cc2291439d802f1c92188c4db896f045607ec05c813c80631a54651805e8057188c0a3401b8686006602d84f28007006c396807f0d1201740028019140227d44fb8d3d000627ac0188041123e24745b4886f0e8a00ac30786110a1627bc4e6852f0e92025a018c003000a01fc344805d02f2057c3ba82b900620e2c05a852e806328044f582f313ee27d44f7860f027d000e002807f0d1234f44fa8a01126e1b9402e80190ebe01842a8803113de23642d8806703ca27e43be891d124624944718c1d102e21142068003034a192a018c9f70c1e00c2030c00500fe1a2469e805d13ee27d4500801902f2057c02b877503ca27e415c806113de2364391806700e60bbc44440618c1e1d14030890880ff0014085808d01062d2c415801d0e5a27d44fd89eb139a0bcc119405d8e5a024a021c61d0d12010c6fe868b008a00140c58fbb09661dd465180cb014a07640e9809500ba329c417807e81270114041861d0d12010c34585af000a006450089ef13ea34f405589eb05e602b40f6891f16d2309c4e68093026e064c68b89e912ba02cc36140ad8c3a1a240218dfd0d1616bc022817902be1dd446281df0226037436786b902fe39bc4d185fe81570114002818b13d1020e002810b011a20ac8a682f30e5a001400c89ef13ea13240ae813a80fb1c94130401f803e098c02a826501023db203dc2bb05e600140aa809c80eb1e043be82ef0d3206aa039c05702f201cc7dd82e1070e129c6f78f2701b101ce0bc8073017a0ac202bc179125e023433c877500ae3eea033c10513d9016602d812c80af058c02c80c501861af2002c537020e00140928f4900ea30ec76980e10fa6233c64f805701ce038c02f804d09a20e2c347404d81921c943908c9f0e7a159c24781a10bae344c05f804c80bf129c1c285c70172019a002cb1d0009002e3f4853709a203ca002c00509a214dc1c584a9015e011400580c90e3a041c03d80ad1bde3c9c04180e7023e37a43ba82b50cd201f404c823b00ee013c01d80a100be08f203ec15f20ae04e448e88e302a5002e5ec8005820e002c04c823b00ee013c03e87210e4a057c064855b000a08f415d82f31c1e052448e80a110be05141498197025e04a2002c07700da041c086800480fb002c11d8099020e14dc07d823d05e6013c03b806d01ea01f42ad8c311812052401d83911566028203ec23d05e6013c15d807700da01f448f891d124a217c40b80db1c2202ac05080591c922acc8ff803a80fb0bcc03b852b0f0201a4351854d0cfe37a401d80ed00fa035a07dc077047601b40a18005807603d458280048017002c0af81070206057c392871d021a068c33f816c8017002c07d8103a0ae03d40818901065e041c29b8139193219fc6f485b10d32197c3308e4903aa268c76e81110ef6213207dc0f50206240419780fb20ad040e00c815081f7041c0a685b10a6e002c5a580fb02ca40bc0818de90cfe00dc07a81110a9a05fc06e88c500ae181c01e81d5038e19840c6869904c61dfc0a891a9232605045618a3c82832b0c0a0414d8016041c0a680f500321c040a8414d8a6e16bc817838523c2129c0898def029a1dca005c107028614dc002816d0cfe37a416f8fbb05c20e3465c800b094d05b60b6900b123d05b6396816c828716bc8964005905614dc0028de90eea053405e8b4281f7050c0c085930945002e49785370b42167c2c987751f7637bc24e8a5d24720fa4005831101f505b650089f912c227ea0b3c72d003d0576596815081e711c407985ad01c639420a9c0030e5a27e46e2864a82a31cb43a284ff13f5044e0af80e701ba044c253414d82be05fc089858c800b057c29b8fbb02062bbc0028e2b00b1046629f815f025a04642514141952e0bcc514412d82be04b4251411380b236540bf4073822601ca09dc0ef021504b60af8143025a128209cc1391476258451e41398ab6213470790a712c228a2051c0a3094d048e2c3886318e9046e123823c8233058c0a1402f948a1b2c017410d8e7e061c06480ad03d5040e0af81031bde01640bf84170b19040e0af84a3094e164c20b818081ff0244052838d1946411207bc0571946128c073877481df400c48840ed82d20602066c1630cc9031605e80cd1a1e0312066c1650b7a197a057c0af003902462d78b9080ab06f400840479bd206040b18b34804b02f402c40238c1a182405040018e5a007405080450076003c044800112d20082000c0770c1a1a6c11d80d5013a04741fd8659188a247c09c813b17c60124000401d808a0e2c673863900422f6407780470122008c56f85d70cd22d0c3498def02560f240668055003a022401d8077009e047434d802503e6035411d80510e81009604d809900e6023c012823d170a041a012c2bb04960094470886480e702343b9401d80aa00840228ce717b200a4396801d0069019e39e8726806b035401a4055808a0084077802315be19a46738bd900ce00640f980d504de07944fb89f9140201544fa4067808a0084077802315be19a46738bd9011200ec03b804f013a1a6c133809903e6035411d80558cb2014648e88e3054d008e01080ef008e06a438d87230b66345c5a1876f0eea008c028804f04ce0264008833f0dc5014613181bd00ce0062011c02101de06a402385b31a2e2d0c3b787a519ce) (ReplayFast.packedGroup 6 0x42000c4b4800500020042002d0f3000300043fc80028003001400181f30002039459a84230612001c00585af12ea0192002c00104760014044800f00d2027403b80510db10016000823b01aa001c0508077000619fc2d88005013e042410880150076181c4b786a31ace19846dc891f0dc22f8c0f38e2d00921ad401c4005800a027a003c09f000e244c00140078006000400381330475001e0038001005a012a003c0010026001c044806d00120044000803b02c2000c13c80810262095a004c00100ee270c7bf80090139002e00189690faa0c2439e814f0f3a475c48d80530079000600081990005001e009801c8003000482b400582f2000c0098de9166a0e340b180fc800341a404f8019000a002406a8003000e05e4006812d00162f4400d913d003e15343be891f16d2000400b401f82f2057c0bf8def02d5006e0058bd10012001400381790052057c00c80d5000616bc39f8045205e3ac40a8838501a2240c59a88e30eea19a40a9400b80120014003800b001b05e4001816f12e5002e0038009003200740bc8058800f0064004800300162f44000800b17a2006400480d501620544480832f0e5a001a005c00b0aa20064002800901aa000c3af801d01f200dc3be891f123a24845b488e315aa005c006854300361cb40a9893713f200cc4fb401b84f216bc311814b01a5003600c801d000a00240018973030e32ec0be800c80330014001867f0b62004c00a896f003203340bc81d6803319fc2d88013000a00544b786610d32000c108860717a2002406a800b0aa21df4396891f1a7a310a00ac67f0006379c0fd838d071602e459a80a70642049c6f4400b8012461a002c09f002a346c00480d500060014102800102a22cb40054001840a0114000803480170014005401781620542002c01500120354001867f0b6208443038205217224041978005014e0e2c04586610d3215cc64c815f02f2011a002c0030422181c00480d5040a42e4480832f0c42016c50680ef05de005c00281790232075a00bc05b0b6219fc042800319321a64330865f12de08ac7248de703f618141c6871d166a062407b819f00de043a00ac09f002a0024102805501aa00740a88901065e002a00ac09f002716c433f800315be03fc053400d80060bf416e80d504f2397c3828351227a328c1058cdd018100160bc800305ba003400b800500d5003600182dd0eea005c012816502d2195c25980c71a15002e00480d50f863402004c9690005001e4fc838f13e9000e001809e800b02f4674400380061e940048005000e03a405481068013000c004800b01d60034004800b0a6e13440ad838b0951002e00181010016037a004c003000a03ac004800d8e5a0482004c107000a3d2400187a5105630ec17380e30a6e2fbc2938ed301c2013401840058006040458e80de800700140018099001a00fc004838b008a004c33f8b4b0b62379c0458adf0cc21e24369879102f6004403e800d011e000c0028099009e00fc00480130cfe16c41c5808b0cc22d2c3c48adf008a379c369817b0f221a6405080b70022319c11e82bb023a01dc21a83d900f200ec19580cf0172142c1ae84e7117622fc5f188170bc238b40f8839f0071004e022803b00ee027404d800f0112007434d80a1004606b447a88f311fa2f8c47188170c9a3b7c0f7820f17f5002600180050132003401f80770026005400c803b0b6219fc036808f013a04747b580091162142c44a8de911560de42e985d9014600f409780c8803319fc01740158b6219fc017803b00da01dc047809d009e04747b58009115a22c42858b71112a06cc45583790ba6176401e812b025e009c06480550372129a009c00300da0014006803f00ee023c04e800f0112004c11e80150076182c34d8ba711e6238c3568cff0c9a0f7c0cd8156802b000c04c800d001e001401f8077002a1cec04e806d08c2047405880190192056401586070082028200cc06d08c2023c00c80a105f223ec60e8e9b0a16004406b8774803302ec0084015800602640078005001a00fc03b873b013a01b4230811d0162005402180c8802b1a5465185af1eb2004400c80b8802700340018089001e01b4002803f00ee027400992190075004e0028003001a00fc04c873b0036015c00a80cb002603240a14015813a01dc0368461001e1cec02b80a105f223f440b82190bba007c2d7808f009e1dd40d98fbb06660e3403282ef01e2005403181171e9601c202bc6230122064c10f401b801a1cec4158003001e001404e803f00ee01b423080990ece006c064811d0162010e01580a10c3201060828122801b0014020800d0cfe2d2c2d888d9011900360018041008a08ec04c800f0112003408d80030082011401d838b0476001404e804f013220ac046868910fa18c43908267020a04740148659123e248c4348c1d19860a32020c00301320104002823b047a013c15d805c80830014001809d0476010402b855116960234021803b0b6219fc03680b107322554604881905de004448f8239193201d49058cdb0d323eec1708d15026a18cc670405782be015a020c00304760264020823d00f6013a02ec08701390106001823b00da0014415808d008600ec044809d023a0452001c1670005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h58 h90 h114 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1152 71),(R Z4062 u90 90),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1904 u69 69),Z2644⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3615,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1422 u76 76) u90 90),Z4153,(R (R Z1422 u76 76) u90 90),(R (R Z1422 u76 76) u90 90)⟩,(R u121 Z2100 121),(R u114 Z2785 114)⟩,⟨⟨(R u12 Z752 12),Z3858,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1563,(R Z2323 u125 125),Z2892⟩,⟨⟨Z988,Z3962,Z988,Z988⟩,(R u114 Z1722 114),Z2457,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3376,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1194,Z4081,Z1194,Z1194⟩,(R u70 Z1947 70),(R u114 Z2676 114)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3670,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1459,(R Z2164 u122 122),Z2810⟩,⟨⟨(R u65 Z832 65),Z3884,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1583,Z2354,(R u121 Z2942 121)⟩,⟨⟨(R Z1027 u5 5),Z3989,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,Z2480,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3458,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u121 Z1261 121),Z4100,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1991 71),Z2698⟩,⟨⟨Z619,Z3742,Z619,Z619⟩,Z1485,(R u43 (R u12 Z2233 12) 43),Z2837⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3912,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1618,Z2374,(R Z3050 u107 107)⟩,⟨⟨(R u6 Z1060 6),Z4009,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,(R u114 Z2568 114),Z3278⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1374 u75 75),Z4120,(R Z1374 u75 75),(R Z1374 u75 75)⟩,Z2028,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3801,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,Z2278,Z2857⟩,⟨⟨Z951,Z3932,Z951,Z951⟩,(R u1 Z1647 1),Z2410,(R u58 Z3177 58)⟩,⟨⟨(R u70 Z1102 70),Z4044,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),(R (R Z2615 u49 49) u59 59),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,(R Z4066 u27 27),Z1158,Z1158⟩,(R u6 Z1915 6),Z2652⟩,⟨⟨(R u65 Z402 65),Z3619,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1428,Z4157,Z1428,Z1428⟩,Z2117,(R u114 Z2790 114)⟩,⟨⟨Z769,Z3862,Z769,Z769⟩,Z1567,(R Z2328 u125 125),Z2900⟩,⟨⟨Z992,Z3972,Z992,Z992⟩,(R u114 Z1731 114),Z2461,Z3242⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1202,Z4086,Z1202,Z1202⟩,Z1952,Z2681⟩,⟨⟨(R u12 Z553 12),Z3710,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1466,(R Z2169 u122 122),Z2815⟩,⟨⟨Z840,Z3898,Z840,Z840⟩,Z1587,Z2359,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z1037,Z3993,Z1037,Z1037⟩,(R Z1794 u107 107),Z2485,Z3266⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u58 Z1289 58),Z4105,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u71 Z1999 71),Z2716⟩,⟨⟨(R Z628 u69 69),Z3759,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1491,Z2240,Z2841⟩,⟨⟨Z929,Z3916,Z929,Z929⟩,Z1622,Z2379,Z3084⟩,⟨⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,(R u114 Z2577 114),Z3282⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3566,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1388,Z4134,Z1388,Z1388⟩,Z2045,Z2753⟩,⟨⟨(R u70 Z677 70),Z3809,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1529 u90 90),(R (R Z2299 u41 41) u61 61),Z2878⟩,⟨⟨Z973,Z3936,Z973,Z973⟩,(R u65 Z1675 65),Z2418,Z3199⟩,⟨⟨(R u7 Z1116 7),(R (R Z4048 u27 27) u90 90),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1881,(R (R Z2620 u49 49) u59 59),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3333,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,(R Z4072 u27 27),Z1172,Z1172⟩,(R u6 Z1923 6),Z2656⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,⟨Z1442,Z4161,Z1442,Z1442⟩,Z2147,Z2794⟩,⟨⟨(R Z791 u76 76),Z3868,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1572,Z2332,Z2907⟩,⟨⟨Z1001,Z3981,Z1001,Z1001⟩,Z1746,Z2466,Z3246⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨Z1212,Z4090,Z1212,Z1212⟩,(R u7 Z1968 7),(R u114 Z2685 114)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3721,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R Z1477 u125 125),(R u43 Z2225 43),Z2820⟩,⟨⟨(R u114 Z878 114),Z3902,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1603,Z2363,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z1045,Z3999,Z1045,Z1045⟩,Z1799,(R u121 (R u114 Z2519 114) 121),Z3270⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3510,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1353,Z4110,Z1353,Z1353⟩,(R u71 Z2004 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u6 Z642 6),Z3763,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1496,Z2260,Z2846⟩,⟨⟨Z937,Z3922,Z937,Z937⟩,Z1634,Z2385,Z3097⟩,⟨⟨(R u70 Z1086 70),Z4034,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1848,(R u114 Z2586 114),Z3292⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3593,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u12 Z1392 12),Z4138,(R u12 Z1392 12),(R u12 Z1392 12)⟩,Z2054,Z2761⟩,⟨⟨(R u71 Z720 71),Z3826,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1536,Z2306,Z2883⟩,⟨⟨Z977,Z3942,Z977,Z977⟩,(R u65 Z1682 65),(R Z2430 u107 107),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z1127 7),(R Z4052 u90 90),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,Z2627,Z3308⟩⟩⟩,⟨⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z1181,(R Z4076 u27 27),Z1181,Z1181⟩,(R u70 Z1940 70),Z2666⟩,⟨⟨(R (R Z468 u76 76) u90 90),Z3656,(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4165,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2154,Z2806⟩,⟨⟨(R u65 Z824 65),Z3880,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2341,Z2911⟩,⟨⟨Z1013,(R Z3985 u27 27),Z1013,Z1013⟩,(R u43 Z1754 43),Z2470,Z3257⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3437,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u121 Z1255 121),Z4096,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1977 7),(R u114 Z2689 114)⟩,⟨⟨Z612,Z3735,Z612,Z612⟩,Z1481,(R u43 Z2229 43),Z2833⟩,⟨⟨Z902,(R Z3908 u90 90),Z902,Z902⟩,Z1613,Z2368,(R u121 Z3029 121)⟩,⟨⟨(R Z1054 u69 69),Z4005,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1824,(R u121 Z2528 121),Z3274⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3522,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1370,Z4115,Z1370,Z1370⟩,Z2019,Z2738⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1509,(R (R Z2271 u76 76) u107 107),Z2853⟩,⟨⟨Z947,Z3928,Z947,Z947⟩,Z1638,(R u43 Z2393 43),(R Z3101 u122 122)⟩,⟨⟨(R u70 Z1095 70),Z4039,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,(R (R u114 Z2592 114) u122 122),Z3296⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3606,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1406,Z4143,Z1406,Z1406⟩,Z2062,Z2781⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1555 u15 15) u27 27),Z2313,Z2887⟩,⟨⟨Z981,Z3952,Z981,Z981⟩,Z1693,Z2435,Z3211⟩,⟨⟨(R u71 Z1144 71),(R Z4058 u90 90),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2637,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3318,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u71 Z1153 71),(R Z4063 u27 27),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2645⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3616,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1424 u76 76) u90 90),Z4154,(R (R Z1424 u76 76) u90 90),(R (R Z1424 u76 76) u90 90)⟩,(R u121 Z2107 121),(R u114 Z2786 114)⟩,⟨⟨Z755,Z3859,Z755,Z755⟩,Z1564,(R Z2325 u125 125),Z2894⟩,⟨⟨Z989,Z3964,Z989,Z989⟩,(R u114 Z1725 114),Z2458,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3378,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1196,Z4082,Z1196,Z1196⟩,(R u70 Z1949 70),(R u114 Z2677 114)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3686,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1460,(R Z2166 u122 122),Z2811⟩,⟨⟨(R u65 Z834 65),Z3885,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1584,Z2356,(R u121 Z2943 121)⟩,⟨⟨Z1032,Z3990,Z1032,Z1032⟩,Z1775,Z2482,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3469,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1263 u90 90),Z4101,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,Z1486,Z2234,Z2838⟩,⟨⟨Z925,Z3913,Z925,Z925⟩,Z1619,Z2376,Z3052⟩,⟨⟨(R u6 Z1067 6),Z4010,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1833,(R u114 Z2570 114),Z3279⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3546,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,Z2034,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3803,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1522,Z2285,Z2858⟩,⟨⟨Z958,Z3933,Z958,Z958⟩,(R u1 Z1653 1),Z2411,Z3178⟩,⟨⟨(R u70 Z1103 70),Z4045,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),(R (R Z2616 u49 49) u59 59),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,(R Z4068 u27 27),Z1163,Z1163⟩,(R u6 Z1918 6),Z2653⟩,⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1430,Z4158,Z1430,Z1430⟩,(R Z2139 u41 41),(R u114 Z2791 114)⟩,⟨⟨Z781,Z3863,Z781,Z781⟩,Z1569,Z2329,Z2902⟩,⟨⟨Z995,Z3974,Z995,Z995⟩,(R u114 Z1733 114),Z2462,Z3243⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1204,Z4087,Z1204,Z1204⟩,Z1958,Z2682⟩,⟨⟨Z580,Z3716,Z580,Z580⟩,Z1468,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z2817⟩,⟨⟨Z845,Z3899,Z845,Z845⟩,Z1589,Z2360,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z1039,Z3994,Z1039,Z1039⟩,(R Z1796 u107 107),Z2486,Z3267⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3505,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1290 u25 25),Z4107,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u71 Z2000 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z631 u69 69),Z3760,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1492,(R u12 Z2241 12),Z2843⟩,⟨⟨Z931,Z3917,Z931,Z931⟩,Z1624,Z2381,Z3086⟩,⟨⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1842,(R u114 Z2579 114),Z3283⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3569,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u12 Z1389 12),Z4135,(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2048,Z2755⟩,⟨⟨(R u70 Z679 70),Z3816,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1530 u90 90),(R (R Z2302 u41 41) u61 61),Z2880⟩,⟨⟨Z974,Z3937,Z974,Z974⟩,(R u65 Z1676 65),Z2422,Z3200⟩,⟨⟨(R u7 Z1120 7),(R Z4049 u90 90),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,Z2624,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1174,(R Z4073 u27 27),Z1174,Z1174⟩,(R u6 Z1925 6),Z2657⟩,⟨⟨(R u12 Z433 12),Z3652,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4162,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2148,(R u114 Z2796 114)⟩,⟨⟨Z792,Z3874,Z792,Z792⟩,Z1573,Z2333,Z2908⟩,⟨⟨Z1002,Z3982,Z1002,Z1002⟩,Z1749,Z2467,Z3247⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3433,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1213,Z4091,Z1213,Z1213⟩,(R u7 Z1971 7),(R u114 Z2686 114)⟩,⟨⟨Z607,Z3722,Z607,Z607⟩,(R Z1478 u125 125),(R u43 Z2226 43),Z2821⟩,⟨⟨(R u114 Z884 114),Z3905,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1609,Z2365,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z1048,Z4000,Z1048,Z1048⟩,Z1805,(R u121 (R u114 Z2522 114) 121),Z3271⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3512,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1359,Z4111,Z1359,Z1359⟩,Z2005,Z2729⟩,⟨⟨(R u6 Z647 6),Z3764,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1497,Z2261,Z2847⟩,⟨⟨Z939,Z3923,Z939,Z939⟩,Z1635,(R u43 Z2387 43),Z3098⟩,⟨⟨(R u70 Z1089 70),Z4035,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1849,(R (R u114 Z2588 114) u122 122),Z3293⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3595,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1393,Z4139,Z1393,Z1393⟩,Z2059,(R Z2778 u50 50)⟩,⟨⟨(R u71 Z721 71),Z3827,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1538,Z2307,Z2884⟩,⟨⟨Z978,Z3946,Z978,Z978⟩,(R u65 Z1684 65),(R Z2431 u107 107),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z1129 7),(R Z4054 u90 90),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,Z2629,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3372,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1184,Z4077,Z1184,Z1184⟩,(R u70 Z1941 70),Z2667⟩,⟨⟨(R (R Z471 u76 76) u90 90),Z3658,(R (R Z471 u76 76) u90 90),(R (R Z471 u76 76) u90 90)⟩,⟨Z1455,Z4166,Z1455,Z1455⟩,Z2156,Z2807⟩,⟨⟨(R u65 Z826 65),Z3881,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1579,Z2342,(R u121 Z2936 121)⟩,⟨⟨Z1019,(R Z3986 u27 27),Z1019,Z1019⟩,Z1758,Z2471,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3439,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u121 Z1257 121),Z4097,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1978 7),Z2690⟩,⟨⟨Z613,Z3737,Z613,Z613⟩,Z1482,(R u43 (R u12 Z2230 12) 43),Z2834⟩,⟨⟨Z905,(R Z3909 u27 27),Z905,Z905⟩,Z1614,Z2369,(R u121 Z3036 121)⟩,⟨⟨(R Z1055 u69 69),Z4006,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1825,(R u121 Z2529 121),Z3275⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3527,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1371 u75 75),Z4117,(R Z1371 u75 75),(R Z1371 u75 75)⟩,Z2022,Z2742⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1510,(R (R Z2272 u76 76) u107 107),Z2854⟩,⟨⟨Z948,Z3929,Z948,Z948⟩,Z1639,(R u43 Z2394 43),(R Z3102 u122 122)⟩,⟨⟨(R u70 Z1097 70),Z4040,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,(R (R u114 Z2593 114) u122 122),Z3297⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1408,Z4144,Z1408,Z1408⟩,Z2063,Z2782⟩,⟨⟨(R Z735 u75 75),Z3831,(R Z735 u75 75),(R Z735 u75 75)⟩,(R (R Z1559 u15 15) u27 27),Z2315,Z2888⟩,⟨⟨Z982,Z3954,Z982,Z982⟩,Z1695,Z2449,Z3231⟩,⟨⟨(R u71 Z1146 71),(R Z4059 u90 90),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2641,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1155 71),(R Z4064 u27 27),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1909 6),Z2646⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3617,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1425 u76 76) u90 90),Z4155,(R (R Z1425 u76 76) u90 90),(R (R Z1425 u76 76) u90 90)⟩,(R u121 Z2109 121),Z2787⟩,⟨⟨(R u12 Z758 12),Z3860,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1565,(R Z2326 u125 125),Z2896⟩,⟨⟨Z990,Z3968,Z990,Z990⟩,(R u114 Z1727 114),Z2459,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1198,Z4084,Z1198,Z1198⟩,(R u70 Z1950 70),Z2678⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3689,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,Z1462,(R Z2167 u122 122),Z2813⟩,⟨⟨(R u65 Z835 65),Z3886,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1585,Z2357,(R u121 Z2944 121)⟩,⟨⟨Z1034,Z3991,Z1034,Z1034⟩,Z1778,Z2483,Z3264⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3498,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1286,Z4102,Z1286,Z1286⟩,(R u71 Z1994 71),Z2703⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,Z1488,Z2235,Z2839⟩,⟨⟨Z926,Z3914,Z926,Z926⟩,Z1620,Z2377,(R Z3077 u59 59)⟩,⟨⟨(R u6 Z1071 6),Z4011,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1836,(R u114 Z2571 114),Z3280⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3563,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1386,Z4122,Z1386,Z1386⟩,Z2038,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3805,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1523,Z2291,Z2859⟩,⟨⟨Z964,Z3934,Z964,Z964⟩,(R u65 Z1670 65),Z2412,(R Z3182 u61 61)⟩,⟨⟨Z1105,Z4046,Z1105,Z1105⟩,Z1879,(R (R Z2618 u49 49) u59 59),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1168,(R Z4069 u27 27),Z1168,Z1168⟩,(R u6 Z1920 6),Z2654⟩,⟨⟨(R u65 Z412 65),Z3632,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1431,Z4159,Z1431,Z1431⟩,Z2144,(R u114 Z2792 114)⟩,⟨⟨(R Z786 u76 76),Z3864,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1570,Z2330,Z2903⟩,⟨⟨Z998,Z3976,Z998,Z998⟩,(R u114 Z1736 114),Z2464,Z3244⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1207,Z4088,Z1207,Z1207⟩,(R u7 Z1965 7),Z2683⟩,⟨⟨Z590,Z3718,Z590,Z590⟩,Z1471,Z2223,Z2818⟩,⟨⟨Z856,Z3900,Z856,Z856⟩,Z1595,Z2361,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z1041,Z3997,Z1041,Z1041⟩,(R Z1797 u107 107),Z2487,Z3268⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3508,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1349,Z4108,Z1349,Z1349⟩,(R u71 Z2002 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z633,Z3761,Z633,Z633⟩,Z1493,(R u12 Z2242 12),Z2844⟩,⟨⟨Z933,Z3918,Z933,Z933⟩,Z1625,Z2382,Z3095⟩,⟨⟨(R u6 Z1077 6),(R Z4032 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1846,(R u114 Z2580 114),Z3284⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3589,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1390,Z4136,Z1390,Z1390⟩,Z2049,Z2756⟩,⟨⟨Z682,Z3817,Z682,Z682⟩,(R Z1533 u90 90),Z2303,Z2881⟩,⟨⟨Z975,Z3938,Z975,Z975⟩,(R u65 Z1679 65),Z2424,Z3204⟩,⟨⟨(R u7 Z1122 7),(R Z4050 u90 90),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2625,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3337,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1176,(R Z4074 u27 27),Z1176,Z1176⟩,(R u70 Z1935 70),Z2664⟩,⟨⟨(R u12 Z437 12),Z3653,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4163,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2150,(R u114 Z2797 114)⟩,⟨⟨(R u1 Z795 1),Z3875,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1575,Z2335,Z2909⟩,⟨⟨Z1003,(R Z3983 u90 90),Z1003,Z1003⟩,(R u43 Z1751 43),Z2468,Z3255⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3434,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1214,Z4093,Z1214,Z1214⟩,(R u7 Z1974 7),(R u114 Z2687 114)⟩,⟨⟨Z609,Z3724,Z609,Z609⟩,(R Z1479 u125 125),(R u43 (R u12 Z2227 12) 43),Z2823⟩,⟨⟨(R Z892 u90 90),Z3906,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1610,Z2366,(R u121 Z3026 121)⟩,⟨⟨(R Z1051 u69 69),Z4003,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1820,(R u121 (R u114 Z2523 114) 121),Z3272⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3514,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1366,Z4112,Z1366,Z1366⟩,Z2011,Z2730⟩,⟨⟨(R u6 Z648 6),Z3784,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1502,Z2263,Z2849⟩,⟨⟨Z942,Z3924,Z942,Z942⟩,Z1636,(R u43 Z2388 43),(R Z3099 u122 122)⟩,⟨⟨(R u70 Z1091 70),Z4036,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,(R (R u114 Z2589 114) u122 122),Z3294⟩⟩,⟨⟨⟨Z315,Z3596,Z315,Z315⟩,⟨(R u12 Z1394 12),Z4141,(R u12 Z1394 12),(R u12 Z1394 12)⟩,Z2060,(R Z2779 u50 50)⟩,⟨⟨(R u71 Z726 71),Z3828,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,Z2309,Z2885⟩,⟨⟨Z979,(R Z3948 u90 90),Z979,Z979⟩,(R u65 Z1685 65),(R Z2433 u107 107),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z1139 71),(R Z4055 u90 90),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2630,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3373,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1191,Z4078,Z1191,Z1191⟩,(R u70 Z1944 70),(R u114 Z2674 114)⟩,⟨⟨(R (R Z473 u76 76) u90 90),Z3660,(R (R Z473 u76 76) u90 90),(R (R Z473 u76 76) u90 90)⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,Z2158,Z2808⟩,⟨⟨(R u65 Z828 65),Z3882,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1581,Z2343,(R u121 Z2937 121)⟩,⟨⟨Z1022,Z3987,Z1022,Z1022⟩,(R u43 Z1760 43),Z2472,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u121 Z1258 121),Z4098,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1979,Z2691⟩,⟨⟨Z616,Z3739,Z616,Z616⟩,Z1483,(R u43 Z2231 43),Z2835⟩,⟨⟨Z911,(R Z3910 u27 27),Z911,Z911⟩,Z1616,Z2371,(R u121 Z3038 121)⟩,⟨⟨(R Z1056 u69 69),Z4007,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1826,(R u121 Z2531 121),Z3276⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3528,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1372 u75 75),Z4118,(R Z1372 u75 75),(R Z1372 u75 75)⟩,Z2023,Z2745⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1511,(R (R Z2274 u76 76) u107 107),Z2855⟩,⟨⟨Z949,Z3930,Z949,Z949⟩,Z1640,Z2396,(R Z3104 u122 122)⟩,⟨⟨(R u70 Z1099 70),Z4042,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2594,Z3298⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1410,Z4145,Z1410,Z1410⟩,(R u121 Z2096 121),Z2783⟩,⟨⟨Z739,Z3832,Z739,Z739⟩,Z1561,Z2317,Z2890⟩,⟨⟨Z984,Z3956,Z984,Z984⟩,(R Z1718 u50 50),Z2450,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u71 Z1148 71),(R Z4060 u90 90),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),Z2642,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1156 71),(R Z4065 u27 27),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2647⟩,⟨⟨(R u65 Z399 65),Z3618,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1427 u76 76) u90 90),Z4156,(R (R Z1427 u76 76) u90 90),(R (R Z1427 u76 76) u90 90)⟩,(R Z2112 u107 107),Z2788⟩,⟨⟨(R Z763 u15 15),Z3861,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1566,(R Z2327 u125 125),Z2899⟩,⟨⟨Z991,Z3970,Z991,Z991⟩,Z1730,Z2460,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1200,Z4085,Z1200,Z1200⟩,(R u70 Z1951 70),Z2680⟩,⟨⟨(R u12 Z544 12),Z3708,(R u12 Z544 12),(R u12 Z544 12)⟩,Z1465,(R Z2168 u122 122),Z2814⟩,⟨⟨(R u65 Z837 65),Z3896,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1586,Z2358,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z1035,Z3992,Z1035,Z1035⟩,Z1784,Z2484,Z3265⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u58 Z1287 58),Z4104,(R u58 Z1287 58),(R u58 Z1287 58)⟩,(R u71 Z1997 71),Z2710⟩,⟨⟨(R Z627 u69 69),Z3758,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,Z2237,Z2840⟩,⟨⟨Z928,Z3915,Z928,Z928⟩,Z1621,Z2378,Z3083⟩,⟨⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,(R u114 Z2573 114),Z3281⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3564,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u12 Z1387 12),Z4132,(R u12 Z1387 12),(R u12 Z1387 12)⟩,Z2042,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1528 u90 90),(R (R Z2297 u41 41) u61 61),Z2873⟩,⟨⟨Z972,Z3935,Z972,Z972⟩,(R u65 Z1673 65),Z2416,Z3198⟩,⟨⟨Z1110,Z4047,Z1110,Z1110⟩,Z1880,(R Z2619 u59 59),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1170,(R Z4071 u27 27),Z1170,Z1170⟩,(R u6 Z1921 6),Z2655⟩,⟨⟨(R Z417 u75 75),Z3635,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1436,Z4160,Z1436,Z1436⟩,Z2145,Z2793⟩,⟨⟨(R Z787 u76 76),Z3866,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1571,Z2331,Z2906⟩,⟨⟨Z1000,Z3978,Z1000,Z1000⟩,Z1741,Z2465,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,Z4089,Z1210,Z1210⟩,(R u7 Z1967 7),(R u114 Z2684 114)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3719,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R Z1476 u125 125),(R u43 Z2224 43),Z2819⟩,⟨⟨(R u114 Z875 114),Z3901,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1601,Z2362,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z1043,Z3998,Z1043,Z1043⟩,(R Z1798 u107 107),(R u121 (R u114 Z2516 114) 121),Z3269⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3509,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1350,Z4109,Z1350,Z1350⟩,(R u71 Z2003 71),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1494,(R u12 Z2243 12),Z2845⟩,⟨⟨Z935,Z3921,Z935,Z935⟩,Z1626,(R u43 Z2383 43),Z3096⟩,⟨⟨Z1079,(R Z4033 u27 27),Z1079,Z1079⟩,Z1847,(R u114 Z2583 114),Z3291⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3591,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u12 Z1391 12),Z4137,(R u12 Z1391 12),(R u12 Z1391 12)⟩,Z2051,Z2757⟩,⟨⟨(R u71 Z714 71),Z3823,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2304,Z2882⟩,⟨⟨Z976,Z3941,Z976,Z976⟩,(R u65 Z1681 65),(R Z2429 u107 107),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z1124 7),(R Z4051 u90 90),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,Z2626,Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1178,(R Z4075 u27 27),Z1178,Z1178⟩,(R u70 Z1938 70),Z2665⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,⟨(R (R Z1453 u25 25) u61 61),Z4164,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2152,Z2803⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2340,Z2910⟩,⟨⟨Z1004,(R Z3984 u90 90),Z1004,Z1004⟩,Z1752,Z2469,Z3256⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3436,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1215,Z4094,Z1215,Z1215⟩,(R u7 Z1976 7),(R u114 Z2688 114)⟩,⟨⟨Z610,Z3733,Z610,Z610⟩,(R Z1480 u125 125),(R u43 Z2228 43),Z2824⟩,⟨⟨Z898,(R Z3907 u90 90),Z898,Z898⟩,Z1612,Z2367,(R u121 Z3027 121)⟩,⟨⟨(R Z1053 u69 69),Z4004,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1823,(R u121 Z2525 121),Z3273⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3515,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1369 u75 75),Z4114,(R Z1369 u75 75),(R Z1369 u75 75)⟩,Z2016,Z2736⟩,⟨⟨Z656,Z3786,Z656,Z656⟩,Z1506,Z2266,Z2850⟩,⟨⟨Z945,Z3927,Z945,Z945⟩,Z1637,Z2390,(R Z3100 u122 122)⟩,⟨⟨(R u70 Z1093 70),Z4037,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1851,(R (R u114 Z2591 114) u122 122),Z3295⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3602,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u12 Z1395 12),Z4142,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2061,(R u114 Z2780 114)⟩,⟨⟨(R u71 Z727 71),Z3829,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,Z2311,Z2886⟩,⟨⟨Z980,(R Z3950 u27 27),Z980,Z980⟩,Z1687,(R Z2434 u107 107),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z1142 71),(R Z4057 u90 90),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2632,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3375,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,(R u70 Z1946 70),(R u114 Z2675 114)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3661,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1457,Z2161,Z2809⟩,⟨⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1582,Z2345,(R u121 Z2938 121)⟩,⟨⟨(R Z1025 u5 5),Z3988,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u43 Z1763 43),Z2478,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3446,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u121 Z1260 121),Z4099,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1988 71),Z2693⟩,⟨⟨Z618,Z3741,Z618,Z618⟩,Z1484,(R u43 (R u12 Z2232 12) 43),Z2836⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3911,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1617,Z2372,(R u121 Z3040 121)⟩,⟨⟨Z1057,Z4008,Z1057,Z1057⟩,Z1827,(R u121 Z2532 121),Z3277⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3534,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R Z1373 u75 75),Z4119,(R Z1373 u75 75),(R Z1373 u75 75)⟩,Z2025,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3792,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1516,Z2276,Z2856⟩,⟨⟨Z950,Z3931,Z950,Z950⟩,(R u1 Z1644 1),(R u43 Z2399 43),Z3158⟩,⟨⟨(R u70 Z1100 70),Z4043,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2613,Z3299⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3614,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1419,Z4146,Z1419,Z1419⟩,(R u121 Z2098 121),(R u114 Z2784 114)⟩,⟨⟨(R u12 Z751 12),Z3854,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1562,Z2320,Z2891⟩,⟨⟨Z986,Z3958,Z986,Z986⟩,Z1721,Z2456,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u71 Z1150 71),(R Z4061 u90 90),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1903 u69 69),Z2643,Z3316⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
