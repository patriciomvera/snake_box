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
private def s2477974 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136905775325369) (lf 286725) (lf 286725)) (node (lf 15906250925) (lf 3441021) (lf 15906250925) (lf 15906250925)) (lf 927851487757353094) (lf 53332287299617)) (node (node (lf 401425) (lf 70926889590849) (lf 401425) (lf 401425)) (node (lf 12013838485) (lf 1491089) (lf 12013838485) (lf 12013838485)) (lf 14832771277) (lf 135805726957799)) (node (node (lf 12819112095) (lf 3473689) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026781) (lf 123158187999296) (lf 35738222026781) (lf 35738222026781)) (lf 121510330785941) (lf 1071986469458493610)) (node (node (lf 8486322021408760414342) (lf 3178833) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691421881) (lf 999920078253801626) (lf 9372026984762366017710))) (node (node (node (lf 303109) (lf 141304224653533) (lf 303109) (lf 303109)) (node (lf 11879702699) (lf 1187973) (lf 11879702699) (lf 11879702699)) (lf 128107668906183) (lf 123709890961617)) (node (node (lf 117108525670547) (lf 141304358904001) (lf 117108525670547) (lf 117108525670547)) (node (lf 855785096552530086) (lf 15704662122) (lf 855785096552530086) (lf 855785096552530086)) (lf 100949364644900102929465414) (lf 62129454243913)) (node (node (lf 1008894837821505680) (lf 3309863) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 139100906021021) (lf 119860995244116) (lf 139100906021021) (lf 139100906021021)) (lf 6510288981) (lf 132507057873069)) (node (node (lf 128104984289447) (lf 3490139) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545776) (lf 68725987057693) (lf 111225898279995991998988336))) (node (node (node (lf 237573) (lf 14093889002892771967038) (lf 237573) (lf 237573)) (node (lf 62125695672361) (lf 15033475168) (lf 62125695672361) (lf 62125695672361)) (lf 58829979607107) (lf 1859747)) (node (node (lf 155037179543579) (lf 9482770504547611443392) (lf 155037179543579) (lf 155037179543579)) (node (lf 136901614297257) (lf 126455112319016) (lf 136901614297257) (lf 136901614297257)) (lf 53331750395977) (lf 136904835915977)) (node (node (lf 8338730055520019054755) (lf 3473723) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405487) (lf 128657893703776) (lf 106115691405487) (lf 106115691405487)) (lf 6510288969) (lf 69826572574827)) (node (node (lf 10994520702001000833058) (lf 3539303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235342531) (lf 139103053717709) (lf 132506789224625))) (node (node (node (lf 647185) (lf 1153061708313116862) (lf 647185) (lf 647185)) (node (lf 8855301943827497287824) (lf 1491079) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1053962173263995074) (lf 129757943185604)) (node (node (lf 2214830107) (lf 3178765) (lf 2214830107) (lf 2214830107)) (node (lf 105016045559979) (lf 16912924796) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 61030211084331)) (node (node (lf 56628003282983) (lf 3195205) (lf 56628003282983) (lf 56628003282983)) (node (lf 9371810785588751548590) (lf 139654083887216) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1558297154291458122) (lf 140203907735787)) (node (node (lf 1417261) (lf 3482023) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 8523604059) (lf 1024085)))) (node (node (node (node (lf 1335429) (lf 136904835801273) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 3359103) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 106390194929471084095471648)) (node (node (lf 1450129) (lf 70926621089889) (lf 1450129) (lf 1450129)) (node (lf 12684927125) (lf 12886089792) (lf 12684927125) (lf 12684927125)) (lf 15906611405) (lf 135805324288167)) (node (node (lf 14966841503) (lf 3195163) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311917) (lf 136352327729216) (lf 68723839311917) (lf 68723839311917)) (lf 119311307415701) (lf 68727060930667)) (node (node (lf 57727649128487) (lf 3391829) (lf 57727649128487) (lf 57727649128487)) (lf 106115691389089) (lf 53332555817045) (lf 9372022478413690945710))) (node (node (node (lf 1351813) (lf 140754468831452) (lf 1351813) (lf 1351813)) (node (lf 11745452199) (lf 1491077) (lf 11745452199) (lf 11745452199)) (lf 119310502109321) (lf 123709890896033)) (node (node (lf 270357) (lf 141304224751809) (lf 270357) (lf 270357)) (node (lf 1107989974287311014) (lf 16644186232) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16040730831) (lf 57731273269289)) (node (node (lf 2617548835) (lf 3506473) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472877) (lf 131955623329876) (lf 139101174472877) (lf 139101174472877)) (lf 6510288969) (lf 139104127639757)) (node (node (lf 128105521225897) (lf 3375457) (lf 128105521225897) (lf 128105521225897)) (lf 9445602263833815416992) (lf 139103322218715) (lf 141303419363565))) (node (node (node (lf 9887797121271134814212) (lf 141304358953183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 91882494649641645491191824) (lf 15704563818) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113813212455107) (lf 15772442819)) (node (node (lf 102814874558611) (lf 3195139) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184553) (lf 138549740404776) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 16175145161)) (node (node (lf 11342749859) (lf 3162431) (lf 11342749859) (lf 11342749859)) (node (lf 106115691372703) (lf 139653010145376) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930389) (lf 62129856897103)) (node (node (lf 102815948431523) (lf 3457387) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 9298167940976811344028) (lf 9445818464107209818288))) (node (node (node (lf 1433745) (lf 70927023841401) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 14228185172) (lf 1466531) (lf 1466531)) (lf 7315497035) (lf 129757942939812)) (node (node (lf 10805813403) (lf 3293453) (lf 10805813403) (lf 10805813403)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (lf 14698586323) (lf 1630363545496281130)) (node (node (lf 96218610196643) (lf 3375433) (lf 96218610196643) (lf 96218610196643)) (lf 9371806279240076607646) (lf 122610379350227) (lf 132507192058063)) (node (node (lf 3288703013) (lf 3375481) (lf 3288703013) (lf 3288703013)) (lf 5302198343) (lf 140202833862875) (lf 17114783975)))) (node (node (node (node (lf 1597575) (lf 1121531562716496056) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 3473791) (lf 4228259887) (lf 4228259887)) (lf 99135754527523827993837576) (lf 123710025212113)) (node (node (lf 14161191059) (lf 141304359002361) (lf 14161191059) (lf 14161191059)) (node (lf 103366039732372) (lf 14228267092) (lf 103366039732372) (lf 103366039732372)) (lf 5436465223) (lf 9076870068535266394310)) (node (node (lf 6509830173) (lf 3522851) (lf 6509830173) (lf 6509830173)) (node (lf 12953559227) (lf 119860189937736) (lf 12953559227) (lf 12953559227)) (lf 972894631594852500) (lf 68726792478765)) (node (node (lf 89464347790445215167578120) (lf 3424599) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171377) (lf 68725718605909) (lf 62129856913457))) (node (node (node (lf 1630343) (lf 139104060407996) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 12885991488) (lf 16040452263) (lf 16040452263)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 466953) (lf 141303956250849) (lf 466953) (lf 466953)) (node (lf 66524816023593) (lf 17046839422) (lf 66524816023593) (lf 66524816023593)) (lf 14966972615) (lf 66527500509225)) (node (node (lf 11476967587) (lf 3326251) (lf 11476967587) (lf 11476967587)) (node (lf 9298023808194401632412) (lf 123159932829786) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 729161) (lf 16175177901)) (node (node (lf 8560118005452542083208) (lf 3490145) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 121510733455517) (lf 132507192074417))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 132504104607919) (lf 16644087928) (lf 132504104607919) (lf 132504104607919)) (lf 129206375243971) (lf 15638225061)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064422427) (lf 13423263816) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573321) (lf 15638012073)) (node (node (lf 1351843) (lf 3408193) (lf 1351843) (lf 1351843)) (node (lf 105015911309487) (lf 138553901154406) (lf 105015911309487) (lf 105015911309487)) (lf 123159866671304) (lf 69826438324327)) (node (node (lf 129204361715875) (lf 3244397) (lf 129204361715875) (lf 129204361715875)) (lf 13490495683) (lf 1826911) (lf 2023635))) (node (node (node (lf 1695879) (lf 70927023808625) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 15704580202) (lf 12282388627) (lf 12282388627)) (lf 6241755205) (lf 57731273252903)) (node (node (lf 10805813397) (lf 3244303) (lf 10805813397) (lf 10805813397)) (node (lf 102816351084699) (lf 128655343566906) (lf 102816351084699) (lf 102816351084699)) (lf 14698569875) (lf 131407546245323)) (node (node (lf 127005338443943) (lf 3490121) (lf 127005338443943) (lf 127005338443943)) (lf 70922862583841) (lf 121510733439131) (lf 140203773485287)) (node (node (lf 7315365933) (lf 3473785) (lf 7315365933) (lf 7315365933)) (lf 56630151012419) (lf 140202699612367) (lf 2039929)))) (node (node (node (node (lf 873787397950718084) (lf 8389500989) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228243495) (lf 1106053) (lf 4228243495) (lf 4228243495)) (lf 119310502125765) (lf 141302345490649)) (node (node (lf 1220629) (lf 141304358969585) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 15033573472) (lf 135802505339063) (lf 135802505339063)) (lf 7449731147) (lf 9076870068535266164902)) (node (node (lf 123705863954589) (lf 3309861) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107373) (lf 131954818023496) (lf 12685107373) (lf 12685107373)) (lf 778329) (lf 13429788193594314162220)) (node (node (lf 97318121824421) (lf 3359067) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 53332555767885) (lf 62129454063665))) (node (node (node (lf 900799099506311300) (lf 69826438225983) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622121) (lf 14228168788) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 10330573028833030733832) (lf 9482770506747171700960) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 12416639145) (lf 109962437656616) (lf 12416639145) (lf 12416639145)) (lf 1712209) (lf 15638257833)) (node (node (lf 12013854883) (lf 3178801) (lf 12013854883) (lf 12013854883)) (node (lf 69823350956079) (lf 136354072559706) (lf 69823350956079) (lf 69823350956079)) (lf 6510288981) (lf 16980484269)) (node (node (lf 58826892337187) (lf 3408231) (lf 58826892337187) (lf 58826892337187)) (lf 14161584323) (lf 139103322218709) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 132504104607913) (lf 17046741118) (lf 132504104607913) (lf 132504104607913)) (lf 129207314800843) (lf 15906709701)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834534455803985946) (lf 15436529766) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178579145) (lf 136904835670185)) (node (node (lf 1417381) (lf 3522881) (lf 1417381) (lf 1417381)) (node (lf 140200551866527) (lf 138554169589866) (lf 140200551866527) (lf 140200551866527)) (lf 1794139) (lf 69826438324271)) (node (node (lf 1053937981860438178) (lf 3375473) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 6510338127) (lf 1728691))) (node (node (node (lf 927837191354318982) (lf 70927023743041) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416606373) (lf 17046757502) (lf 12416606373) (lf 12416606373)) (lf 13758980293) (lf 1612345848116068390)) (node (node (lf 14832345237) (lf 3178773) (lf 14832345237) (lf 14832345237)) (node (lf 846779546229620890) (lf 139650460008506) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237843) (lf 131407411765419)) (node (node (lf 127005875298467) (lf 3244363) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228421268288241696) (lf 122610245001371) (lf 140203773485231)) (node (node (lf 12684992683) (lf 3219847) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 1144037465621381278) (lf 141303956299993))))) (node (node (node (node (node (lf 548869) (lf 141303956185305) (lf 548869) (lf 548869)) (node (lf 12684992677) (lf 3473789) (lf 12684992677) (lf 12684992677)) (lf 1035937878814244998) (lf 106390194929471084095537232)) (node (node (lf 663569) (lf 70926889525345) (lf 663569) (lf 663569)) (node (lf 12685090981) (lf 12482723857) (lf 12685090981) (lf 12685090981)) (lf 15906513101) (lf 131407277777095)) (node (node (lf 14966595743) (lf 3490073) (lf 14966595743) (lf 14966595743)) (node (lf 68723839311931) (lf 126456722931776) (lf 68723839311931) (lf 68723839311931)) (lf 117112149942421) (lf 1062978719843958954)) (node (node (lf 8486322024707362447494) (lf 3244369) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421857) (lf 990912328639266970) (lf 8855513644349823500462))) (node (node (node (lf 565253) (lf 141304224653501) (lf 565253) (lf 565253)) (node (lf 11879702695) (lf 11274616837) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 141302345474265)) (node (node (lf 14295408787) (lf 141304358772929) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 16107044881) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14027448523) (lf 62129454243881)) (node (node (lf 1008911880453079184) (lf 3375401) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953559213) (lf 123159530176596) (lf 12953559213) (lf 12953559213)) (lf 5973385289) (lf 16980484331)) (node (node (lf 128105521160359) (lf 3539291) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545760) (lf 105181121531399715324264476) (lf 111225898279995991730552880))) (node (node (node (lf 368645) (lf 14093889002892771967038) (lf 368645) (lf 368645)) (node (lf 62126769446957) (lf 15435874309) (lf 62126769446957) (lf 62126769446957)) (lf 12175256455500821782594) (lf 15772475619)) (node (node (lf 87421711769747) (lf 9482761497348356702400) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 128654135607336) (lf 12953526441) (lf 12953526441)) (lf 62127843418185) (lf 136904835915945)) (node (node (lf 1351717) (lf 3522875) (lf 1351717) (lf 1351717)) (node (lf 106115691405471) (lf 131956428636256) (lf 106115691405471) (lf 106115691405471)) (lf 8120967257) (lf 62129856929871)) (node (node (lf 10994736874783114616866) (lf 3359083) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161633475) (lf 139103053717661) (lf 9445818464107210014928))) (node (node (node (lf 647215) (lf 9445881518900173848766) (lf 647215) (lf 647215)) (node (lf 8855301943827363070096) (lf 12483354682) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1679437) (lf 129757943185572)) (node (node (lf 4093878299) (lf 3195149) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 17047142526) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 59930564976683)) (node (node (lf 56628003266595) (lf 3227973) (lf 56628003266595) (lf 56628003266595)) (node (lf 9371810785588751548574) (lf 138555109113976) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1558297154291458074) (lf 132507192090831)) (node (node (lf 3288703019) (lf 3506545) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 69825364451407) (lf 17114800375)))) (node (node (node (node (lf 1597573) (lf 1153058410315186392) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (lf 48933703852103) (lf 106390194929471083827036192)) (node (node (lf 1712273) (lf 70926621089857) (lf 1712273) (lf 1712273)) (node (lf 103366442500260) (lf 13422362641) (lf 103366442500260) (lf 103366442500260)) (lf 8707854109071898132676) (lf 128108608413863)) (node (node (lf 999903581619609754) (lf 3277083) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 68723839311901) (lf 138551351017536) (lf 68723839311901) (lf 68723839311901)) (lf 121510330671253) (lf 62129722712141)) (node (node (lf 31338833174537) (lf 3424597) (lf 31338833174537) (lf 31338833174537)) (lf 141300197744825) (lf 53332555817037) (lf 1974385))) (node (node (node (lf 1613957) (lf 140754468831420) (lf 1613957) (lf 1613957)) (node (lf 12819226795) (lf 12482723845) (lf 12819226795) (lf 12819226795)) (lf 128107668971721) (lf 141302345441489)) (node (node (lf 270345) (lf 141304224686305) (lf 270345) (lf 270345)) (node (lf 1107989974220161190) (lf 16912449553) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 13893198023) (lf 66528037642313)) (node (node (lf 2886000675) (lf 3522857) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472861) (lf 136353669906516) (lf 139101174472861) (lf 139101174472861)) (lf 8120967257) (lf 139104127639725)) (node (node (lf 6789194545579406164104) (lf 3408225) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 123709890977949) (lf 132507192107217))) (node (node (node (lf 1286289) (lf 141304358953151) (lf 1286289) (lf 1286289)) (node (lf 106114751783085) (lf 16107044869) (lf 106114751783085) (lf 106114751783085)) (lf 120410416455883) (lf 15772442787)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120780456) (lf 139649252048936) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 101553901283135817486237712) (lf 16175145129)) (node (node (lf 11342749859) (lf 3277119) (lf 11342749859) (lf 11342749859)) (node (lf 140200686117047) (lf 128658296356966) (lf 140200686117047) (lf 140200686117047)) (lf 136903762026697) (lf 62129856897071)) (node (node (lf 129204227498147) (lf 3506539) (lf 129204227498147) (lf 129204227498147)) (lf 11953868503918561476612) (lf 9298167940976811278492) (lf 9445818464106941382832))) (node (node (node (lf 1695889) (lf 70927023841393) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 14630838362) (lf 1466515) (lf 1466515)) (lf 5436448837) (lf 1892455)) (node (node (lf 10537361557) (lf 3326221) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (lf 14295916739) (lf 13355938164705535279146)) (node (node (lf 100616656707747) (lf 3408201) (lf 100616656707747) (lf 100616656707747)) (lf 1581121) (lf 122610379350219) (lf 132507192058031)) (node (node (lf 7315267629) (lf 3408249) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 123710025195679) (lf 17114783927)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 3506559) (lf 7449485359) (lf 7449485359)) (lf 99135754527527676485877768) (lf 141302345490653)) (node (node (lf 12013756563) (lf 141304359002353) (lf 12013756563) (lf 12013756563)) (node (lf 103366442385556) (lf 14630469649) (lf 103366442385556) (lf 103366442385556)) (lf 6376005711) (lf 9076870068535266394278)) (node (node (lf 53330676293661) (lf 3178789) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187757) (lf 123158724870216) (lf 106115557187757) (lf 106115557187757)) (lf 990909030104334484) (lf 68727060930637)) (node (node (lf 89464347826474012186542088) (lf 3473751) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171361) (lf 51133398294557) (lf 62129856716849))) (node (node (node (lf 1122313) (lf 1153060608667254972) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 13422362629) (lf 16040583343) (lf 16040583343)) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 729145) (lf 141303956250817) (lf 729145) (lf 729145)) (node (lf 8120705081) (lf 12215189544) (lf 8120705081) (lf 8120705081)) (lf 16040714439) (lf 16175145191)) (node (node (lf 12013838499) (lf 3522861) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 126458467762266) (lf 1564735) (lf 1564735)) (lf 991321) (lf 139104396091597)) (node (node (lf 8560118009301034123400) (lf 3514795) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1450199766641705027) (lf 139103053766861) (lf 141303419363537))) (node (node (node (lf 1417349) (lf 140204310388959) (lf 1417349) (lf 1417349)) (node (lf 106114751766697) (lf 16912449541) (lf 106114751766697) (lf 106114751766697)) (lf 129207314784459) (lf 15906660549)) (node (node (lf 120409073901723) (lf 3326211) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 14228570196) (lf 34638576050203) (lf 34638576050203)) (lf 132505178595529) (lf 136905372803273)) (node (node (lf 11611218085) (lf 3440961) (lf 11611218085) (lf 11611218085)) (node (lf 105015911309471) (lf 139653412798566) (lf 105015911309471) (lf 105015911309471)) (lf 136354476007636) (lf 61030076833871)) (node (node (lf 129205167055019) (lf 3309933) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 6510338139) (lf 2023603))) (node (node (node (lf 1433759) (lf 70927023808609) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 16107233392) (lf 12550824099) (lf 12550824099)) (lf 7315497029) (lf 61029808136231)) (node (node (lf 12684894365) (lf 3260687) (lf 12684894365) (lf 12684894365)) (node (lf 855787295844221098) (lf 131953878499386) (lf 855787295844221098) (lf 855787295844221098)) (lf 981901281160872082) (lf 131407546245291)) (node (node (lf 127005875314855) (lf 3539273) (lf 127005875314855) (lf 127005875314855)) (lf 35738221944865) (lf 121510733373595) (lf 131407411994831)) (node (node (lf 90673421238059478307651620) (lf 3506553) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6912794691) (lf 140202699612319) (lf 8658034777)))) (node (node (node (node (lf 1089541) (lf 8389369917) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 139269) (lf 7449468967) (lf 7449468967)) (lf 128106595147973) (lf 123710025179297)) (node (node (lf 5704491029) (lf 141304358969569) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669479) (lf 15435874321) (lf 135802102669479) (lf 135802102669479)) (lf 6375989319) (lf 9076870067985174806694)) (node (node (lf 123708011454623) (lf 3162407) (lf 123708011454623) (lf 123708011454623)) (node (lf 12685107357) (lf 136352864600136) (lf 12685107357) (lf 12685107357)) (lf 778311) (lf 16175177963)) (node (node (lf 101716168335525) (lf 3391835) (lf 101716168335525) (lf 101716168335525)) (lf 106115288670369) (lf 68725987057749) (lf 111225898279995991999184976))) (node (node (node (lf 237585) (lf 1720445434923434078) (lf 237585) (lf 237585)) (node (lf 62125695688745) (lf 14630469637) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 1892579)) (node (node (lf 1269787) (lf 9482770506747171700928) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 116559507521576) (lf 16711622839) (lf 16711622839)) (lf 53331750412361) (lf 136905372803303)) (node (node (lf 15235080355) (lf 3359035) (lf 15235080355) (lf 15235080355)) (node (lf 69823216705583) (lf 138553095848026) (lf 69823216705583) (lf 69823216705583)) (lf 66526426865737) (lf 9298240007368015970476)) (node (node (lf 58827831877675) (lf 3424615) (lf 58827831877675) (lf 58827831877675)) (lf 15235326147) (lf 123709890928797) (lf 141303419347121))) (node (node (node (lf 1679533) (lf 1153061708850118878) (lf 1679533) (lf 1679533)) (node (lf 7084346957107568115856) (lf 1105937) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314768067) (lf 15906709669)) (node (node (lf 981886983952629915) (lf 3514795) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1414163272302936090) (lf 15704965226) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353741) (lf 9150666052579047833768)) (node (node (lf 1368103) (lf 3547567) (lf 1368103) (lf 1368103)) (node (lf 140200551833775) (lf 139653681234026) (lf 140200551833775) (lf 140200551833775)) (lf 52233044189259) (lf 69826438291535)) (node (node (lf 1053944579064430763) (lf 3408241) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13758963909) (lf 8523620447) (lf 135255098540210))) (node (node (node (lf 1187857) (lf 70927023611969) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 11274616849) (lf 12416606357) (lf 12416606357)) (lf 14832738507) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3277077) (lf 14832607389) (lf 14832607389)) (node (lf 855786745484361882) (lf 109964048269376) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307530437) (lf 129207851638955)) (node (node (lf 127005875364007) (lf 3260747) (lf 127005875364007) (lf 127005875364007)) (lf 96718788228421268288176160) (lf 120410684874907) (lf 140203773452495)) (node (node (lf 15906218155) (lf 3375485) (lf 15906218155) (lf 15906218155)) (lf 127007083520195) (lf 1144036915530023070) (lf 141303956299961))))) (node (node (node (node (node (lf 141841429446660) (lf 141303956185273) (lf 141841429446660) (lf 141841429446660)) (node (lf 15906218149) (lf 3506557) (lf 15906218149) (lf 15906218149)) (lf 1035941177416278150) (lf 106389051217826615441096736)) (node (node (lf 1187977) (lf 70926889525313) (lf 1187977) (lf 1187977)) (node (lf 12685090965) (lf 12483436602) (lf 12685090965) (lf 12685090965)) (lf 14832738501) (lf 131407277777063)) (node (node (lf 12819095707) (lf 3522841) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860077) (lf 128655746220096) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237829) (lf 1071985919098699946)) (node (node (lf 8486322024707295297670) (lf 3342673) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 999919527894007962) (lf 9372026984762365821102))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 12819243183) (lf 11275378728) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 123709890961569)) (node (node (lf 14295474325) (lf 141304224751857) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287311026) (lf 16107315312) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 14027448519) (lf 66527500755017)) (node (node (lf 1008911880453062800) (lf 3424553) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12953559197) (lf 126458065109076) (lf 12953559197) (lf 12953559197)) (lf 8120901717) (lf 15906726093)) (node (node (lf 128105521160357) (lf 3178845) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 123709890978005) (lf 111225898279994892218925104))) (node (node (node (lf 630789) (lf 1720444884026638398) (lf 630789) (lf 630789)) (node (lf 62126769446953) (lf 15436128358) (lf 62126769446953) (lf 62126769446953)) (lf 12175328513094859710530) (lf 15504007363)) (node (node (lf 102815008792731) (lf 3162371) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 131952670539816) (lf 16711688377) (lf 16711688377)) (lf 62128917192781) (lf 128108608430249)) (node (node (lf 24741763391523) (lf 3277117) (lf 24741763391523) (lf 24741763391523)) (node (lf 140200686117051) (lf 136354475212896) (lf 140200686117051) (lf 140200686117051)) (lf 8120901705) (lf 62129856929839)) (node (node (lf 102816082665643) (lf 3391851) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 9298167940976811344076) (lf 9445818464107210014896))) (node (node (node (lf 148439304618000) (lf 1148553160883421374) (lf 148439304618000) (lf 148439304618000)) (node (lf 1499315) (lf 12886007872) (lf 1499315) (lf 1499315)) (lf 5436448843) (lf 127558517031076)) (node (node (lf 4093911069) (lf 3244301) (lf 4093911069) (lf 4093911069)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (lf 8855446076609906933904) (lf 61030076604459)) (node (node (lf 1324083581899038754) (lf 3342661) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 9371810785588751483038) (lf 139654620758136) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1558296054712582170) (lf 132507192090799)) (node (node (lf 4094009387) (lf 3539313) (lf 4094009387) (lf 4094009387)) (lf 4899528771) (lf 8523604047) (lf 16712130791)))) (node (node (node (node (lf 1204359) (lf 1153058410315186360) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 3408255) (lf 3288719403) (lf 3288719403)) (lf 99135754527527676485877828) (lf 106390194929469984315408416)) (node (node (lf 10403094675) (lf 70926620958785) (lf 10403094675) (lf 10403094675)) (node (lf 103366442500244) (lf 13422960712) (lf 103366442500244) (lf 103366442500244)) (lf 1695823) (lf 131407143526599)) (node (node (lf 1318945) (lf 3178785) (lf 1318945) (lf 1318945)) (node (lf 11658900734477227884572) (lf 139650862661696) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 990910679573217476) (lf 62129722712109)) (node (node (lf 89462576903014139050622984) (lf 3359063) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691323553) (lf 68725987057755) (lf 70926084202605))) (node (node (node (lf 1122439) (lf 140754468700348) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 12483338298) (lf 16040452267) (lf 16040452267)) (lf 119311039013001) (lf 123709622460577)) (node (node (lf 466977) (lf 141304224686273) (lf 466977) (lf 466977)) (node (lf 1515577) (lf 16912621692) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 66528037642281)) (node (node (lf 1306066984232058915) (lf 3195179) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 16980091053) (lf 138552693194836) (lf 16980091053) (lf 16980091053)) (lf 794713) (lf 16980517101)) (node (node (lf 8560118009301034123428) (lf 3440993) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 121510733455565) (lf 141303419363561))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 132503030849709) (lf 16107217008) (lf 132503030849709) (lf 132503030849709)) (lf 129206509478091) (lf 15906709731)) (node (node (lf 120409073885339) (lf 3227907) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 12483739706) (lf 1531963) (lf 1531963)) (lf 101553901350691461298487312) (lf 16712016073)) (node (node (lf 11611185315) (lf 3350935) (lf 11611185315) (lf 11611185315)) (node (lf 140200686117039) (lf 131956831289446) (lf 140200686117039) (lf 140200686117039)) (lf 136904298930377) (lf 69826572574799)) (node (node (lf 129205167038635) (lf 3539307) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 9298154428528259072156) (lf 9445818463007429755056))) (node (node (node (lf 1302663) (lf 70927023841377) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 15033491552) (lf 12550856883) (lf 12550856883)) (lf 6241787981) (lf 61029942616135)) (node (node (lf 12684861595) (lf 3162383) (lf 12684861595) (lf 12684861595)) (node (lf 105015911276699) (lf 123157785346106) (lf 105015911276699) (lf 105015911276699)) (lf 14295916691) (lf 1630362445917274154)) (node (node (lf 127004935774371) (lf 3424585) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260913) (lf 122610379350171) (lf 140203907735759)) (node (node (lf 4094009381) (lf 3424633) (lf 4094009381) (lf 4094009381)) (lf 6912811079) (lf 140202833862863) (lf 16577781943)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 3539327) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485861384) (lf 123710025212065)) (node (node (lf 14161240211) (lf 141304359002337) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 14630920282) (lf 105015777091763) (lf 105015777091763)) (lf 7449747535) (lf 8781695141208057757862)) (node (node (lf 6510092321) (lf 3195173) (lf 6510092321) (lf 6510092321)) (node (lf 106115557187741) (lf 126457259802696) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573102740) (lf 68727060930605)) (node (node (lf 89464347826477860678582280) (lf 3490135) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728441) (lf 68725718605901) (lf 70926084186193))) (node (node (node (lf 4899282953) (lf 2089087) (lf 4899282953) (lf 4899282953)) (node (lf 8781505959783715651750) (lf 13422862408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 3825475593) (lf 141303956119745) (lf 3825475593) (lf 3825475593)) (node (lf 8120639529) (lf 102265856147496) (lf 8120639529) (lf 8120639529)) (lf 16040845519) (lf 16712016103)) (node (node (lf 15235063971) (lf 3440943) (lf 15235063971) (lf 15235063971)) (node (lf 35738356244527) (lf 128657491050586) (lf 35738356244527) (lf 35738356244527)) (lf 53332287332425) (lf 139104396091565)) (node (node (lf 8560118009301034107016) (lf 3539297) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 139103053766813) (lf 132507191877809))) (node (node (node (lf 1679493) (lf 140204310388927) (lf 1679493) (lf 1679493)) (node (lf 132503030833321) (lf 16912523388) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 15906660517)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371881812010) (lf 14631223386) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353743) (lf 136905372803241)) (node (node (lf 11611218085) (lf 3473729) (lf 11611218085) (lf 11611218085)) (node (lf 140200551866551) (lf 131957099724906) (lf 140200551866551) (lf 140200551866551)) (lf 136354006204616) (lf 61030076833839)) (node (node (lf 129205167022243) (lf 3342701) (lf 129205167022243) (lf 129205167022243)) (lf 13758931139) (lf 53332690034767) (lf 1859795))) (node (node (node (lf 1695903) (lf 70927023808577) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 16644104312) (lf 12550824083) (lf 12550824083)) (lf 7315628109) (lf 1612349146718330950)) (node (node (lf 14832378013) (lf 3293455) (lf 14832378013) (lf 14832378013)) (node (lf 855787295844221082) (lf 136351925076026) (lf 855787295844221082) (lf 855787295844221082)) (lf 1744981) (lf 130307900137643)) (node (node (lf 100617059360931) (lf 3162443) (lf 100617059360931) (lf 100617059360931)) (lf 70922862469153) (lf 122610245066955) (lf 131407411994799)) (node (node (lf 11879686315) (lf 3539321) (lf 11879686315) (lf 11879686315)) (lf 6912860231) (lf 1144037465621479630) (lf 13872528070709319761976)))) (node (node (node (node (lf 73733) (lf 68726792364093) (lf 73733) (lf 73733)) (node (lf 7449600047) (lf 1187845) (lf 7449600047) (lf 7449600047)) (lf 119311039013063) (lf 141302345490641)) (node (node (lf 1243039678521843716) (lf 141304358969537) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105015642841255) (lf 15436226662) (lf 105015642841255) (lf 105015642841255)) (lf 7449731143) (lf 1908841)) (node (node (lf 123708011454621) (lf 3211559) (lf 123708011454621) (lf 123708011454621)) (node (lf 16980091067) (lf 138551887888456) (lf 16980091067) (lf 16980091067)) (lf 188022797303878) (lf 139104396091627)) (node (node (lf 128104447402149) (lf 3440987) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695665) (lf 53332555767837) (lf 111225898279995991999184944))) (node (node (node (lf 368657) (lf 1720445434923434046) (lf 368657) (lf 368657)) (node (lf 62126769446959) (lf 14630821978) (lf 62126769446959) (lf 62126769446959)) (lf 58829979623499) (lf 1925347)) (node (node (lf 50031738724379) (lf 9482770506747171569856) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (lf 62127843434569) (lf 132506789404873)) (node (node (lf 12013887651) (lf 3391803) (lf 12013887651) (lf 12013887651)) (node (lf 1432179870104240174) (lf 139652607492186) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 8120901717) (lf 1957999)) (node (node (lf 58827831894059) (lf 3457383) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 139103322218701) (lf 141303419314385))) (node (node (node (lf 918828892453732484) (lf 1153061708850118846) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8855234388183685070992) (lf 1187975) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 981897982156300482) (lf 15637979301)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814563866) (lf 16107618416) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132506252353737) (lf 1925227)) (node (node (lf 25841275035683) (lf 3391811) (lf 25841275035683) (lf 25841275035683)) (node (lf 140200551833759) (lf 136355548954736) (lf 140200551833759) (lf 140200551833759)) (lf 52233044189211) (lf 69826438291503)) (node (node (lf 1053944578930204834) (lf 3441009) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14295834821) (lf 69825498701903) (lf 1024121))) (node (node (node (lf 139273) (lf 70926889590897) (lf 139273) (lf 139273)) (node (lf 12685041829) (lf 11275477032) (lf 12685041829) (lf 12685041829)) (lf 15906480331) (lf 1612349146650951718)) (node (node (lf 8117414157133615939732) (lf 3375385) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548349) (lf 116561118134336) (lf 1548349) (lf 1548349)) (lf 119311307530389) (lf 1071986469458690250)) (node (node (lf 6715398561535624495238) (lf 3342667) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96718788228421268019740704) (lf 999920078253867210) (lf 140203773452463)) (node (node (lf 11879686309) (lf 3391869) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 1843297) (lf 136905775456473))))) (node (node (node (node (node (lf 1204357) (lf 141303956054201) (lf 1204357) (lf 1204357)) (node (lf 15906349229) (lf 3539325) (lf 15906349229) (lf 15906349229)) (lf 1035941177349128326) (lf 106390194929471084095537184)) (node (node (lf 1319057) (lf 70926889394241) (lf 1319057) (lf 1319057)) (node (lf 12416491669) (lf 12885426193) (lf 12416491669) (lf 12416491669)) (lf 15906480325) (lf 135805324288199)) (node (node (lf 14966579355) (lf 3162395) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860061) (lf 131954281152576) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237781) (lf 1941613)) (node (node (lf 1384489) (lf 3375445) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 1810525) (lf 9372026984762097385646))) (node (node (node (lf 1220741) (lf 139104127525053) (lf 1220741) (lf 1220741)) (node (lf 16040468655) (lf 1490949) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 141302345474257)) (node (node (lf 954848892909928580) (lf 141304224751841) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685277862) (lf 16643981329) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14966989007) (lf 66527500754985)) (node (node (lf 1335331) (lf 3457321) (lf 1335331) (lf 1335331)) (node (lf 16980123837) (lf 128657088397396) (lf 16980123837) (lf 16980123837)) (lf 729173) (lf 15906726061)) (node (node (lf 101716705222793) (lf 3318163) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933327044768) (lf 123709890977997) (lf 132507192107241))) (node (node (node (lf 630813) (lf 141304358953199) (lf 630813) (lf 630813)) (node (lf 91882494582086001678942224) (lf 15704342533) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12175328519691929477186) (lf 15504007331)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 136350717116456) (lf 16711622825) (lf 16711622825)) (lf 62128917192777) (lf 16712081641)) (node (node (lf 1315075282931302404) (lf 3309885) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 106115691372719) (lf 138553498501216) (lf 106115691372719) (lf 106115691372719)) (lf 123709622493385) (lf 69826572574823)) (node (node (lf 129204361732267) (lf 3441003) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 8265136760400524181660) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 2105473) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 13422878792) (lf 1532083) (lf 1532083)) (lf 5167996997) (lf 129757540286628)) (node (node (lf 6241394717) (lf 3260685) (lf 6241394717) (lf 6241394717)) (node (lf 103916399648923) (lf 109963645616186) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609772716176) (lf 1630363545496281162)) (node (node (lf 1324114368627269666) (lf 3342663) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 9371810785588483047582) (lf 139654889193596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1558297154224209946) (lf 140203907735783)) (node (node (lf 7315234859) (lf 3252619) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 123710025195727) (lf 16712130743)))) (node (node (node (node (lf 1335431) (lf 1153058410315055288) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 3441023) (lf 3288719399) (lf 3288719399)) (lf 99135754491495030974873608) (lf 123710025212121)) (node (node (lf 12013707411) (lf 70926084087873) (lf 12013707411) (lf 12013707411)) (node (lf 101167016476820) (lf 14227767313) (lf 101167016476820) (lf 101167016476820)) (lf 5436465227) (lf 131407143297191)) (node (node (lf 4362346525) (lf 3391779) (lf 4362346525) (lf 4362346525)) (node (lf 11658900736126696652828) (lf 116561655005256) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 990910679573217428) (lf 68726792478797)) (node (node (lf 89464347826477860678582308) (lf 3408215) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744817) (lf 53332555816989) (lf 62129856946225))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 12885426181) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 729121) (lf 141304224555201) (lf 729121) (lf 729121)) (node (lf 4362543145) (lf 17046683665) (lf 4362543145) (lf 4362543145)) (lf 16040714443) (lf 62129453998121)) (node (node (lf 11208532131) (lf 3260715) (lf 11208532131) (lf 11208532131)) (node (lf 16980091037) (lf 139652204838996) (lf 16980091037) (lf 16980091037)) (lf 8120901705) (lf 16175177933)) (node (node (lf 8560081976655523119240) (lf 3473761) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 139103053766869) (lf 132507192074449))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 106114751783081) (lf 16643981317) (lf 106114751783081) (lf 106114751783081)) (lf 120410282221763) (lf 15638225093)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 12886392896) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573325) (lf 16712016041)) (node (node (lf 11611185315) (lf 3375425) (lf 11611185315) (lf 11611185315)) (node (lf 140200686117023) (lf 136354877866086) (lf 140200686117023) (lf 140200686117023)) (lf 1117015867454554312) (lf 69826572574767)) (node (node (lf 102816082649251) (lf 3178861) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 9298167940976408625308) (lf 2023651))) (node (node (node (lf 1433735) (lf 70927023841345) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 15436144742) (lf 12282388643) (lf 12282388643)) (lf 7315529805) (lf 61029942616103)) (node (node (lf 14832345243) (lf 3211535) (lf 14832345243) (lf 14832345243)) (node (lf 105015911211163) (lf 126456320278586) (lf 105015911211163) (lf 105015911211163)) (lf 14698569923) (lf 1630363545428901930)) (node (node (lf 100617059377319) (lf 3457353) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 121510733439179) (lf 140203907735727)) (node (node (lf 7315234853) (lf 3449251) (lf 7315234853) (lf 7315234853)) (lf 5302181955) (lf 140202833862815) (lf 1144050661371723958)))) (node (node (node (node (lf 1597603) (lf 8389501021) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 1105925) (lf 4228243499) (lf 4228243499)) (lf 114912455614661) (lf 123710025179345)) (node (node (lf 945853788618653843) (lf 141304359002305) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015777091751) (lf 15033171985) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 9076843046387410583718)) (node (node (lf 10625756967207516209168) (lf 3227941) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 139101174472891) (lf 128656283091016) (lf 139101174472891) (lf 139101174472891)) (lf 6376071239) (lf 13429788191944845393964)) (node (node (lf 89464347826477860678565896) (lf 3539287) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728433) (lf 68725718605853) (lf 62129722499121))) (node (node (node (lf 756683911430455428) (lf 70927023595583) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1450033) (lf 14227767301) (lf 1450033) (lf 1450033)) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 5972959241) (lf 141303419248833) (lf 5972959241) (lf 5972959241)) (node (lf 12953526455) (lf 105564391079976) (lf 12953526455) (lf 12953526455)) (lf 8781650092566125297862) (lf 15638257865)) (node (node (lf 11476983971) (lf 3522863) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956091) (lf 131956025983066) (lf 69823350956091) (lf 69823350956091)) (lf 66526963769429) (lf 16980484301)) (node (node (lf 1400875) (lf 3359079) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 123709890928845) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 140204310257855) (lf 1417373) (lf 1417373)) (node (lf 132504104607917) (lf 17046683653) (lf 132504104607917) (lf 132504104607917)) (lf 129206509461699) (lf 15235326117)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414164371881811994) (lf 15033876576) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 123709085556937) (lf 132506789159081)) (node (node (lf 1384613) (lf 3506497) (lf 1384613) (lf 1384613)) (node (lf 140200551866543) (lf 136355146301546) (lf 140200551866543) (lf 140200551866543)) (lf 136354476007624) (lf 69826438324303)) (node (node (lf 837765199746654370) (lf 3285391) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295802051) (lf 69825498701915) (lf 1859763))) (node (node (node (lf 1695919) (lf 70927023743073) (lf 1695919) (lf 1695919)) (node (lf 12685090995) (lf 16912539772) (lf 12685090995) (lf 12685090995)) (lf 14027432139) (lf 1612349146718330918)) (node (node (lf 12684861589) (lf 3326223) (lf 12684861589) (lf 12684861589)) (node (lf 855787295844155546) (lf 138550948364346) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429617172) (lf 131407411962027)) (node (node (lf 127005338427555) (lf 3195211) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268288241712) (lf 122610245066907) (lf 140203773485263)) (node (node (lf 11611234469) (lf 3187075) (lf 11611234469) (lf 11611234469)) (lf 12027736546106405347394) (lf 1008928926708908190) (lf 141303956300009)))) (node (node (node (node (lf 172037) (lf 14020102025498287898684) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169894) (lf 1089553) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107132035271) (lf 123710025113761)) (node (node (lf 10537312403) (lf 141304358904033) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 15704342545) (lf 135802505322663) (lf 135802505322663)) (lf 7449862223) (lf 66528037642343)) (node (node (lf 864779649745649808) (lf 3227943) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 139100906021037) (lf 139651399532616) (lf 139100906021037) (lf 139100906021037)) (lf 1777753) (lf 132507057873101)) (node (node (lf 101716705222823) (lf 3473755) (lf 101716705222823) (lf 101716705222823)) (lf 7121298999747529801888) (lf 68725987057741) (lf 111225344864161882050265136))) (node (node (node (lf 630801) (lf 1720445434923302974) (lf 630801) (lf 630801)) (node (lf 35737416605737) (lf 15033171973) (lf 35737416605737) (lf 35737416605737)) (lf 58829979639883) (lf 1859779)) (node (node (lf 155035032059931) (lf 9482770506746634698944) (lf 155035032059931) (lf 155035032059931)) (node (lf 136902151184567) (lf 123156577386536) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783) (lf 132506789404841)) (node (node (lf 15235113123) (lf 3440955) (lf 15235113123) (lf 15235113123)) (node (lf 106115691405495) (lf 126458870415456) (lf 106115691405495) (lf 106115691405495)) (lf 66526963769417) (lf 62129856929895)) (node (node (lf 58827831861283) (lf 3506535) (lf 58827831861283) (lf 58827831861283)) (lf 14161600707) (lf 139103322218653) (lf 141303419314353))) (node (node (node (lf 385041) (lf 1153061708849987774) (lf 385041) (lf 385041)) (node (lf 8855301943827497320592) (lf 11275395112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1053955576194228418) (lf 15906414757)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 105016045559987) (lf 16644489336) (lf 105016045559987) (lf 105016045559987)) (lf 8265082710607389065360) (lf 61030211084363)) (node (node (lf 56627600613411) (lf 3178821) (lf 56627600613411) (lf 56627600613411)) (node (lf 7084410014100092207262) (lf 138554572243056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 52232909840411) (lf 132507192090855)) (node (node (lf 1053944579064422562) (lf 3457393) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14295867589) (lf 6376087631) (lf 991317))) (node (node (node (lf 270353) (lf 70926889590881) (lf 270353) (lf 270353)) (node (lf 12685041813) (lf 1490961) (lf 12685041813) (lf 12685041813)) (lf 14027432133) (lf 128108608643239)) (node (node (lf 10805829787) (lf 3424537) (lf 10805829787) (lf 10805829787)) (node (lf 35738222026797) (lf 119859653066816) (lf 35738222026797) (lf 35738222026797)) (lf 121510330785989) (lf 1071986469458690218)) (node (node (lf 8486285992611741450374) (lf 3359055) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96718788228420168508112928) (lf 999920078253867162) (lf 9372026984762366017742)) (node (node (lf 12685025453) (lf 3416479) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 70925010313249) (lf 136905775456441))))))
set_option maxRecDepth 524288 in
private def p2477974 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc1558349145e045443a8a3f107a137450488df129e0ddc18187df14a628dc45585b90a8e18e2417ca17003617d6138826f0031128650d800100ca059c478811793ce247a031c6a714861ab45258a270fda1a740ad863b0d261d9c52b86b114661a5c1fe80451456287450b876b00f2043405d80411436000403185e502ce246c48e88c71196243448480c10ab2301c19983370216045c2fe85f4888f22a41b9c2bf1019000e0ad8a270006300a0e1c8df1275011613681c30555000e5138187015e02b40868a1d004200740018197124e23644f887f510ce1f7c3ee8265146e294c5f68a2f056e0c9c1d1828b07520d1c0ac882b0e5a0972001ca27015e02b408680bb143a285c0208a1b0002083c0228a2b017e09b44838909118e232c5f988ef123a1fd4032816713d2123446f898d136e000c6048bef022a28ec5238a3f03860bec0e980790bd6042a0e1ca1d142e0d4c1a88078808b083c51381c3015e02b40208a1b0002011403288ed11de23c446388cb119e24345f98909123e1fd4060816713d2237c49d898d1412111c1b7837305a9111e0ad8041143628bc08b85d30a3a19cc41d8a5706eb1fac1a58249856e0aa2022ca2717e209245178003008a237c3f589e914ae1fd4438886910e6219c3ef8a4b14a628fc51b83270e5a16e4417424986de0dcc1ba87f513d2237c49d82d4808b289c0ad8a2f0087099415b82a68007083c02280430082286c001897f131a26dc60480c1120e242448588c7119623444868939123a25ec08b824917de1d2422384a097e3083c513815b0082000452181670fda246c48e88c71196243449c8bf312121fd406089e913da27c42ef88df11ae23644c68999141227744b7851d17e20f8c248849d092e28cc41d856114ae307c1228a4b0d7a1d9c34c4c1f8b0e010c0208a1b145e045c124858d0f36294c3838897105130761ee84389837104460cc92f1251305e35a880a982b1044497c8db12e1168e391882a8387056c10a892f0386289c2d186a71805303e2a5880a8b47289c05780ad0082286c010801d032e248c49388df11b226344db89f104ca2fec52787f50fbe1f7451b8a530b46019447688c7121a2fb45178117056e21cc150834b14ad2fb64338115111628fc52585b9134b1cb441445a387ea147424f8674838724bc10a8bed05a6056c05780ad0086010450d80011486289c0b387ed1236247448f88c71196233c4d28909125a23c406081c300ca10fc2ef85a31806301e34e86ad149618ec34986970e7a1d9c1f18a570a3a21142ffc99113de283a2d1c0450082008400e81971246249c46f88d9133227c42b08bfb149e1fd42ff87df0fba168a600c2c511662032497c21517da0b4c0ad80af015a010c0208a1b0002062449780c1144e300460388df131a302403288ef119624b40e18c0f1805304e51983ed0821303e50d806511da231c60388df141209945f987df0fba28dc5298c0f054e1fac52b8c118ea220f2607c2b7145e04541228a3f149616e4606c72d181722ac4144c098bbe0fd428e4c07846e04344f48bfb149e1fd443383750fba28bc5298c05856e2ff2600ca27042a056c50d80011486059c3f6891b123e231c46788f100ca12342ef8c0118072fec5274c01943a285c5f987f504ca27a415588df141220fc52b835d06b601e25ffc7670f952fc6011801d17e12ff619383a8925f062410a815b015e02b40218a1b0002241c484890b118e232c46888ef123a24bc03281c3144e2fbc4db88df13d22fec5278bf30fe92fee13287e705760a9a5fcc8b110152fde44b8bf5864e20aa5f9c939121a010c0208a1b06ea045c444824897e31044248841497df00040b383f50ea619d25f6c0430082000405f81c11216275c4974beb941626da5f4c48500b92f9e1ef850905220c945f2c32300b92f0e23d8bc297c708340e04be192ea27dc4af4bdf8cca198c243873100b92f763328663090e0f825e8c4b317a12f6e3be84b300f12f660ea870497af05b4361869697ab08cc3b4807897a71f943ed49c39416270a5e8c23300f12f3e3f1889910b52f363238018979711f40fd805c9793073c17d4bc78e7e2cfa5e2ca0b12452f0e23e88289783071417b4bbf8c821f6a5dec76d1126216a5ddc9e113792e365c68004977303542bf4bb787c612da5dac82b108e1f6a5d9c7e90c861f6a464c8c900092ec627884ef00312ebe2d9805c975b0c845ca4bab84e609d400c4ba98dfe1c14103847d00b92e9e3f1889110bd2e9647788e38092232c4714ba38e7e19da462c8c7118a00125d0c64908b61c0a5cfc6490c9600625cec005009223144fb88e09737019426488ed13ee26025ccc8df07da2e5e4db8674972b1cac394805c972711642f8857c9723099c18882f4971f1f5c3e98b8487f30fe422a83c6971b019446489f911dd2e2e477806497130eec1db86fc970f05b434b4b8582e61a5a5c1c15104d60a0400c8b8187ae14425bfc7df16452df629987f496f72b3c56e82b30fea1a7434f86ab0fbe198459283dd162912861fa85d9097e12825bcc69d0f9e1a7c35286a716322b145bbc3dd16eb055c3324b6d96da055c56782b115652dce592869f16512dc628f8b6b0a1a0f745b7c52b0a5e2c4a5b6c2ad05152dae5b585250a562c8a5b5cb2b0a422d125b4c027011a03ac06b806700b9) (ReplayFast.packedGroup 6 0x23f447f890111be235c46c8a0912a6249c4b7851918ad2de619f8b7898bb05cc3494c578fce008c010801d17f60aec0ad880d0d3a31740c98c5714653266136835505e92fb65f68c4e98ef06641be451990ce146451788b5113a28fc52b8c6d8bb620fa28cc86701760de41be819914ae22445298c6d06060d5451541998082286c41f883d0bca178410981988167289c28f85330a5a14c428c80b3149e28fc51987e7193231dc64dc333189d32663f386cd101531de43388b51162226c5178a4b14ae20fc50488df129e0df41228c76992f1dec42d4045808a319a64ac83b1927241c4d44c91845e01e2647c98b0c1a323646b89ac991716343034c898d76202a623c7dd0fbe311c5294c8790e617743058495892a20ea62ec021003a1a7436c8c5c990b0b144074c47946e0c9c6234c838e6a0172640c0b913e631fe4d9890296ef1a743538b77144519f63a8867c98fb0f642864c7b91ae27b263cc9ed13de254a63bca2318eb1b645f74c73907e127c41e4c718b0e15fa636c2fd060628ac3c8c26705e9066603280c111de27e4484404590ea0df441e87f5046e1cf434e879114961cb43e24001815a02bc00080450331318e136831705e906665178a27021a287450b8021003a318c51f819906660d2c1a3834914ae01e42ed8c69149e1f9c15f819d14a621b441f8a09141e237c46b89231322309c406869d0d9e3172613c2bf0696295c2ed8a1d142e0d1c1a4807900360e143f0851d146e0f8c1328bfb051a0a2c0a8815702b2028c052817f00ba00643228c26833b1f9c15f88a9101a2874193826517f60a2c1d4819d03fa1b1c12e4c698bb6287450b801b10e620fc50788d713221f7c3ee851d146e294c1f1832704ca0adc146828b014602940ac81510032017431f8c2789d60f5c22483c68333289c6138a2f144e319c50e832704ca0adc62a839f05160a84456822303fa066412e4c63945e289c0868c6318da293c3f382bf116a31a452987e1101e152451b4c698fce31a2636cc6d18cd31be486883e98db22bc3ef8a370b7231ae193882c98d322bc50e8a17068e0d2403c832704ca0adc1d4828b054e07f4097819904ba05fc39684d50d662f543e14c63944e309c6318c678fba294a632c74d1075318e5178a27115e31561938371856e0e8a022c115147e289c00080af015a02ec022833306e2309c19987dd189231545298a570fa60cdc5158c61863a0bd262fc2c116f309b41524045822a28fc5138001015e02b45bc8045149e1f9c5e28bed14a61f8451b854918a70aec4074bed8fce285c00d826517f60aec117880f101a152435a86cf02fe004c097828b051e0cbc0534bc58fce226c4538a5714a61f8451b854917f60aec4088c590d6a288c5e28a42808b045451f87df0fba28dc5298bed0b7201146294c238512199a022c0451446300c3f6829f14861a7c6114c5d8326288a62dc92706ee23644aa4c598d3a226c52b81730db2290c5198c3507da28445dd867898af104451183ed02e6290a626c9f1177619da5bcca27000202bc05680bb16f2309e6278a4e981b1cdc4144b79822a28fc6268a570fbe1f7443a8a3714a616e462a87d10fda309c5218a0911be27a43fa8c0d16f131563ee8a530fbe28dc2dc8c0314460114629cc0d149531461ef805c808b008400e82450d5a063402287f4989f1f9c13282bb054931366248a4f11361fac50e8a1710be21742f685ef00f208c45fd4c4b91b2249a624ca1d00361f7c3ee8a3714a616e444a8003905a20a4196832f0005311e50e801b112e20b441585c10b86311639c805c98871b0c620c2c9101930fe3b3885c987b17044144c3b93fe27f261cc2b9054930de45a880a978b008400e82bb1022203c34e8c3503262f145044c3590ce22c441e8747149530ce162880c98630d145c84c2f90e630a62eb883e984b099415b82a49807287450b801b0fbe1f7451b8a5304ca0ae4603815702d60a2c147832d065e028c02e801907be1cdc31f8666808b0114493497b90ea295a48ec157051519be39e869280071cdc02e400180060004337467189d23092000ca271446056c02080010432059448e88cb121202fc60383330fa61fac1508a57057a0cdc517466f944e056c60180ad015e000c614869d144e288c0ad8c2f0fda1fac5218a570cde19c434f86a5149628cc6188a2f04b225ea618c11510ea28fc41e84dd141e235c4c887df0fba147451b8a530ba2151c2dc88ab0c5d30be5138a2302b6301a614ca2702b630a46014c2b88b61612614cc2b185130b618e8a529857289c511815b0666099415c82a09853289c511815b1845309e08a8875147e20fc2e885e1147630962d2857e9847308c52187ed180d308e50e801b04ca0ae46038157051e1f3c3f5828b14ae03dc48f8a4b0d962f7a610c72d0f99307e194805c980f099415c82a697e722a4407498993fe26225f8c90712d12fbe163881092ff1cfc38b497b8586055c0d6491f90e21d1c3fa883d121b27a4483ca0b1411234650b801b02ae0a2c3eb826b04d219941e88018919f27b44f789dc905f27c43fa418992de01164f089f08007056c05780ad0006289c0228c0280c7056c5fd4045944e062434e815b021a287450b86ad0d4e1ac45258a4314661fb431d86970d260fec1fe873d0ece1dac022807914ae28ac03184a10432)) (q (ReplayFast.packedGroup 6 0x25c415680af015a23443f38909145e32ac46f8bed1412313c132880d068e2fc451f8c1314a60c9c0ce828b0c4a196c4194c13944e25c415680af015a23444848a2f1956237c5f68a0917e2328c51f4bf1989e0d2c52b8349068e0ccc1328a1d0bfa31b44368a53064e067414680f102412fb63f3880e91df131c30548d191de219c6278bfb0666234451788b5115222744598a3f14a6295c52585db18da282446f89a90c16181c263859b1466152c51b48d1845e056c1328803055a0dac1578a2302e6290c4688a3f114e2fb452948d186d60ccc132880310ce2fb452988a51122292c52b87470bb631b45f88a09141e28cc46f88d7129e26a44dd860b0cee1e641bd82fd11a12fb650e8a1700361f8451b854b02ae00e4147828b036a142405281ff0cd20174397825e91df1f9c15688110d3a219c50b8023003a313c5fd8265066608bc4778a23055e28bc45a889d11660e1451f8a5714960a2c636812f141205fc46f86c112d2322a477c69d0fce008c00e8c750d8628cc4778a42978b26dc505896892e3289c0578bc519662fb451782bf0fce203434e801d003e315c05c810d004230945fd8265194e0ccc1a5834702b6237c52b819d136e32c45298a23032624a446d89711826290c35d86c1149628cc4358c2697db32d408a8a3f0a9228dc5f687e114a532d600f801d0172315e48088d9124e25bc62b4cb3944e32b63f38c52984f008c00e89231252237c46d8a0912e220fc28d8410978b289c6138a3f189e2fec199815b1789309e4338a270fce32b408a8a2f115222745298a57184a0ccc6368a0f11ae26446134cad90ce007c00e80b911fa237c5048cad145e227452b8caf993631b2656c01d003e02e447f88d712a623f446f8a09189e219c199837918da295c448835514a60c0c5154c8f991e13da5f8c023003a131c350874717e21052652c75b1075322e51984c7082902ce15d8810815f02bc059492b81aa0bea492c72f00b906664fa8193008b2374495404193de2492000c001144e02cc0208a4f008a066461ac2b50566288c5178265055a30d2623c32705150666199801f003a02e448088d9124e06645178c471446008400e8265056e309415087ed02b6290c35381928333007400f80b91206236c4f9890111b2249c19982650332288c616815b05561fb43f58a4314ae1a9c43a87f4985b008400e81930d3a1a9c35886ad148628cc52587dd0c761f7c5298a370e5a14661ee86608333099415c851914ae0cdc48e8a2b0fba30b2022c045145e322c0cc4bd58e5e1f320ccc045145e066400f801d0172240448188d911b6249c4f98c4714462f543f687eb1486295c35387f5123e21a45258a53193b0c9c396882a97ab0adc1328a1d142e008400e8c25054e0d1c1a5834902b6295c03c8193031a31a434e86a70d5a08dc51f8a43149613545ea87ca988f0af46234c838e66320a0ccc19919170ab415a8c47144531de3f58c6786963092623c265186b24741938c6696ef1a945bb8a328333219c00f801d017223f446f8a09188e1f7452b8a53107e22bc64e4045803e007415980b911fa23fc480890311be235c46c88db1412254c4d6892713e606640228a570fd630544318c031445218e34e87eb143a285c010801d0d4e1ac43568a431466292c3b3863b0d261a440ad817b07fa063403c823706ba1f2c43184b909ba174451f888d0c1530563fa888d189228fa28cc7eb1805066643387f50fba31dc5298a5711261fac5258c030d5a288a020ca271936289c00080b30a32066452b8041121228bc50dc34b189d242615687e7004600741578a2317f605cc4068a430d3a1b6451988ef995e0fb4060cc15137d010628c82ad0fce287450b8867113a224444c889b145e294c5258a3f055e288c1328bfb189e056c0b9816f06ba0d54521807914561234181804111be26dc6578bef01821f8451b854b195903063508a3302ae234414780f7066207fc10381b5085219a2020c0411436253c4d4837b047a019447788cb121203042e98c8a8333000451380b30a320ab461a8ca5145e32ac46f89b714120662658c80d18861a7436c86d5148628cc5258ca987da1d1c33a41998fce09945fd8c4f18a60d1c406869d195e32a4511815b142e008400e801b0cd6304c0bf8971002604bc46d828b051e24a419383250322294c053819910da152451f4caf8d3a056c0b986d9148632b651983ed0cf132ae1568ca792d21f9c1328bfb189e314c1a3880d0d3a329c6098ca98d6a290a609ca170046007400d866b02fe004c097828b051e0c94053854b1825329e34e8023003a310c36c8c131485329615687e7004600741578a2317f605cc4068a430d3a1b6436a8a3314960fb443c874708222fc65f8883c986b146415687e710ce30d451788b5115222cc51f8a531496176c41f8a0911be26a43058607098e166c5198a371943152c62cc6cd102130d64338519055e288c5fd81731486316441f8c35193b176c51f4c5982e6290c0ad826506d6219c1568a09141e237c46b894f135226ec64e837b18b2294c45388a5147e292c2ed87470c161e6433b4c5982e6290c0ad87e7194231645f78ca38a921f8451b4ca1902a283c46b89911412237c4d48867106a28fc45f85db0daa181c5f7859b146e152c5198c9f87da147264ec2fd1239146600f801d0172) (ReplayFast.packedGroup 6 0x2e7c3ed4d938fb2116c5d082f10b09362e1eb86610d060f1a5e6c26d15012e7e035806914ba28845e68b9f0f0536265408825155a313c6c64d459b12364c5548a811a8a21446274d45950209946c98aa9057636646c487e31a8a362c035806900ce01340258cad0a92141c27c85f7051a0a3c2b683310fb60d5442e813505f6367e37b81d89b3b14b46af4d9b9b1e181a6cccd891b262aa46cbca811b2b2274044808706960afc1d34d939b1636463ee8aac9b1f06744d44d8d8fba2aa26c5cd4500d6019c2d785b90bed36266a2806b00ce17e42d285fa9b0f1d1c41d4d858f36360e5048d81941627626bfc7870df935f661d89aa9af71cfc33a4d799112131c29f86029aef0bf4383882a9ae735cc1be48db91b626c26bac3331ae21e7269fc8910f4a1e8c383873d0e7e34fc5504d73866635c639e885c9adf028c1484d6d85960a3a6b5c08b01121f2c41087c69ad31aec3e54d6780d2013400b86490e0a1f6c13681d69acb09bc0eb4d638d6a1e1a6b0c5391abf04543034d5d8a6a356e26386029ab3283c6abc9ef137535563a38741153a2a846a9c6430df93016044808718093516548806b00ce35142fc85fb0b52352e3f08aac9a8b013c0258d450b9e17a42e64d459a8a352c6a987e30aa5236e68488db13c5354e6a28a911a961f7c554889119ee20346a8c6cd0aa12f3652e8a210c8a2f326a2ca910c1e351266bc089010e0ab466b4d4b952235166a58d44991b32344f64d4d8fce2a026a5cd4d0c26352a6a7c245032935360358067009e012c2fc85cf1122352e6568a809a930afc5444d47833a27a26a2c7df1551350e033804b012a03626a0c437151934fe0358069009a1f8c42e885b105620a469f82e103ae04f409f8cd10df934fe035804f0e021bfc2b583c508b934f6407838100d2019c18e8c5306bd34ee122879c9a731cf43e34d378e7a19d269ac089010a34ce1608cc49a631d0441d4d2f89e2035a696c2e701ad34ae16082a69a530bf441848ed858e2032463c8c711da0192693cc57153933760448085055a3372692c7db1a471fac5404d158d3a1aec68a8a9c9a4305e45fd4d1f82f21a6a68ec5a91059346e22f858498530cdc6144d19912620aa68bc8931051256650a837911bb23744ac4d1587da344e3a8867499d333a453e4d118e823392687c4c711061e92686c2bb04ca0a2a685c4c70f35342644784c70f49341e3a886769a0b0adc1d44d03856a1fd2680c685055533fe2c383c90a2533f6134826b003133ee3f286bb114a203267cc891105133de15d8a8099eb04541bf4ba5822624c65d2806491ab24c422188d512f933ce0f681e906fd33c61f684c70cee33be5e2840c972f282c5cb4ced8dde1ba4234844299d70b1c0da48cb822a182a464c8cb119133a61608a8099cf0d541554ce58bb620ea5ffc08b0112224c5ff4ce386aa2a02470c8e10091337e66f885c99c32ac43a08aa499bf0d2c5404cd98ba2175c66c4cdd836605cc5404cdb856a29f266cc57d1529335e540834b074d33565cc89e899a710cc5464cd18fb60f0c65d856f1051333e0dd81bf0ac6158405e8441087a2e72666c879066e21024bac9f712e9332e274857e987b22b46648c1f0e6630f2664c82d1056170c6414bd589b62f52663c2bd198b05cc0d94c1f8656307a661c48308fe1982660c76b02ee1a4a65fc2bd054532f665e8c0d8b7a303265ecc45105220ac2df8c1e99772f0c22e4cb990b6217c1a78bd0996f12141f04cb58ed61f2a643cc490e6e1ce46434cb3954a21dc5584cb1948a32ae31d86648e6b312439a8733190f2ebc02e8c69865620b2624c82910560ca45d7c5b5175d30d61a5885e985b0c9c1464c1387fa1a42601c7d50a212dde13282a4945f0f443324a23844e1f0a4b7c9e112dd25ee2e986069297080c02e40c1818219d249dc15b054d237e46f898d0a39249e46f89b70cf1240e3b08bce9203237c5048c6c91e7176c63688d98bfe1472250c9ef13210676505898c815f09140cb4001833a293c5138c350001000e032833d11e6275c4a54001800202bc0ce84a1000628bc51387d3149e287400d82b70fbe1f7451b8a53064e0a3414588d7814a056402e87370b8220c2001ca270fda290c3f58a570fa61f3c52787df0fba28dc5298b77000625ec51189e90572055c46f828b12760bf418e8a2b066e0b5a431c4b90c6919b60ab86cb0cc51286513819d149e02bc2508a2f0cda319c52b466d945e287450b801b0fbe1f7451b8a5304ca309415b832706660d1c1a482a7051a0a2c03c80a5014604bc0ac8c690032017451f83d50e6e170422484cf09151286513819d149e02bc00f801d0fbe1f746018a3714a6288c0018a57189228fc4468115017223fc480890311ae236446d89ad124e27cc3fa86ad10c6224c5254003943a006c2508a3f0b72000c4558c130d5a292a250c875003e007408a85db017223f447f89011206237c46b88d911b6263450489ad124e27cc28e8c6d1076321c3fa8339185a19b42504ca78e6a328e196882a99171a7c62bc3ed0ce9309e31e87da982b055c365863d0e36198a4bdc7f5182a25ea609c2b30042007c00e88670fea27c44f988d911b6249c48181970172091408a8a4b115628fa24ac49309292fc6285829092e3099c188828a9213019446a88f691a31b3c406419d944e))) (q (q (ReplayFast.packedGroup 6 0x20844538ab11532171c2eb8d6509fe379431d866317061f6a6f2ca9d1bca34c26b2c80b114e2a644488dcf0116021433084390faa2a342948d649bcb283c1e483dd13de2a344b686a11bc714a46efc3ed098e103247bc069009a01ac02787230c7a1bfc37e845d002e0edc1e181d70cc2099c18e87db0fee20aa05acc211a8a01a4026804b14422974035804f11ee375c05a8aa91b66377c69e87870fca1ad43308663101626f445385c707ae13fc22e87db0e062eae5d581d69a7b22443f1882b1a7a217a6efc06900d61e143c187e91122305a6d9c06900d6208439187850f061fa460b40b591ee375c552873d18422a546a2808b010e0214034804b00d6013c2c38db30e0e208439186370f0a1e0c54c85c7016a377c54686b70871377e4448bff098e1e6c4ef89e1135e174c6bc40b59112161c1e483dd151a2ffc29f84c70f3627744ef89ef13c225b44f689af082a1fd405a860c9baf01a4035863d0c761e0a6d9c8f7154a1cf454a8dd7153a36cc5588ddf1bc31f7c5484ddf90e2161c2dc8a990bae20ec5048a0b135235e454686b70a3136ce6eb8a9d1a8a1fa46ef8db31511377e6108087011635146ee8a990a5623dc55288891bae2a7454a85871bc2198435b8dde9bc33084027804b010e022c6a28ddd0b8e2a6429588f7154a222454a858707ba377e5468d1597fe021c0458ddd1532174c68a82b30fe9375e47b8c211a8a022c0438069009601ac027866b0f0e375c2e38ddd912a18da6ebc06b11ee01a43358787154a308454a85870b722a642958dd7151a174c1f68ddb9af237666c7851c9baf022c0428a2114ba0f7433384311bae0efc2888b8305122ed26ebca5d00d6101a6eac26b0fb526f6035804f002e04c422e870291ef1cf46108a951a8a022c043804b009e161c39689bd0dba1d843af863d15622a746e78aa91ba22a642e388f70a7e2a346e9c6c90a31374645586369b9f1cb40458089114a25f636387cc91ef175c044808500f621cc41d8a0f141a28244f789ff141626ec4f6899b1352180c6e787f5055a19dc33a856102b612441d88465088a25f44a688f700ca058453e86cb0365373e34e86a50cc237361ee8a8c937b1cb439e8a9501160224025804f0b0e26f431d86b30ece19843e68ab110ce229445688ab15522a2454c85c70bae0f7441d8a8d141214fc6e5ca0b1b9326a46af49bd98423514045808700d201ac3c488930c6e2a64396808b0112224c3e686c715521b24546853f0d9629f434e8d19064e2a2444682b10fea27c44f089bd1a4d370631d81570d721992668c337107930866e08aa9009e012c61085490b9a153454686230a3e2a546a28bfd1512372455887e310b6217c54083330e7a1f8c034806b057609941aa880d150a1a7436386b5153a1e0c1f687230c7a19d44158cd113720bf438189ff036e24f416a4dc98bc22a043f382bb101a1b1c35a8aa5153a21e46e3c74707da371646c883a97fb022404382c517f9370e009801709e537066d08c209b7336b434f8aa491e323c40324d278e7a1d9c6934da98d661982602c2b3151230145404da18fba1f7c55685b91521308654a804b009e171c61085ca9a2b27b44f489ef141626b44c68d790a3a2a941f688931b422a7466bc7e910b5308654c84f90a3e35142c38cd71552152c54685d31b52359461088a51562147c0458089153a0fb428e8993132a27844d989bd142636e46b587c90e3a34545504db9914a2ac40458089010e01a4035873d0f1220ec422871d10f60ccc3e68a891acf20241d34c21914a022c04486bb1841359655885d300d201345108a5d154a32cc2638603135a26ac4d889ef13fe26cc4c8899b142614742b0883b1a622a041f6843b0e7a2a843f38a9d0c86359c3ed8705175635926d4c54b151a147c44887e310b61cf46d08aa51b5233dc6dc8a9d1b7f0fb46dec51d132636ee4f089bd0ce936e63f188911b6f1ad44064db59b2e2a226d4c54b151a1a743578ce91019368639e808b01121d9c54e83ed0a3a264c4f089bd1b4219d266bca991a8a36a45588cd7111a2a246918db39b3e2a026d8c72d1a3136b604580891b431a746104cd79b522ac42828a990a3e351404480870b0e36cc5528da11b62174c6d689ef135a181c08a8a89112e335c19387f507521ab41618a7c9b43147c6d04db39b5236cc5584da193da27bc4d685d30c0e2a0408a87eb1b4136ce449808b011236c43648c209b631fc42ab4da98a0a161c6d44daf8d621fd26d4ca9910e6175c3f8851f0aae36b44f789ad141e36a26d6c08b010a26444f6851d07c610cc34e87f5056a1b4453e4da98bae36a45404dab8e7a1f226d4c089010e21cc6368607066604545448327056e0e7a6d3c8730112021c4568aa50d5635e44d689b113de26cc4f68a130fea20fc1568333073d369664986069b471cb43e44c8d822a22343038c8d0fe936866cf8a8899bb0ad466e8a7c97ff1a7435286ab153a2ffc5524d9f912e30d26ccc3a71511338e4d989b0973f338c5cf4d89802a035468d4d4388622a3237bca5d14421bdc37987db1b262eaa5cfcd891a8a013c0258b9f1126227c2e585cf09d2350c3b08d2310c9350e6a18bcd05e5350e034804d03b204fc09e8d24973f348c6c48d4500d2019c026804b10ca2f3417982f5173e03646a180131b3e1f6a5cfc57101aa) (ReplayFast.packedGroup 6 0x2a9405a8e030b4a2a6427486f7153a35142c38d230a3e141c2a58a8d0d8e0fb46698ded1561334e556808b011201a403387e311322f3c42f880d0f9a1c1c66989ef1402207c17e82c505760d7c13387db0caa0a42669c9bb19a6349a691c9b1154a1b1c6918ab11c2b1f8c44c880a9a4726c45528587016a1bdc70185a515321b1c54e8d23151a0fb42948ded811602242ed8ded0f9a1f1c459873d151233946e5cdcb141137b62ed871b15421d4446c8ce49a471b4c6f64b9f848a1e924d8cd450dee2a746918e0b0e8e2ac45cf8069113a019c39e87e310ca0d7c025804d0662385470182651361348e37b8e031c2a2ab405a85a515322a742c38d229c272a7434e86a11bda2a326a1c08b010a0f8c1f68d429a47220c6918a8d0a52131c1f686a11c2619d270fca891b2e2ac270ec2870cc9386e26383ed1c3319d44db8a0b12d2385e01a84129c2b1bdc54e8e030a962a3435083ed016a169454c84c70a0e147c55688831a8a01a4033804d0096161c7098e15100e1fe433a873d0e8e2ac45cf889d10ca0d7c19882650519385635083ed1c1619d2709c9b7141626a44b4841301561832705c73d0e8e2ac4674c7e310b5334e3548ce897631b3421c843707a2101a5d5c179055526460458085141e28244f78a0b132226a428e8d5b07c6334a4fec5f515011bde70686b513fa190c05a87e51a8a012c0278bb10dee173c27487db19fa099c22d8df70b091bde32180b51a8a01a40268a2114ba013c2d787230cc2198c1f08bab002e13bc5d086f703ad2ec670686b513fa190c05a87e50096288452e804f1c22173c39186610cc605441e88bb119f92eae32186931c162eaa708c54b1a45383605a85a90b4a380e7038aac9b3b27bc4c54d418ee2216a69acaa5156232cc2ed8d5c93fb1ad47018aa10fca02d4025804f0b0e3504405886713fa22c444c88b31532173c5588a8909d2176c69a8a09141626a46ce4d3591622a6444c8ab111662a2443387e518da0cdc540863b150a33d613687da93fb1f945508e031a822ab45528709016a161c4338e0d1522169454c8811055a383c5cf889d150a2a24181881f13fa27fc4a88a811a6a29f41228cf49c1f0b1445f4e0d8fca2a847018d411a95382e0978bb09a8302d404580850b0e16a42d78a991522202c2908867112222945588aa50e82176c41d8a0f141227bc5058991135214746ad83e31a81380e31d86b51c061f94025804f1c16188c2e784f91be62a02705c7e51c1333dc4064e078fc22a42701cdcf016a1ad42d48a990a3e2a843f2806900d62a94701886711222ac43c285db0e821a4441d83e311b13816250851c9c0702d42d786b50b521f940258a2114ba20342a88e030cca198c1e8882719fa1f6427880a70521380e13c815117621f6a700ca0f11ff27bc47f4dbb9b7628426ffc89d101d37f64f7896c9bf72a642d28a9097571f6c37e86ff08b604f45d546fb8df60bea6fcc157035537de033804b1beb024c06b4189831210322faca2114ba17d26f9c63b1be309943ed4cfd9442297467e87da9bdf1cfc5504cd791261d9c66b4ded8116021452e806b086e10e41e784069bd7243441d4de99bca25526eecccf0dd132263f28c889ba30ab46d3c11506f1366608a837c9ab714a46ad4d558e7a35526b5cd591075352663d87f498431ad434949ed8a8a1fd205acd4501163084043804b009e02d42e58637155a27b4558889b1b1927b654a8d4501163084043804b009e02d42e58637155a17342f088670fba2aa44588aa513da2a34691c6cd183927b62988a810fce0aec40886b51b8e2a724d8c7e705762044146828b0a0223de32887da816b308454a8d450116021c05a88f7155226c443389ed154a35ac6e886b30d921b2c44988ad0d3a2a6454e8a8d14fa2ac4544853f0bae0ac45c1c7f513d22636505898d193d27b647b8aa91b4227b45468d23156223dc5548c21152a012c02785871532171c60e869d0d6e2e0c54e4d239362219c47b8aa918422a546a2808b010e0214025804f1bba225c54c85c715120f7460e84310d3a1b441f18a7d0562174c295851d1a2b351c3fa49ed91ee2aa44d8886718422a546a2808b010e161c4f68ddd112e2a64544853f1a2927b647b8aa90f1626c44128a950b0e27b46d08a9893db2ac455485fd0a7e175c6d388c0936323dc55480b518422a546a2808b010e012c02785870c6e2a642e38d65154a22244f68c1d151a1aac26389b11a92348c53e8a9d156218ec2eb8d991b47055c3314d998e0e1c8c55087411b0a34c260ec08b010a30726b2c08b0112368a4f6c69d1a922a7435b86b9151a29f44d8c08b010e18dc54c853f111202246918ab10bae35e44d689b113de26cc4f68a130fea20fc15682b1066636626a4c08b010e18dc54c8d2315622e0e3a38b829a47348c42d4b839112022c04285d71076283c50489ef141626ec4d48d79151a0f7421883e30ce923de05a8c21152a351404580871b9e2a9447b8aa11a9a2e0c34e86cd0d6a1b3c5468a9d14fa1cfc6b28a99098e37a4407885b154a1b3454684c70d9e29f434e8ab11966175c41d8a1113c2277c3d18a81048a35226f4c867112222a45588a890bae20ec1228de794221e8c6f2c9e113bd359645386369707353405a88f71542373c5528c21152a012c5108a5d009e161c40588671122)) (q (ReplayFast.packedGroup 6 0x9401c4079943201e2008c01100f1003e0078078801b003403c401994e600624ffca69003127e6532801893ef298400c49e794ee00624ebca6d003126ce53a8018934f29e400c49a194e200624cdca67003126665378018932b297c00c497794c600624aeca6b0031256e52e8018929b296c00c406f80de0062036c06d003100c60188018805f00bc00c402d805a00624a4ca17003101c60388018809325340244005929a0012032c9a700c9234e4eb88d2919b279c466491793ce245a4a1c9f912ed24b64fc892c922b27e448a493d93ee252248dc9f712350ece4ff83b2825b27fc096493793fe266a49ac9ff127924ce5058998843f256c10f41f392b607ca473c95b11cd24464ad8942920b256c482490f9366268247ac9b313290ece4ae83b2843f24dc10f48eb926a087a0f9c93303e504b6487812c91cf2444096406591ea0192024c8eb00912396472804891a7239c024400591a60012466c8cd00093a0634f8aa5149a1a743538ac502ae1a9458c83dd0cca1f5431f8a730c82006405185130fae0a4407d8669040e122402e4bd98c962f6272cc86d1cb12f9e0158be69b1719146c54e2f96fe2d12713c0311c4d36262788d88997300c465c4735915a1cd25b8c7f116e137b64418dec9be718f474049bd826a26f2645c73f191530fe3f48c3e98831b3c6204bab84de2eaa6d6c7ed1d4133063f68e2e98c3099c6304c438fda37ca5edc8931b590f2e3238cc0848f1f94621414780622f6a04ec081048d007e00f809c804300840a3402380460f2a264c08309912f5e3238bd6899b020c26644cb8106132a72fc8a91cbd38e616289709b670b0c71c4d9f811636ca65bc02b196d2f8e3f58d9e89cb022c27244078062101a200c0310801100e0188402880b00c420244e78116139a26fc08b09bd138e04584e289c3022c27040a7804e029a12ec08904b9096e044825a84c3022413042638112098a08fc087023d048e0438122806f00b401b4125810e049201cc02d0071078e0f18be28243021c0904bd180622f420c1c02f030505f6017817c87c300ac1f0425f8112097a0c0c02f03010616017818482ff00bc0bf4e47810e391a4ddc47913753a8e36788109d4309b47174e9f8c7a1c943314e9d88b215f274dc4590df93a6625a84a70f953a5e3e284a90f993a5622c86430ee61bf2749c459096d2786649860a939327844e44e9182b60f8c34b4e8f82aa06d2746c9e9120e34c2745c6f50b053a262f08b20938b27fc4e24e8781d20e8a742c7e310b93a0e1ed86689d031c9437e84790cc139fe08382f49cfb1c7c390805c9cf707341794e7983f6076273bc5ed10c139d624286669ce711e43334e71882610541d683ca9cdf04c417948e98092269c4744e6d8bc21472735c7d905e939a62c68b209ccf21ac2638d8519c9399611b81b493bf277c4f089ae9cc725bc20949ef9876263a4b6c9ef12da104a71dce3b0c15258e4f389629cc3074c179496193f2258272fc317105539167228ad29cbb04e409b82f29cb70f8c3484e5999ca395e6c1879c9cab1d1c5924e5383ee0bca728c4d70c61393e23e873a9c9b1d4441d4e4b83aa0bca724c15b036539061f18e409c8f03fc07481209c8b0af471c4e438236034c0854e41897210c26c0c79b136f36044db4e3f857a2de271ec8b709ba1f2a71dc4b9086d38e60ab89709c6f30ec4ed4e3587b61982719c2fb05e603b45d44e318e0e1e92492c731124938be0b982a29c5b20f4715c337159d0d8e27485af105a332c1b0c57d040e03b45e1805c85530d8c039836085430aa43e982a098bb1fb462e4dbb9b7620f2714c245066e0dda713c401094a12cc3e34e25845a0762711c5c30b820172710c5bd0b7e017270fc5d90c16124428e4e0b82120d926f6c4c70e7e1a84384879a9bb30a3c14580f7014d3746578830316092f765ee8db5805619926d9c48309bd34fe36a88ec9a7b052c3314c91805e324269ac76f06ae2172691c6c70cd12ff61ae885e976329d403c4a098afe16041e1845e93770edc22f49b1804e03dc6414991804e00ac289498b90ca216c1a288c28def262c69180b5136216bc54885a91532148437b8a9d0116021452e806b0b0e2ec454683ed13222ac469a85db1bb126464c58d23136235146748db31a79262e4c58db51362262c44880b50fc6351442f83330dee2a746918aa50b0e16a454c85af152237b44c889bb13de27744a9888f0fc62244391882b05fa3744406869d0d9a1b3c5468a7d098e091469f4991816a26c42d48a991a8a1bdc54e8d23154a262c4488e0b0fc6161c2d78a911bda264454687230c7a1b344158663050620324c8c3ed0d4219ec0ad8bfb1501262e2c389b1016a16a454c85af1522348c5528521156232cc2ed8bfd1006387c5078a09132227bc50583c9131626a4054c0a909ed387e37b8a9d1a462a943a380b5136216a46728a9897fb1bdc54e8d23154a2ac43a380b5136216a454c85db00d601a43c38cb30b0e35142d78a9117fa37b2054c0a90c0d2ff641d8a0d0e4618f45fe89ff10561bfc544893d05fa0c740db8a85066e0b526f6caa50a422a74034806b15421e0c39f8ce9156232cc2ed883b1412282c4d48607022a2a24693c8a917f933a64488ce89a47373c4d8c0b5155a380c2d28a99136221b44438e1e99a71b1c61949b19362) (q (ReplayFast.packedGroup 6 0x40764c084c8a037020c04087a286770cec80cc74f1079311639b8c44a02f03c431c50138c7a1c8c014802b0ccd40468099010a02b009c0158a390b721452809c0870116351431c5011810e022c31b500f899201244c2500d8b460cac512500b85fa0e8a804c547200f16942748f889f4f0abc7d350058a52130607384c11261400e011896311c94006290851c8427084c10d81949fff285446e8d99855e36627fec15f0ced3fee19b8c6c9b4f0cdc6d34fa18d6e3e82601c54b0d9a0f7460186649ff30fb42064ff591ba26d273ac63d1cea3fd2239c4c508e61e6a7fbc1431ed93fd631e86670cc61eb43648b8907c10f961f2851c9fe702642894ff18c761b6a7f7c21103293fb627485af0a1d3fae27485af1f113fa6389879a9fcf198c33386cd07c13f963f38c589fc713a47754fe187ba14427efc2410e2a1e727eec0831dbd3f6e0ce89689fb31f943f38ad894c71f945314fd7926626a27eac337107d3cee79d89309fa712942714fd18a963e227decfbd0af93f3e38d86609f9b13c413887da9f971acc31d872d0cc53f0e2c78fc29f9314a4073c4c71ab6039c3054fc784de3f1632587da9f8702f42b14fc1806a10427dfc107012d3ef608385829f77182c23686069f7305ec34d4fb7926a25427dac72310613ece7a38b8a9f631c8c3334faf8e9e3c027d6c33b17153eae25d83e908253ea608185f89f4f0cdc7d14fa588ee137a7d1c3031b4d39a62cd8e689f4318ec28c4f9f87ba32aa7cec7e715c53e6e00789949f33003c4d94f97940a338c30344c18b3e1302058c0b108253e5636383729f27095c3e64f918ea22d3a7c7c4bb0c152fb615f8bec9f1b114c26f4f8b87ba19a27c4c3dd0a193e1e1eb850c9f0b35444074f838bca23646524f818fca1a6a04dc09b01713dfe416882b0e722eba7bec63b0cc53dee24e851c9ef32d0c3a08b409eef18f43314f75826e075a7b9cf67172a31227b8c8c7047e23827b7c07d0102065a7b6c3c90ccd3dae3a38b029ed32c143a08b069ecf16d46344f658c96072c37f4f6382060e927b0c011001a00ba7afc03503293d7638d86da9eb718f439386669eb300d420a4f5784e2025a7aac63b0d66198a7a9c37315c10d86416882906c215fa4c8cb9510550d8e2d7882d1052081c274899106c61c8c39b805d01da03dc2c185131ea312b44dd4f4f92220b5a7a6c6b719553d2e3af86909223244450a4f49967e1d1c5a14f478b3a16644714f458d6a2c0a7a1c589199d3d0626387410f353cfe54d89309e7b05744634f3b8b16130626086029e73330c26f4f37848a0dda79ac197032a04a40b34f33848a296a65dc7231976388c4144f3196aa131c58b4cbb8e7218f4415820303f2199c37f870307ae12bc65d4f2f91be27a2796cce30c053cae66782d49e530f240a18caa9e4f03ec2e34f258aa2202a791c51d1e43363c6ad4f1f9e3a2c8c2918b129e3b14842948b0e9e37237450a4f1986e62b8a78bc6c70cc53c5635a86cd16290dce3f383729e27283441d4f1189661002787cb17146a2a347794e63806a398a786c63b0d6a1f943484f0b848a3422784c72d0cc13c1e3f68ade9e0b13ac1eb83c69e0718ec3304f0184761e8a77fc33b12613bf63eb82a4920324044f44efb8d76203277cc52d168d3bde3f286c110153bd6041807f0c153bce4b385c30b822e5460f882a9de305840af8b8c952b2a54008800d001e2572777c5270a5a2c8a6e4c19d1b91038649989c31bb902fe07080be92cf20a4416832b17290fde137817e800b125c1fb800512cd3bb63f58ade92f323344bc4eeb9dd6176c2f08b309dd72d242e98b3c9dd3071c3804ee7968a163459c4ee5894e12c421b4ee386060dda770c1d51c653b7e26284bf12613b7621184270f8d3b6e052832505193b6615a8ab29daf041c06c4ed5856a00d40cb4ed39692163459e4ed182060482767c92500ba3b361ef86669d9708b411881409d9305dc34d4ec783aa39f437f4ec59cfa1bf2761c077095a3b063828a5d03ad3afe35e86909d7b12c425683c69d77129c2724eb98962101a75bcb410b1a2cd275acacd1d6738ac41f4eb195ba34c456d4eaf8e7e1b9a756c10701ad3aae03580670bf136d60148db494eb002c31e8a6514e9385e2638e169d5312d43c380730bf13a9e0148027051d3a963258ea184d21f6a669c07100da17e265ec7ad0f6e1bf2631c4eb0c921f6a5ebcb6f168a150458d4bc787b210c2534c53314d12eae322869094f32f1c5a04a77855e2aca53ac4e90c7a0f5c22d85130dfa29742c1872516d129ce53885cb0a1929c628880f90a1929be13584ed0fb529966a285ad14c929b612e820103ea1bfa535c52b13ad29a62968b4494cf00c4017869a94cb15ac2d88a5d00b9298e2a586c11021298631e84e907ae297e22d83c694bb1bf40fd870494b70454157837e94ab2e2431e83df08ba1bf2304c609147b277c3d24a25915e32f248fc69f123d28864598cd2943321b46724019949a00624ffca3913fd27e651889f893ef28a44fb49e794aa279a4ebca4113ad26ce52889b2934f29644d349a1949226824cdca35133526665228998932b28944ca4977945a25da4aeca3d12b9285e3f68baa94170cfc631495b8fca2f5a03cca2100f12536510895a805b287c4a64025804a00b24a4c01b129100de01280368073) (ReplayFast.packedGroup 6 0x22a4406402b8d86410a014c57d004f12d437e401b8eee17c4432400b844a097a004c8650f5a217a003c00b0012001c01389b321ea002c0048007004e26cc00d802b0052265452690bf0e5a199c7aa807921de27e203cc7cf132a29344338a29111a21d45208a59212243c41ad835d00f126564338a2920fe002c0048007111621c444489f914b229043f58be30696423c42e82310555218e05c8413021a218a29ec22f02fd006e00d802714a10156118817e804f28a483f802700520aec147401b80160024003801b21e9014661d89508037014419990f300362914014802b19561adc51a800b0012001c359801921d226547538cb1145242ac3fa89f511ba015452c834b1e6e28c202ac00b0012001c87489951d4e32c400d8a45005200ac65586b7146a42ac3fa89e9120e404c524805106661acc866801880a300ac014801b148a32ac51487ed20fe34040058009000e43d400d8a450c7600a40158cab0d6e01540288a2d0cce1c1c51a800b0012001c359801914521fb487489951d4e32c483f8027202642ac52487f513e227a46f28907143e14f41474a1f90ca2174847889714823c2c518453d801600240038019145229643a082b71735015651487ed20fe014e0bd82aa80a3014401580290036291431d8cab0d6e28a43f6907f00a6002c00482fb00aa076403b822908021a6a02ac00b0012001c80a4051805600a400d8a450c76199c65586b314521fb40058009000e43a44ca8ea7196241fc3ed853d143e219452c8a6b13e2379402890150e0e002c00480070032014c02a8a490e761d0418b879d048a28c2028c00700a203742749094973733445184a1fa0fe009c01482908a7b014400385771dad006e0058009000e43a44ca8ea719621fc483f802b004e00a433590ef146214f400c824514d627c44fa8de51776237487b87070cce19a431e86db1492102439f870b0e1a1e8c33a8677092205848718a1f06fe006c5cd50f78016002400390e9132a32c47538a6b13e237948778a310a7a0064122879d0e7e268480ad01321e929ae0058009000e1fd428f901514d543ce83f80270052438e17e82908a7b002c0048007005600a429e86670e5a43d229ec7d50a7a18f452490ef146219ac0058009000e43a44ca8ea7196241fc01380290fea27a44fa890711ba0a448798a590ea233444bb90e321e943ce3e7800b0012001c75390f321e2224c87ac7dd13cd43ce17e8a311452014c028833306aa0d6c1ae8379066201e408a9091148143c63e78a2920fe002442e876f02fe0aaa876c8a121d943be514907f004e00a415b828e9d4f41fc1568ea6a1db0d2c42e50eb8e7e1e72874ca2920fe009c01482b9051d42fe39690bea1cf08641078376a1cb0ae41514fb18c7a3ec2871d07f004e00a4870c31d0521423e2f6908ea1bf229464450158016002400387dd0fbe405286ec8b11911436e12290d9898e1e8a86bc35705e507a60f483768d7f1afc34950d583a60bea869c2290dfd43461198366a19f074c1ab82fa87d317941f4851ca19b1d0441e50cb8ba2216a864c6c310213e3e2ec8f8ea18f1f3c40550c582fa1a6a861c757118d32c601580290d3a1a9c65850c18452076285fc02b00521b2c33450bd8b5e42ee2748512a173175c41f8563066602ec17a494591a6251285bc28f07020a4285ac3af088542ce1c48632a1631f4442d50af8be615f280ad01513cd42b61938290a157147c29d853f202a2902854c31105e53b7e15681aa8037287c00d81131dbd429e113825ca14b174443250a384ca27da850c5d31ab503961be80e506ed40c62f29030a13f1f4c1a288a3213b17a442f509b8fba26ca84cc5d320d9425e0e986fe94731f7c4d9453d8056009c28f85110a7a28e284ac7df1471424e084810705ed42462f68bbca11f17bc03c508d916a3212845c6970ed605f2844c1b1036a088c12f50878c6a200c318508587da35ea841cc9f1b1e3572840c83b1926356a83fc265145141f6349869b0d82100283dc345113a217a83cc1050b0941de36c8810a0eb12b42c15073820a0d7a838c125023e186c080885ea0df21ec2ed8eb4a0db223c6ad506b8e4e1c9402e5069978a104a833c6d3087141961df84a5080d418e1f983f517194186196832f00b92fa64158829065a0cbc5f4494b905620a433180fb1295417e0668582a0bb137421b505b876a101a82cc2f503f20bea82bc79105f208ac73c5055848a1ab43d150538616043c1bf50298b7220a4416820720520174241862f0c720e4c828c103023d40a607980f72051413e1aa82f2a09b055c393872505160a3c07b805ca0972a64007800d13ad3d2e3218f4aa0930aec151504591c641124dbc9b70f39411e3bd8864a08b126c5c5504382e60b040d84f9591663e52628c50f0a2203ec6284be59db62f92820c65b0cba122a760c7d71d8140fe2a48beca07b0f7c6d4503b810601f420a8a8aa073178c41d4d6580d601a43c48d64994b17946524ff387923fca81bc257074940d62f08b3aa067095c3e450318e9a0fa46e2502f95a640b645a8beca05708f41bb5029914e16e428a850f0c7218cc3e884a708fe202c21284e0a04f13a42d2850e982f1f9460b5025877a12ac20050238b7e20b2810cd5718ad407e41d8d310e8e2d2a6dac8b50a9a4044366880b0f9e36d451285bf18d1))))) (q (q (q (ReplayFast.packedGroup 6 0x219c66e8aad19be2aa437b88290c762a7439f87cf0c9a202c4068dd7105a216c42e85d107022a244478a990a9a2a348c8c6a12285463e66e8aad19be373c5544d658bc22a5266fccdd155a219c66f8ab110e22a9431d863d1ac9337e433918f154a222c54487cf1bae337a8c7ccdd155a219c3968829231b02d42d78de099bb363466e8ab110ce365c5448887153240448bdc5491c0d36862968a9899bb1f3c434886b10de2aa45528a211511263672e817c82bb14cc4c68a9d22f630745468cdd0d3a1ae453e82b50fea27cc47a815d1b420f928c4c26d18c623363ed84ed1299057666e869d22f6263454e86b914fa0ad43fa89e91b42337434e917b131a2a7435c8a7d056a1fd44f88c4b0d662a9460e8a8d120e462408b8a9d15021fb450e8035119a057479a82451512462e6e68c2482bb08ec0ae8194a313263454e8cdd0d7229f415a917b183a2a344c68a9d19ba1acc5528d87120e1ae453e869d00f61fd44f88c4b006a23c43a7823b108608640ca4d87833a0fa266ecc1d151a45ec4c68a9d19ba46244f489071b0d461e1eb91869b0f263454e87dd0fbe2ab4548863b1b0e198433183d702a2461e4a684ed0146143c7f680b49b0f1f7c54887dd155a45ec391872d15422a948c38d871a6146263ee87f5155a1aac3588aa514fa18ec3968da28d331f3c34c5187816a16bc6c850078fda1f6a6e6c333107d361e04580870ba2176c6a1c631153130764c68a9d0d6e30746f0498da2f6022c0428da11a8627a4483819d1b9a2634546851d07c610dc3648d871549373641a808b010e019c0358dcc9a8720d4045808700ce01ac6a18dcd8a4a14ac2978a9115322a3480385fb016a18c26a1cda1230e45ec04480870fea1f7c3ee82ad15222ab41598a89064e0ea44568aa50e8e36f41f68dcd1a85461e335808b010a01ac34e86a522fe2a326d0c5db1532021c2e8808b1b4218c2265c4cb0c154616026804f1062332c18e8b68a30715f454a5181942e2a028bfc43720b610e28bec3c91a8545ee433887320222a628bcc72507aa1bf425983c6a2ef0cfc8ba80eb172145d615b828ca2e7099c1328acf22e30c0c566516f84b21f128b6c7e70daa45ae160880ca2d30c748b3c26705e534063f48d00a2cb21c441d5163942a23741bb5161854e14f4152515f81f232dc00a80a69f6f3edc16a515d83aa1c0a8aac28f051603dc8aa515b84ce0a2c8acc319063601728abc2690c820a3c14586630cca03dc2439155840e017280cc27304ea27da108c2112031454e3618beea2a31f4c17a82fb01f607e402e514f858e00da8a6c551229700dc2195149921e284a8a3c23306d201d43c25145919e1e728a1c5311b7d45063208666a27f13c427789f6a27b122407d805ca27744dc2df8e21190644e618f882aa26f20b44148321190544d65ca832f105944ce385843d0dcd44c6289865f052144be0de86eea25b13742a3862e927b05c4349433d867a24f4470512b869e217a894c8970efa0d3442e5127913a091a892ca81001e003400889f6a24718fc32089f6a243447c585887516cd447e43488811619447626e88b70c71446e3f686930d220fec0bc8030a0eb13a483a8ccaa23313142cc907ea22f044c2ce8606a22b1f643e882a6a0cb10e48328434a227109c65b5111851e02446ec510f848624c2886c06900ce01ac274851d17d3174c54a4007800e2fa25f2c00717c941860039060988b001c622506b800e41aa4c8c00713213bce0038ef2a09b001c826494b800e252a628c00718a140a6003902886c3001c1b04f7f800e3dfa7b9c0071ee531260038c489ec3001c7b04ecf800e3b3a4b3c00712cd32ee0038cba9d8f001c7634ee1800e3b82037c00700dd3b160038ec494cb001c532406d800e01b2038c00700e100be003802e8063001c0184a67800e299a711c0071c45249600389249c43001c7104e33800e38ca73ec0071cf937660038dd89993001c6644c83800e320a61ec0071879321e0038c86944b001c5124c1f800e307a39ac0070e692ebe0038bae9797001c5e54bdf800e2f7a02ec00700b92ea60038ba8972b001c5ca4bad800e2eb2885c7d90b0635142c2510981f603bc17b51078e7e36fa882c5e11075440e23c845ca20307fc12f4cd3800e334a87fc0ed01ad3cae49a89371e5543ee0ef8208a1e716e460548d7800e253419390fb115226cc87989f704ca0a2c14687df11ae27fa87ec1f703ad43ee879800721f63274193806f129a31ac41582010912097402e80f902ae0a4a87dc327105a001c87d832700da43cc1d489f704ca0a3409085b9014d43ee19390fb21e60ea287dc32701ea20b287cc0f1074943de07a8120a1e70adc4fb50f181de036264ec8ad193943be07c80a69bf30b0c6fc50e989262e2a871c7df13fd434e1228d98a17f190c3f6869aa157190c3f4869aa12b1b642a8508f866631b2806c007201941fe2ed8602a0872254414503f823e18d2806c8af201940563f58ce6a0271b544094f0b916a40fa753c6430eea425a680c77110b932c6449885c973717846984a6b87da29662e9851c94a33bc40c745939716164c4714a45948a05fa526c223074d29260eb86fe948b08c48694a4186aa0a9251ac4d50f85125624a84cc94630ccc1524a2d86aa2172514c5491136203a50fc5e1107d2656449885e80f3) (ReplayFast.packedGroup 6 0x22c043806700d620d43a388bb153a15243f286310bf613a4813850d0fb6023c1eb8c6ea36b40445448b69155a22d46c651b38f0e1bfa8d8c01301ad40468d48a9116d2404455651afa3522a445b48aad10ce404680885491b1946b63568a7ca21f08f488743f7854a0fdc1504c358fd630d28d5cf95150135a604580890ece35a28d4cb691a95469e1aa8c4ea34b237c4b451a386ce468609b82faa33f2fec1b3519d89de1f6a8cbc089010a0ab41578a7d02ae1b3c0da4f7b857a330224fc49f1ef52ee62788bb8a30b054414851818d5e02be01a82af015d45ee507883a9bef14942bf87db04ce37da637c27312992ffe05382908927124c24f879a96d32ffc4538aa910ce22544558c6f156201a4033806b0bc22da454a4db989e2029a602c45b0af92ffe8c28aa9180a46145548bff156246040458087232e18d42e890110a3e1cb43918aa5154221c46988a0f18f645ea6bac1d70e092ffe8cb882d1b72460417e9197230a2aa4383808b010e18d42e890110a3e1cb4552919d0a8e2a346028bff1aea0c9c5444d758fd2149444589ed13e227a44fa8de5033a237428e8d7515020f8c1228a7d170b1ae45c2519da30a46626bacd7506ed46666f08aa89b7346048cb91851552022c04386350ba2404454e8db90e5a1c8c5528aa10e7e337c54685471bc146168c0808b010e465c31a85d12022147c2a4854d151a46144169199153a327c4c98bbb07da373c3918aa515421a846bd51998fc6149435a880d04ef0a0c13b866517ba461e1dc87daa30b40442a691810116021c8cb86350ba2019c03585fb1a3a2ac4546852500d201ac6e78723154a1e145508741230a464454e8f0d0fca100440684ef04ee1f6a8c2c69d0d6a450c54e5181a32e20a25b4c087232e022c63785d10c62147c4578a8915622a9429287df1522332c27480bb0afa461c4f589e9126a241c5b487231f6a116c17e91810e7a20e437f81b705d20b64542518195621494034806b19a22a1417180d505d2253437f91810f0d2da6274857d199601a4026806b009e2a844dd845f0e82144c00b883d230a2da40ec833304ce208c179519385e606dc3744c6f915e2a245589197154a31bc199833715022a148c98d3123322a828cdc3c308ba13c44a65193a32e464c8ccc31d1f69465e2d480b4a32728446f2826d15622a940348067009a012c5508741063a45a463081d90026054406c828b0b520ae44188a7d0e0e1ab469d4c6f95622a944578a8902ba14cc6379186a31f241c41f5187856645ee3ef87f515221aac2a38a8c87830f042034e0383d60dda66ec89510592fa615581a3054914967018aad17d22aa43ea863f0c8225343ef8a9101461494327851317b716bc05a45258a4a465c5f48aa90fbe2a4431d8a9d0c7a2a847018aad19ba2f6c8bd8aa50e7e1fd44f88bbb0cea0f8c8c9918e8a4b2fa455487df152219047018aad0faa147c29291870a19465e5f48aa90fbe2a44320863f129a028c3eb82ad051e055c66d5193811602141ee8432a31f322c546517b81160224034806b0e5a1f1c3e688930f112f6e31d8a9d0c7a380c5568be91552022c044806900d61a7c5528bdb0e5a464a701cbe91b1937ee2ab85109baf035417c4525816a14ac2928dfa9a87155c2864cdf8a5e36fa66cc1bf11892fa63ea808b010a01ac37b8cdf0c7618fc66c8a8d1fa215343668a91080e10cc3298be91d5633e46a54be997d218ec54e863d1542336454686cd0116021431f806b19be101c2198653232e2a9439f8dd70cae1bdc3ea8fd11522153454c8cdd01121f845568ce9105220c4558880711520bf441d81b51512285453e88dd1e652fa666f8cd9151a153454c804f00d618f431f845f0dee1f5403480670ba215f45f44cd999b22ac48bd8aa51a862a64263863b153a18f4550873f0d421bdc66e8d65155a22444148707231e1e6a6b2c6a1231e37b266cd17b154a350c54c863b153a18f4550873f0d42013c035863f08be1bdc66e8cd91076380c5074d438c762a7431e8aa122f62a9439f86a1009e01ac31f845f19be147c37b87d500d2019c6a183ed1b7a186444d857d1aca2ac28bdccdf1b9e2ab48cc917b153146662fe863b0c7a1b1c8cb86530812190431f894d19be1bdc3ea85510146144a8cbc08b011201a403587c70f9a22643c44f439776284450c4d438a3e1bdc04580870c6a17446df4cdf99be2a943ea86f71e862a4428683bb0a1e022c043806900ce01ac027863b0c7a19047e88a9d1542117c4a68a8d0d421cfc0468583152a450c2e885d31a85337e3ea86f71e862a442868cdf01160224034806b113218ec31e864f0ca6464e3c487c69e87337c37b8cdd0faa01ec0348067143a01ac027863d0c7e2a8422f87e1155a373c45488a711222a945448a99156233646988a0f141a28446ab8935126e37948c9870710620bf418e8a85066e0b5c16a80bb0b063d0c54a51938c762a7431e8aa10e7e33748c98a8d0d42342a8c9c63b153a18f4550873f0f9e022c04286cd086e31d41f1919314f933663ea8cd8a32b03542c151938d4619d28c7c9dd1c07355c8424cdf8dee1f543e7880b0c9a193c414850d1c05337631e886719ba2ab466f8aa90dee20a43e7808b010e2a848c78aa50c76193454e880b0e7e464c6598a990a9a18d454685d12321464e550918f154a)) (q (ReplayFast.packedGroup 6 0x4694822873b17b619943f48d9519e7149403584ed09d610044a6812f0d2d039e33580b1010e2a642928069009a01ac02786610e0e46948228aa515421cec3c184c70d421cfc8428d5713ba1e6c4338889111e32cc5548a890fc61bdc406885d070220b2058c0871532149434e852901622aa437b86c70d9e1ad45528a7d153a0fb40738ab10fc633cc333815118de14741f680871532131c2948d459cc6264a637c087153201a4033806b0ba2174c54a8c6f1bed33ce0438a99154a131c026804f0e0e4114550873b210a349c6ab8a8913ba223c5cf40e787da021c54c84c70a521d1c70c40b1810e1a7420487f101621ae43598aa51a8a196c0738aa1233633cc558519b8a4a01a4026806b009e1fa43b886ff0dfa04c40eb82672336309a8e3c3c308b9039e53e808715322224294806900ce01ac0a880b50e1a1c2c3848aad1a0627c44f489f31bca241c6718d111562039c2e98a95238e2a02073c08715322224263852900f628746bc80e70b0e23848de8a8920aa1d143a188c6816b021c54c8889043202d45564d458d3a02c435c8a7d0d662a940438a99111214a4292804d009e199c383904515421cec05ac0b513ba31ec68140b5810e2a64263879b173e382439e8a89156246f444b87e91a8a216a058c69d0a4a2a7405a8aa5239202c45f590851542199c822c7070e464112058c0871532222426383ed0a5227a44b480b10fe9472605a87f10812055c36d4b838fd609b41aa82a2816b2a0434e8a9d0d96469466d8b83156214943338151238e02d468b8d90a38f1fac2928c6f1be146ae2948c9e9707021c54c852910e6176c5c151a58e0e1cb4822517d84ca37640099160a08b086455645dd8bba1d348b24ff3802a035a7a0c52500d2013439186ff1f6a199c098831703ad086610c8e069c131abc7a04e019b861f6a10cc2190fba2aa4675c6cf011202146754d95810e350a6b4c4010d2d353635c852500d613b44a68b8788022e1a675c15719d533de161828a99e7155c0ae48cd8fd21f6a10ccd8d14fa08646798a9d1c222a343578aa51ad22ac45408f95151217d467b90ca8beb021c54c886d0fca29f4292851f055e04545fd81791a9a17d44664d4d94fa384454680350dee021c54c83d709d6144c6278099066602e47008c6c99e71a9c3548aa91c222a3210cc2191b1925b61368c2691f704e40be421994fa35344b68a9d1c120f8c54086b50fca1494348873d0d2e056c0438a991c222a342a0803509ea0864558886d2392176c50c8aa5141e284c50a8f9511fe010467188dd1512045415780b90c0e064c67988fa843335a46ca8aa515120abc10c4e0994fa35344b68a9d010e2a647088a8d0a8200d47048aa51ad22ac47f9841107924114540466f82b619ba822c5250d6a19843f28f95151241143d4904985762032822c2af010e2a6408a85250d6a19940a187e51c222a342a080350dee01ac78686930802056c27581930a2624a404c8c7f01713fce0438a990bb64692704ca7d1a9a25b454e87e50d6a021c54c8e11151a150401a852500d201ac44184c7082625a46fe890713ba2e7c3cd8a890e7a3c343498401002e05f46278d95066631b4558496d810e2a647088a8d0a8200d41f68e09154a131c4b690449c1319ac8be8e0923562a22704c6c71c222a3437b8ff3156222647044ff3810e2a6444382af022a0fb42a080350bb6237c4d488fd12d2181c05c841120923fca8bec6c701160224034806b0fc61fe48e34d4d94fa33dc8658a9d22fa2a943638d4d102145f60438a991c222a342a08035098e41146fe8f5922fa104a822c0871532131c44189ad13ba2e7c687879b151208ec1209044a1971ad43f28810a08b1cf40438a99110601ec50e87470e922ac480287e3113a432a10cc0871532131c4418541006a01ec50e8115048a2e7c4ee89e313ca01046fe8ce311ba06540cb8f5908261834305837f06fa414c10c81ed08e241128e4c087153238447338a8ca38f1f343e5871b0f11251618e8830861b251418651c583aa1bfa8e1c16b0545470615887f4a093021c54c806900ce01ac2cd858d20922a428dfc34510b946f644b8c6aa3770bf464c51b9926e15825e6cbcd199523ee0438a9900f628742cf85a111a623ec00f4d69913235a28dbc099217546d604385db153146be04385431531419e833905b086d36860438da0a35307ac0f8837e88eb11d4237860ca32f04dc155504989d22a52808c2652091384e63787da9c1b3aac2be4c6f89e213bc4a64bcd80ce012c5e6801303aa035a5e6c069009a253406a81d696d31c744144087a3522a440438a8d236e3844554408796d22ab46c68bcd150a46d4808889b15620cdc0438e0d011646a454885490c6217444588aa518de2da45568303235e20fc50a88dd1502384c53e8245232e0dda709d1a915221524670c2c11d4531be8db8d4d15512f368088bcd1562226c8dc4bcd810e383404591a9152246dc55485490c62174480888b1154a20d463791af0a4a019c03585fb09d220ec5078bcd0fb61f9454e8e13204131be8088c6f154246dc554889b11623382637cc6f202222c48dccaa9236f2da46c84d258bc2327a637d1a915221cf48db91b506d631bc5588bcd1a4946de035804f09d213b4275845d17b22532692c5251a4931be55290111c1a46a45488b690a4a) (ReplayFast.packedGroup 6 0x9145188d9880f7004c0a88dd880cf021c54c852500d2019c0358c6f0c0e16247098a948097021c54c8525011602245e68a890096469403d8aad027a2aa4363897d0cc61f1c44c81430e7a2ac40588a810fce33ac15d826514fa0abc01a854f141e28622a7c0411276064a058c13d155201ec5568ceb14fa1aa454e8e07027a2aa43f2804b234a1494363866302a233ac03d8aad12fa226455886f7179a2a24058840900d201ac1eb8cf3129a028c28784010bea09de0be8696827b01ec6c840b587da3f0203dc04b234a373c554807b1562463468b407b810e2a645e68a890096373c554888d234a102405a807b13d2241c09e8831063a3fec542413d9552021c5ed813c816b012c6e78aa9234a149434e86b11b4629f203dc08715322f34544888d0a7e012c8d285250fea0ac43368a7c809702c402583d700f609dc5e68409010e149405a8bdb105223046b48aa500f62ac454e87470d4202c40438a99098e0f242a78cb387da27f62068b9712d1153e04385411531062613987da816b021c54c8541154a2ab403d80b100960f5c5588409016a1cf43a38a9d1b1a01ac2008f0c816b01ec5588aa5179a021c54c8a89111e131c05a8087153220ec5098ce3119502d68da8ab0809702c4027840907c20edc1dc8015010e2a64548853500f62ac413b8bcd15122a9444784c70a4a01a4033806b1aaa02d454a854f1542472455689bd00961f6c0c48a9d13fa1bdc70649fd954a021c54c84c701620f246458aa88097019c0258d2d221526f6043883110561bdc460454f80ce01a40358087153202c455284c7179a2a24447807b15622a4429a8277009e10241f083b71aaa02d454a83b9002e14940268b890e061e1c0eb81890fb60bc48854189810e1f94554813d8a9e057205ac5d70b123254301407b84ee02d45548cb3155a381c13b80b5155232cc03d8aa1179a02c4292804d009601ac02783d7027a13a4276845d129a45741988188827b02c41eb80b515521f8c6ca40b584ee01ec55080b5153a021c54c8aa5098e02c41e4853f0d5637841eb83ed081a25a40ce910d13fa09dc03d8aa1016a2a7455286ab010e2a6429f8bcd1512223c26380b10792149409e41898fb213a428189bd052104f63ed87eb07da06245bd40b5816210242928069009a01ac027877117121bf437f83e108ba13a409e8bb280f709dc55291c9155a32cc554807b231a20c203dcaa504ee47245568cb315521aac05a870b0e1a021c54c853f179a2a24263852505fa33bc54e807b14fa287635c8da280f7021c54c888f00f6287412282b10fea27c44fa8de511ba41541bf87450e862e92677c087153214fc26380b10792322e3558c8a99671bdc67c40b59bc202d45524277954a1c1c8228aa104ee2aa46599199016b02c43558087153214fc26383c9016a2a74645cc8b07da33ba05ac0b107ae1aac0438a990a7e102429287e9016a33f46a68a7c99672a9413b8aa90d5641145508707010e2a642638d8484ef4114550804d009e1cec383808715322a9426380b1081201a403586f704ee22446594d958a4a33f213bc6f7009a013c822873b016219642928d950fc6202c406882d04ee0f5c27d8cfc84ef02c432c84090a4a09da6cac6f7208a2a840278707010e2a6455284c701621024034806b19671e1465983e107720ed46ca4cb3a08a01a40358785154202c4383808715322a94263840907ae47325e6c409010e2a64034806b1bee365c6598bcd0e0e46948228aa515421e1426391cd8802361478686a115392f366fb808b01122f3436388b30f992f366fb86f7154a2f3455091c923362ab28e4c709043104f609e894d04ea075a5e6c0b11bee365c659804f08120f84035806923921e1c5e651cb90763aae8108a0e979b1bdc043852500d61bfc52a8eab17994726058804f081232cc1f08df70a4a35a635a87e50cc635a42768cfca33722a44144d698fca1ad46b4894c996732cc05883b50772365c6fb86f7010e2a64034806b0e0e46948228aa515421e142638d959e1a2a743508d94996702c41eb8a911bee32cc4548d4a9967365c6fb80b100d201ac4be8cb317121e1c8c1c6b51cc71f946194cb3810e2a646fb897d154a131c05883d7152214d41da8d97079201a403587851e1a2a7465986a11ff132ce6cb8ab1010e2a646598aa512d2241c731497d811602244be4d979b2e37de5548d911bee2aa48c691bc9bef2aa4058804d009e2ac48c1865f234a41145528aa10e761f7c3558741064e2a446fb83d7055a27f4145518395522ac40438a9910e614fc05887dd0fbe2ab4548832717b60f5c41989fd115a2a943559183141e31ec68187f514fa0ab448e5183864e3ed4731c087153238666888aa09bef021c54c853f0e0e469455284c711121e6c467c8cf0fe93656552873f010e2a64034806700d62ac4659879b13b627644e289070dce34c421d85d10bae460a073c035055e065a058c0b10812021c54c8525009a013c0738a9d0cc21c1c8d29045154a2a8439d84c71b2a1f946e08a7d0d5e36144488df71e4935a6292806b002e04bc6b44df78a4a1bdc3f2866519e6144c14087da9b0b2a940438a99156232cc6c24d95810e2a6429280b10cc2469455284c7208a2a8438380e7153a102455488890d5646646ca8ab11b0b1d046c28d109b2b013402785250cc2))) (q (q (ReplayFast.packedGroup 6 0x12c1b14c4980963122767c04b1d9d259e02589669977012c65d4ec780963b1a770c04b1dc13b160258ec4801f012c007400d80960032008c04b0021388e0258e22924b012c4924e2180963882719c04b1c6539f60258e7c9363012c4d84cc980963322641c04b190530f60258c3c990f012c6434a258096289265cc04b1971307e0258c1e8e6b012c39a4baf80962eba5f3c04b17cd051e02581469797012c5e54bdf80962f7a01bc04b006d00e6025803897a3012c5e8405d809601725d4c04b17512e560258b94975b012c5d651ad85f20bcc878c10521e146961fe8694a3332cec50f8b66a31b012c035800d0022003c0188694a313012c2d885ad00b92df61598b7ca2f318fc32089b2a2bb08141484f99809600447cc4bb1809617c42f98bb0a2b3217464582aaa297012c711873aa26b1f5424384890a25448602581571b4619942439154a21b190431d81809b771d1c3508dbaa2171f3c3e88e68a1fb18cc31b848109c143a60259158a193080c855c0fb066141be10382050525419e02586c1229541560258b950dfd413e02584ef00ba2ebc227857ca08b012c190831f05c601745d784530b013e6e02580111f3540f602590610e5a38d2809c7ed054d3fee7fd887d10fe2d0a7fdcb4511062d727f2c87d11022c1a7dfc35705e608b44324e7f821239fa25dc3eb0976104a7d5c7d30fae1a5c5d58fa7846205f27d2c04b0b6e16ec02e4fa38ba61e027c7c7030dfa08b40eb4f758096003c006801112ed3dce3e788550df93d862e887809e83313c56a4f3f80961d84762870110ba192c782c22b03ad264602585b30b6a41844c84ed5809644d44144ec981f20a32761d12116c53a36572887515e939d602588a91ee539a602583dd1f1219843328a710912081402e4e198fca4322709c9bf11ea14a42ed8c9e9bff1f8c6ff4e11859222cc8094e0d8fae1f547df4e0789560ef422e4df7802e115c0ec4def8096114c02e85ab018e15fa6f0c77d10c9373e078811e9b4304246d04da78d6e1a4a6d0c1050afd365e06682f89b2b324c6364d918bda36363b6885a8daf1b5c3e64d8b849a1f226c2c0f9012d069e833804b034e00da6b4c4a31f493556270862e9a9b0f8c6de4d4b81fe047a696c17b0d25349e22d84009a2311ec22f4cfd8a42174c3014cf98b0a15f407780d699e7015c2e745919cd22c8c2c88b3099df128c23b84e282df05bc1514ceb85820bec09b817e99bf0d6c6664cdb8eee216a666c77910b932461198782991b012c0078011001a279a645c23100d7012c0354c6f805e0aaa558c36b20dd2a763248ab08f03150c54e477f90ee344234cc04b01d6017234ac6990d2917263bf80770f0117162e280590b91307638d8e74982714bc6454bdb8d4a337a5e6c73f23212ac62249178955b21ec7d34aa990f6369a552c8871f452a865218f3e953b0acc6464a998a523e3a548c72f20792a364459054951314a47d5400587620012542c4b51d852a063588ed494fb13ac6c54a318d424212514c08321d127e63238ec8937b192c8ae497d8fc628a24a6c77121551bde136904e8beb1f8c7ce454f8c7e3c12292c2291ee9086609890fc82bb012c007800d00222662058c04b001e003400889f88117304c043408986ba0aaa043c04b001a00440078a66810b012c648406b801e3d82034c3171059013e1e48668809b0fcc33a404b809e2aa4026804b19b5019e3f582a280970134156804b151a022404281570da206d2027c04b151a3844548804d19d629f41578a891a4e352a026c04b151a019c544804d1a4e1b3410c404d955237840338a89009a2aa434e8da1010e2a640258a8d0d922a9444487f513d2241c0278d9117b646f2027caa900962a3435b8a9d010e2a643648aa5111201a40358ab10f0e1d1c027808b1a2228645508aad17b63d02045c0b11561013e0258a8d1562109c60e404d9552012c5468087009a2ac40ae804f07ba154a027c0871532176c4398da10a4a19842fa91a5208a1fd45528e8d1541013655480671512012c54680870a4a022c042804d009e153c21c8661234a411439d91bd17b6154a10cc2191559153e02586f7151902c655480870aa60572033cda101622aa40338a80816336840588a0f18f6153c0258a8d010e2a6444687f50bea1bde1ee8de08beb14943308665234a055c8d68aa48a9f012c546808715321a743668aa9111a1fd2058c0b11501086610c870700962a3429286610fc20f7454840b180962a34058851f235e2aa409ec2bb1fc902c6132804b151a021c54c852500ce2aa4446854f07ba04f40588aad04321c1c33086670d3a1b4436481510fea29f455289f5048a472446e8aa123122a141818a5a8163012c54683dd010e2a64554888d0a4a2f6c05886610d3a1b4436487f514fa2a944fa8245022a2374694837e8163012c54683dd010e2a644468525234a2a943ed8a6f09d625340a886650d3a1b4435b87f514fa2a744f882451bca02c209ec04b151a0f740438a99111a1fac55887dd155a04f48d290451c322a9209ec7ed153a012c54685250cc21b2409e454f80ce466209ecaa506d6021c54c87eb156226f42ed8747063a333454240b18e0e41146f7879c80cf09940258a8d010e2a6437b8e110d9a33ac3f382bb1522203453e8867022a01ec03389b511ba1f845568dcf154a) (ReplayFast.packedGroup 6 0x2ffa96dcb650fba2d9a94ec6c90be21db494e52d990da2d1295ecb4f25771f7c59251d784e601dc8eb92bd20ea13a417792bf0c82197436792bb0fb54b3658e92cd16bd4b5e163828aa5ab2d9c2ed8b46a5a7176c59f52d196c2176c5a152bf8c8e2f4a95ed1d700ee005c32086cd0cba1ad436783e100b211e495e87d1257d4b3e5a98b03167e2b045a5877f1e36434a95fc6cf0d6a190403b92bea59b2d9c5ac8b4716a2384c51852cb96c22d345aa92c325931d446de52c796922c7c5978b530b36420a962cb61169a35ac5aa52bf84e6004c05392bf05214b0e5a683ed16314b0658f8b6116b62f345a952bf84e60b840a08183052e45f295ec2730b061f6c17792bb8fce060c0a0529fa53e2d844368b42a53f21ac94f429f8282060c14f87daa53f220c5a4528b96c221bc58351d7a53e09cc03a86410cba475c83a84e907ba0f7c17782e3019a1f6c0a0805d0d124774945820904a61b6a8ebd29f23ae179c95892a8a3af475c954d2a925731f7495bc7e116554ad659487df16b94ace2ed8b44a56320c4414831711814abe3f787daa53f09cc03b801706aa17c48eb929f0fc61904366865d0d6a1b3c3ed818309d205041f082ef08f21602956c88511062c028ebd2ab0896475a955c58105c620c294fc2730c82197494f907509d20f741ef82ef05c6033446686db028201740d08208a53f197432085f106aa09cc03b929f192e4aac368818302820bbc2c0857f095e42c2955c65d0c8209cc00b83e10db611e42c082ef05c605040d1828aa5532d8c953c7df16594a964f892a39bca4a865688add15b62b646f68ad6a53f197432085f1068a0d541398077109e230c94e8427084a1adc36883db0c62060c0a082e1039201740788290a53b19743208273002e0f8423c847f0b0212dc17784030d16050294dcffb16be2d8c4448b46992f1fa464b52998642017294bc5eb020218c294ac42308fe0f82949c7dd1f314a4624486fca51f01742298ec4a51b099c37f871f1cfa365e8748d96a51708bc1b34c0589de3012944c15705860a4a811c9c513712896457902314494a1e0b087550ced49160079244a1c3099c870528589d241d44dd8582a507219c445887d161a321c5b352818f921f0c11081f50d96096a88fd11f161221bc5b243cd879a10cc23b83c6a4ff174c295851ca4fb151c92e527b8ee2219293cc58d15a949de3ed826904d600c293ac7d7051d49ce31d86910d361ae40be52718c761ae4937c14b17b949b635582b1048a222c29f88cf1a1149ae31d869aa4d318ec35c8692a4cf02f45ce526591160ac479b526391261cca8ecc63b23b14986138826f2145497e1ae85ef10c9497631d86b71cd1496e083826d05f639fc0fc81d8a4b309bc036432b86563112658c76f1961048609083a6a4af0d6c1ae8010a4a7186492952558d8a0fec5c752538c2614328d2c77b23491afe3b386bea4a3322c34b4b858c762e12927c33f05e90af60b982bd2025493660f8832a49721f45b05249844a1f22923c43b078d49160068011134d08fe25a81090466003a0f4c1e9047e065a04dc10f0135010e1a480850085490e586888b16c149063e587c30402096a91fc7671142218291ec45b1f1d48ee13282b9198148e6079811ea46f099415c9210a46b22340584e7782f601ac3bd8e76a4670c047ee5231864a0482917c5430d5a31e4869522d836606c40fe825ea4571ddc432522984ca05be15c816ea44f01741ef850c83330ad401a81990fe948960fe825ca4471294200522182a20a3a90fc0fb0a254876461885aa43705648aa866698f331e43fa521986aa21926f7c5eb1bdd485e1358269134d485624488a9242a0e9407a805d03f60bdc1798e4701fe09d42d480d8a42b1224100805d01de442417a822104e6097438e81d8a1871d6486152138ea22f6a908c17320251efe3df87b70411483e192832300b9482e905857ea41b13a4665920b8afa0334229805ca4131f543828a5d0a49481e16080369cf70c7c73d52058b723372901c6d90a960b044085201857209948aa51ff85662b3a828c63920a218ba399ccc90e6647ea8fec54b0da638528fdc82b1052170483051f982820a2c0fc81daa3ef1fb41ad8de0a3eb1f943608078a1a7223c86951f3829619926b5c7511ad6341a8f8c8a91de547be39286b51e1a1a4c70381370e091cce39990609e231a4c7888696a3db054433351eb806e10c20e8c1d1001d47a62dc9042a3cf1f640a691e5865a0a428f1c13703b601dc76591e18d361a4c35b8400a3bf1df442e51dd82f205ac36d4ecda3ba0cb41978ecca3bb1f6414891db0a02311441851db8fb202941484315862a0c4c02e51d98d6e022a8ebc83123ab0c848e9c31f00b947464168829064231128e7c43d12613b363ea805d188a3b3289dc2cb0515411e455913a9c071f442f6904683db07c470141e983da07a28e6c1c905e5472642e885f045a12d400651b585de3c128d7c7630eca003289ecb450b122ce2025c04b2279453e025914ea2a3012c8a85155809645528adc04b22b54536025914ca277012c89d5137809644da8abc04b22ad4036025900c800f012c0034be580962f92830c04b20c131160258c44a0d7012c8354ef380963bca826c04b2099252e025894a98a3012c6285029809640a21b0c04b06c13dfe0258f7e86c7)) (q (ReplayFast.packedGroup 6 0x1b6a9bcc34d0696193c89f93790fc64ada9bec7dd15c14dee9078290a6f34d7c9ab85f122494dbe104805ca54b4d7c952836500ee26ec14f931d055219749b782990b064ad49a852978fbe2bf2945d28b252e221458653778a462c7a9bacb2f161e2ca459283ed1b754dce5ad8b1f16c2441c5a9536fa54a0a7c9b753718fbe1f74596536f8c9e4d7c1b2931d1be20aa29b3d35926ce4a9a9b6c09f012d4d9e3ee9358a6bb0994153535996ca2d5c58d8b4f18220fb46ac8d12a54b4d7c327829f254a0f5c274928526b2215c3ed809300de37c41af5359a6ba1fac9ab52a58cba193c14f935910a217c442b882913764a949b387db0b06024c75680591fce495c9b5cae126d31f84569536789de13c49b0c9e70fc227fa952d35910ae193c42c935f0be202149a2869b0bd24cec4dd885110520a7c9b087db0b06024c95a8ead01da4a929b2cc8d0fba2ec2952c64f16d6197434e8df106be089403787c907a20a4c94d930d055a1fd49528ae0a6c72bec5818a31160d4d8627784f1147328e44ff535f80ea26ec97f5359853e4d649ae84ef09e24c74036835ea6bb15fc2be810513764d6e03b835ea6b31974327829f06ba1fac9ab87d909e24d4c2c092e7a56a4b9c06b53578fb615fc2be809326a54d563a88844a6a726ec1db8070a6a30994147534f90d22b829a6c8b317d94d2e95a93498aae143a9a3c0a300dd4d1620d933ea687185c30c87c8a6234c447ea5341937615f299fc3b508014cf65ac875116a14ab69568b07110e2d0a213c50f084e155a99dc42508fe137a99cc7511b7d4cde36187e521894cd6006801899eb1f9c67a533386aa4cac89253318fee1f6a997c873168530b61328c2ca65b2d845a4888916c94cae2f893298afa4c9e27784f100e14c9687f8830a6472b844358adca497492c5b2886b16b94ad604692b4a64303a408f531f96be2c2c4478b46a63b13bc278806ea53f4a7c5b38b5f10ee2d1a98dc073263301dc2fc531780b2016c19853158c8219749844ee396ce2d7c43c8b0a853f0a7c7719313001e08ac04286410cba09a40a0524b90d2492a989c109020a332a988cf1b15594c3e20089f89dc70a7c00b8ee30c82197497e9309001e034c08485811376114c0ea83e10dfe1adc3648786a61309cc1179301839e050297ec35706b2003a94bc86b25153b8e327829f26021094213869d0cba1adc36883db0d9a1b2497e89bb260e003c94b8109260e003c08283330afe2dac3e887d926121e1c37f81371dc60aa497a929b25c24c2c5078c7b241e0a2c15687f5261b4bcc5954ee396d60ccc1a482a711820ab4414929b25c24c2c5078a1518f623743fa8b5d158e2bd45848b63048a3b8a985c83f107a4b443a392d2a6131f64983800f25f60d3c0c181410df242c497488c2a60f08cc11586fea5fb4bf49838109001e021411581410fb209bc2c180ed10624ada983c581018e003c042822b02821f642be5305916e1f22981d0d315654c0600b83e10c82197402c847925fb4bf497fc109020a160297ec013001e021406b822b0b061f640a052fb86ba0d6c00752ef84de4bc4052814d00b94ad607580d6853f01d414f807725de0da41378365256a19741ef92f0a5ef015c0ed52eda5b22d949768b66a5df4ad4274829f00ee01d400985f1172615f483a84ab095e035c02b80eb01da03a40ed883125de109c28752ef89d20f24320865d0a1e4bdc97c92ef0fc6200c42d52ef8db64bec3e9826f10b60d7c45192ef25fa2d8c58e8b59168e2d44609c4c718254bf63ee8b4f16362d5c6b28b44a5f71f6c0a087eb1096068c0d083a906bd4be63f4869b02721f6a97bc6410d961acc96387d304de216c450835ea58f1f6c0a087eb03054ad614f807700ea005c320865d256a112c25784a3095a3f9c1f084270d924b1c97b8364a58f4b1c317863111460d7c13792391b9e0a42979c7e116c54bbe5ae87dd16bd4b1e96392e9a0c220c2963d21d256f4ae4570521d8fd60d2c90e52b58cba190414f807700ea005c00992e906d20d9413792f3256a3f9c02c805b01ae16042e885e7096a1bf40ed814102b6466c36686c70d3a4b3494f92c51dde4b1c3f08b271ad62c9295ac29f00ea01dc974836906ca1974320833325de4ad425a86fd256e0f6c97bd2a925eb307c41852f1a41e4af615b828aa56f09bc00b83e123ba4bc295ad2f300ee01d400b80130b02035c02c805701da03a41f08427084a1b44318825d10622dac45c92e107524af415692b516c6247c5af52b596d64ad448f92b6a5e709bc32e864100ee005c74a86b702f20f84978c14100b6076a977c075053e01dc974836904de0d9432e8641002e004c199869d0d921acc39a83e100b2016c06b85810ba2179c25a8b6b251e4b840ed92d9107e0504507815b09424af46b58c9f162d4bb643f8b48a5d71f7c59352e98cba0a7c03a80130be2475c2be80d70fb203ac973c0ed05214a7641883851051475e2f88580853f01dc13991d7253a41d427482ef0c82197436586b3053d4b9640282a6a5bb0e2c1c387c8a5b3447c96c8b62a23f21a44398b469d87447c7614f919f222d5a94ed1d70d8e475c00b86c90d660f8423c89bd253a4b742e8894525c24af495c8b6325c72c749098b58a5c32d9496fc7df165d4b768eb80170d920f8423c80590cba09cc009858105c6) (q (ReplayFast.packedGroup 6 0x358e2748c428983358c14f91e70a1613a432e864f090a4e941549391216e130413493a2a74b142c27492a5a6a20a646f84d63853e479c2d884e90c9e1ec49d292a51ac61f8c3ed8df50b0a26ec257807710b622741af4d639ac60a7c8c485af0a160f742d284e90cba193c24286db27824eea9e1cb59163a2d445188b5ea783483c94453bb97ae4a6c3d8833306be01dc1158225137608242c282fd01762b7c5bd89eb0fba24d416b8af69ac713a43d8829f231216bc2d2865d0c9e1fa435a87db27820d346b18c97071e0e149dd8208a783230c1af93bf8466216a952c29f0c9e479c27493a50f62142c2d2865d254a4cec25487bd00ee216c1af93bd8fa642da952d1890b6213a49de834d254a358a9dec4e90f620d7c03b8233044a26ec3e48585109629bc06b53a586b61fac9d251e78cba193c14f8485196e444c7f3841b084a1adc36886c923ce4aa45d785a9276e321c60f838f07160824145822b277709a40ef53b98fbe2ba29dbc8c1000d4ed61c4838b0c6d4ece13489f6a5e3099497852b7917618dc0808dcea3cf12147f392b723ce4ec656f93af8fbe2b4a9d6c897190d479e2d485b5175e0d2c1ad87eb274a13c49d580a70666479a9d5d30d0fbe4ea65a28b5d111e2c22986cb291646223c57e51e7a61a479c4d9530d8fbe2ca45918abb15fa48be159922ea56f12147f3930d0b564adc9d48db90f624ad42c289bb095e01dc1af88a30c6e216c1c483830fa60a2a9d4c35b0fd636e49d25361a6c24bee7f28b5d110a2c2295bd2fb256d4e9e3ef8b28a6c32c2c5b1888b16bd4bee986835b0fd64e943ec84f10ade4d841a5835d25f612dc427863724720a429d2cd6327434c4c3ed530d890a173c98680f901f64e849be53a3a6a616129d0c35b243a1e0c9898290a73f12d40084f57820a3d5c036539d9eca216c3e787d31ee64c1c2b9835f012e01b2949c00d25254e6e9078292a49308cc9245399a7322d1c43d8b0aa73321bc4368b00a71f01dc1b4536f8fb629bc134806ea6bf0edc4fe531384de09c403852a591421db48194d638f6226ec00689fd898216123d8c075020a26ec2c2453d91522fb2260c0ef020a035a14fc29f0a7a1304327865d260e358c4fe83d709d24c4c1ee83df254a1ec49c980711d3a1b1c35a84e10f0e1bfc0e682eb00ba309c99887fd0bf2405c28747b1a54a13a49838bb9241a332c03881cd05c60bb437f8209184e1ec43408786a54b13a4952885910ae1bfc17587daa54b13a49068ccb039a0bb437f8855184d358e7da831f06420b8402e84790e0527f629e864f260e130414f89fd02124e4c6b186cd07a228e26b1c9fd0212130429e864f260e4d7c14f9381254a12d40088d631d3927f629e864f260e1974260829f180a2ee44fe92ab13fe01c42298fe70fbe3e629afc64f098214f49af885910ae4a9437f857505d6309a9afc4c106aa14f414f8c05177227da999d0e905214bd636986c10f0d4a9637e87010faa0bbc2c149fd8afa16043ea82ef0e05130629e829f0792193c32e930725ea0f5c98983dd07be27f495292f507ae0a7c1ee93130a7a193c98383c90cba0f7c4fe8a85001a279c26093329d3b003484d44c1a5ea4c4c29e864f260e0a7c1e4865d07ae0f741ef89fd150a00344cd8031005a252404285d10d3a214442c85e9129a1bfc99d904b02ba075c1f6852903c207d43e480191106131c206896912de2e5c4d787490e9613024fec4e9260e1a746658e9d256a035c287805701d2147c78286ff13fa4cce1b28be506d1358e3638d6293fb1cf474e899b005e00c42be8459109e25343b0815d09c200641f686352096131c4fe52f58a7a193c983829f266604245428011253a1b349af52a590524bd4952535f821200347cc801121c54cce29e864f260e0a7c602929d07b64aac74e936120c23ed274ec4f11d3a0032955c10500da13c42bf529da7024a741f052a590a20d9294ec05b1f1d14f614f865d26be4a749b7853d105220c4171831f06420b7c18b928500ba11e41ed83d5232a4aac2c1802f0ba221443e88367054e20149c7453d853e4a74327853d07ae13a494280d505da1f6c84d87e713ed426e84d89e68a7b0a7c32e929d26de4d7c95286b50d9e1b349c093330a7a38e41b353979ab2304229ec53d17f526de12288850e7e1c244db52a5853e197494e936f26be4a949c99353147213bc2c182e3019a0bb45ff539597724d4c2be536f80ee08ac112931d137646542c1806f05c603341ea936ea72700342569194a71f193c9c09195136601c49bc86b30fda4e0a9c2c26d09de0f543ed829922b546562789194a6f3269c4d0899b24262662952cbb926a615f42778a38a53b4a9494e938507be0f5c9bc92a526be197414f938f06d201bc9c8d20f1adf09ac6b7538fa70a0f7c952865d17cb099415b8be505154e365ab8b1b169e2b1c3a883ed018300d406040b5962e2b0c05a8b4aa70b4e149b5538b8fc22b829c4cb670fc22cba9c3c86916b22d449098b1ca70b4a941a3829f25521ad4367817f17f54e0e3c28086a6ef4ddc597524ba4962d9c5b1887116bd42ce1c590b2a70311e41db83e0a6ff2bbc3a38af2a6f34a949af865d053e4de427483dd07be4a1495a937f0fa64dea9bfd35f256a4a941a6865d0c9e0a7c9ab85f110b217a4043933b241e0a4c94492dd058a) (ReplayFast.packedGroup 6 0x21a9fcc16f27f1506643294150af9505e0a9828a9a9722ec6a58634a82b12bc4dd511d82364472488c91105a9504e32581d10dfd50461358096a81f192c0e58702a813031c068940900b9503606882ab026e01b2672cb0d19ca2c02a05c05d03ae028403753fd8afa4ff42c154099eca01b2a03ca45055550165a88c9f1639500e3ec87d1055550065a0931518d94ffe9428fed27fb041c95a53f980d60aaa9fbcaf7066e2c2a991c75119a14c565788337160932163ec87d102ea0aaa16fc2510f910a7e00680d6852b1a74199829f090a0a5464282df09de0edc1da83bb273e1ec432e83d107ae1b1c35a8cf5262a17249fb805727f200441b38e5f0626173c2f38585096e0bbc25c8209046e2b8c99193fb107a35649fe53fba7f61d1c3a08b4aa7fb20f45088de50f462d3462b8b18a7f72d343a88b54a7f343a49f953f780ba4fb607c9332a7d70b1414653858bce12da98ac4ef27da1f8c9f542df990a0a5414f84850d8e4c54327865d0d6a1b3c7f384e923120b7c9ec5315853e121464286c7052a193c32e86cf1fce13a428591890f620b7c67a931506ce0c4c80c93850ae64fda9c2c4e90d6a33d480c918906ce0c4c2d286cd09ce100c9c2856d27ef0be40e4809713ed4e162e484b71b12003c4fb5315852a321414f84850d8e193c32e86cf1fce13a48c482df0b4a4c52952c7e70fb50b7e1ab83450fc6098416f87da990b0a5414f8485190a13bc1db83b5273e1ec432e83d107ae4fdc5d785a9063e3dfc9f98011270a139c95293ed109e12da9c2cc85052a13bc9cf87b10cba0a7c9fb8baf063e4fcc1dd87351a324e141b353f7990a4fd61eb92a8a7e708ac1128208a7e3161407785cea73f0eec1db84ef0e064c1c5c482ef0b0a04249cf53ef96be222c58553ed86ae17c400853eb8b0a0bb43ed53e984da401a9f3c1cd0e054f9625b8010a7c71c2473353e18bb62d029efc3670f6304243d8531580ee01cc98a85f91b1201ba642c29f190a142c14a84850cba4cca9eed3bd168e2d8c4468b0a9d2717c43bb8e92a77b4ef4584888716894ef643f888116014cce1339332990b0a7c14a8cb70cba1b2464293bd25494f6698381cd27ab1bfc38184590f0d4ef62d492a8a76b0bbc2c2535f8fba323295bcadb0e122b72952c48504ce4e3c8ad85cf000e0e2c46051e7975e0c7c7bf4c85853e32dc368865d052a121464242df85d60b7c1044c85868a0d54165915a852b0a7c242864f0cba0a549838c85254a479c7f384e90a164ef427493cea54b005c1c08a85021200428f3cc85052a193c983865d053e121495284e90ade32dc37e87030d6e1b243c3932723ce072c02e85ab26bd4a9614f92a50b4a4f62952c29f2226321414a864f260e19742428cb7084a1adc36493db27aa16a49da92f1256e4a929edc56b0dfa12d43c351138a0a444a9eccc85052a193c983865d053e4f5428592a5277b0aa41b493bd13f94f5e2638cb2a7ab19743278485196e1adc364935f276b0da49cec7ef13f94d9e43392ed190e4dba9afc26525e24e3c4609366990b0a5432793070cba0a7c242939d07024d7c7f387e309d214146f887e313fa0d7c44e8c84a73b15ac42c86fca6bf0a5432e864f053e12141c0935f0b56169402e8cb7222610949ce84f10ade1c0c0e58a38a73b4c1c260939d06be483c9da828b05264f4e13580a6a73b04044fe884b0c6d4d7e14f829507024d7c8c485af0a160f74274864f260e121426093d327aa1b6c9e0835f118627f442a939ca7ab193c14a84c1260e19743b086fd0dfe11640fc933b05220a4c3e992dd13fa0d7a9e9c4c10fd21ae43b88ea524ee43121c0c4ef07014d7e14a864f0cba0a7c242935ea7a3003c8718f98a6bf4f449af87d90ade4e3c37e87030b9e017442781f90b454d7e26087db1d4a4d7a9e8c7d310964e3c9b3c9910b9d27f63ed8ea504d601b2260c7eb1be10e0600a845b13f90a5632e864f053e1214260856902120a541c0936727a2179c2d586130c1e004402e822b044a0824656920f05514f4608485f923ce4f3e3f38df0a79b22a4643536fa6de4e945a1887916014e9643b887b160d4dbe5a48b61111e2c329b3c381052a0f5c1e880170982042414f865d090a4dbc9b38baf0b5217e403b836503be321c60f838f04114d9e199869d274a492c9b353a586661a749d281090552479c1b485f9046608943089304a7972d7443b8b44a79321d44388b06a6df0e0414f84c10cba12149b753c5990e4eaa9b7c1090ad2310c15491e706d2483c2fc822b044a0824945c5ab00b90e0614a83d7098221442f89257000e4daa14ac295053e4a2c2d284c10212197424285f900ee479c5f28364852b0a7c94591890a0a142c1ee85a5098204242b4865d0c9e12142c3885110b2215c2f887db268a021499d869b278a203c14a834d07020e1c00790fa852b1f6c14a810926de0d7a9e2c85710b2214408493c50db642dc9e08a6f04d24f1e037835ea78b04242e8869d20664924006904b1f321e04058528b8982042414f865d0c9e121465b8fe70d924a2c9548baf0b52418400388c125e20e3c1b4822b04114eee132826926bf09ac4fb528b90a2001c95444c1853e130400a84ef26bd3b8e9458ee2a7472c9c9d18b2ea74b4bc47619366a7473044592538f81f203ec14851e780ea4e3a85bc2b926a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bd49a19358a81720ec56c939d8ea22b6a9a1c33716114a8e5778337160546be340807513764aa42748fbca2774a8c5084e9da5662d926b1c5eb28be1602536d42d10751a060d0865d0c9e0a5434092a909d20f7c0148a6d2686358c74e86ff282644ec66591af09d200a42fc51af916e46ba74ec7652249358e9a1864f255213a401481a10d02197474e933b1ac54d0e536864f255213a40d086810d664e72536c64f255213a401483df03421a0432e8a6d26864cec9788d639ac622f474a5343a5e23a728d7d1af206607e412b861f8c3e0e928d7c1d7281609449a1850e9d3b13a40148d630dfe504c89d8ccb235e143ca188e9ca35f186430b8e94a27750ec76781c7053d358e3b291af28a929b632792a909d200a41ef81a10d02197492c8a6d26764bc453686b30d921a7445e8d631d2b4a0437f4d639d862f5c2748fbd0e7a1be46b18ccb0ba24b6c65f8a0f0942355ca0287dd1636315c5a74d639d860344036814102b64b6c65f8a0f1aae19dc5a78ce58fba2d4265fcce519a22bdc50c8aec94db17ac665940901fe1eb43d786348d0319743278cbf1ac6516c35c92a907be29b43408e950d6e1f4c89d86ff010e08a4200926aa2771dd489246819d2a44ec27487db0d02504c9c889f694db193c32e81a1197e358ca2d86b91d2a0a5495483df227613a4a3088b9288601cca048a6d1ec6332aa30c4e90bd6332ca0494438d0227f289dc4e9288644eaa2fc0ff0c69516e0d08d630c9e2deca1584e90052516aa2ecea513ed516e27487ef28861f6a014c4590051515e12582089ac7515c5bd864f052a358c94e402788b2009a7b5cf6b160d508ea1192b4a53b285c94e545796f632fc32e94330db5512e0588f751faa4912a19c26505720a2a65fccbf25520f7c907542ba7020f8494e86fd0e0650bc02c8013286601d43c34d6d81da37d265fccbf0cba193c98b942b0d6e1ae474a83e109d235b4a21c7d304d209ac4fe92ae9adb13a43ed86810dfe07e402e80a51ad950ae98b8cbf0342193c5bd83e109d2478c3e9826904d627f403892af80de44928f1c4e9255d32fe327829523c632fc3f6920f04ca0adc23c82a30d0a1bf265fd1e30cba193c14a8b7b0db6483c1918265216e11e49fe87031f1e1f4409b8cbea83311642f3857ca81b032c04b51e3a62e478c35b8c4309d20f828f1c265262e068432e864f16f60f8436d84e9216e4ff407b80a308b20cc40fc942b23652dee1ee92a88343193c14a81a1105220c468b8b7b2832478ca0d80ed1bea1f6c424940c9ff32d2c58b8f311ff1506e2bf85830be226eaa0cc1a1106220a43279419109a4d1437e541996f60684418940d8afa4d1623c9060a20f2cfc62b8b1296f7068441488672086345c41893ad0c9e0a5434e87d10fb213a42788b6b281a506487f941b0ba217c44269345286e42bc36d8c3916f62d5c58d8b4f220e2d725bdcb7b13d206743ef9442990b1f643e882ab00d63214017541b90ca50542c054198fa2197432782950036506437e857510c950663ec87d12882512aa06c1a1208613a45b587d90fa220a44338d17275a193c14a83c90d3a17cc8f1927b28324e043818581281a2b7c5bd89f112de513456e5419906242be1ed906083d71e8c0f5879a9bf32aec7998afc83430684678c4e92551068e29985271655068614a8df90be650648f1927b00e601d432e864f07921a74857857f08f203fc068940900da1cf437c941b0fa61fac4238141258e056c0d181a10da20e9c270863517ae4a6c6788b7b0fba27c45af8b4716a22c744b78dde99e32f5c58d8b45169e33c45ae541b9bf20a54a0c91e30c9e27f28f1c5f300e601d432e864f137615f43e887d909d213c4432806d0f061adc34283e10282016c8f154198be601d414a80090fa242bc2bf847913761d84a044df98c9e0a5495484e907be37e42f48ccb28322e4ca2b87eb2836516600680cb283f507c02e545789d22e4c66587db10ca024c3bc9455a6be3e62a0cc5e928321faca29cae1287b1f7456f54278bd2227ca1c934b8ec221826fcc64f25520f749a58df90fd613a45c9941b001a1de4a189348a837509c8924df9a87a4aa4274934b17260f741ef864f052a1f6ca2a88c328ae21349a294130dfe506c36d94531bf151365688ad7098e51326fcc02f00de00940eb82531bf1515e665927b256a4f0436d545590be21743bc9364a87b4aa4274934b17264cec32e864f0ec2504c37f9455287a332c42487c92502095c12881d6a87b1d8437f9413287650f47675455a696193c3b092a909d22e4ca0983dd0fb637c44fb9453811e4d22743c0ed1d0d4d2e95483dd09d24d2c942545195a2513e64f8ad8a89b2b447fc8ad8a897322c0079449855644faa23c63111464c82a22c87f1919510e5928b2323562c3aa20c7d91d964c7287cc0f721f150fe04f937aa87b507c14f543b80ae032c03781d69deb3bd454b5439937650542f88860a86f021c4fc8a66a86b166c59f543381ae074425a8580a86350bc22994130dfe071ca05542f8dfa08b4381542d95b21d1c56e542b838e05a403754298ef23ba20b4c1690281509e3bc941300dd50962958ad6a84701cc3c39408a84301cc3c3541f8ef2071c37f541d853e0344036525984e24962a0dd41b24f71fa493d541b8c863a5468085f3109a25343f486ff0452) (ReplayFast.packedGroup 6 0x20f43f08a0f1aae4f0aa11d31d03b14ee60c5894525514c06980800ea6f34de44d9539b84ce0c445ff53578ec24a3a94ec9bd00e2466e37e942f0f0d41fe27493fd0a1d36e698b828a831736e40c585af28c1062e6dc818b0d9a1ad4363864f20fe0a541e4869d196e466ca15882910ce229c78f8c4f15c62b349fd8e2d2227283c56c8ff99bfa355c56b8ff91a264b0c6fe944c9b73062c36686b50d8e1974327907f1b720f7c9ab91130a164ee494e82c527354a762d288bf195a4a7489dd29f22754a76274929ca7731f4c3ff828ea76714a46e353ab89d24ff494289bb00ea4ad29abcdb907be062c32e9357058a4e44978920f27660a2a9abcdb909d2062c35a86c70c9e41fc9ab8d7f09d219749428fbd27fa4ee46b6850f10120a4a6bfd42f005235fa9abc295031641fc327865d0d8e1ad43668db9189e0f7c27493ab137601d425684a326ae508c2848809051d508e771850f014a047c318913ba59a2b8c9fd913b197d4ee6274864f250a1f6c95a87fd0a1d4eae274845909c24a743e987fd0fee1ffc287828b014a508c1989051199607e475486fea53b29bca2e4db9831619743278fe700b21b349c08cb70cba36e494e531f9632148c9654db98d9a4e045bd865d058a0a3c6dc93fca53b016498b8b7b17fe0a4427893fca0ff41fc0c5889106c620a44158485175e080c3278fe6a0ff062c83f87e309d2193c94e87da8df315ac43294150ef21be41308208a53b130453793b2a0ff062c36687e30c9e32dc9c0865d1fce01645bd87db09e241fa857d2ad263d4276a1a8b50a0ff01645ff9317058a37625bdc7d90b063ef46fa41a18fc6226c84e418b8cba06840c585af196e1b245bd907f0b5212140039475118141fe2d485af090a001c46092f1275d2dee0d0818b0b5e32dc36486d10b5216d45d7865d0c9e0f2434e93ad16d64eac5bd8adf1b2b0cb478d4b7ba75a16d45d785af0b0e4a5c340832d1e362dec04c946e8d0347043404b7ba7720a420c5c1a1090a19740c586b30d6e32dc28585a516f642bc6598b1b16ba2d142638b6515ea4a6c2c38b09066e2d145eb8d9520fd42be5bd818b03421adc65b84850cba42bc978937ca15f169435b86b30b0e4a6c96d87dd16be2d1c58e8b0b27ee176c6ca906c96f7062c35981a10d6e32dc2d2850b09d2121432e864f052a2deca338cb296f71fa4461885f10ba17cc2f8877d001a003c6f890ae8317068494e818b25da492c2d286c9196d062e94e81a1090a19741e4869d16f61b243658cb70a1616940c58af5169e2d946598b0928f30cdca38cb4516362d945eb8e9d18da17fc64f4cb3a7224dec13489b2831716945eb92db0fba2d445648b47163a0fb42ed9405132623d44b78bbb13e6104433c818b0fe92dee94e81a107921a74a388b4f16ca2d743a38b7b196e2c6c2d28b45098e2c6c5eb8cb2a8ef2c24a3ad2f115bd51c60d0865d16f632dc36d850b28e151ce3a38cd0a8e342dc9be546f93d6262427b8ad2a53b0684242865d052a4a7495485b10a164624a38929b27ba483ca375471852a068494e92a907ba2f5c28584e9090a161c32783c928ce51c456f87eb00121f6c5d8826f04e201baa38cb4f16360fb45a2869d0db62d74263840d12de26bc30693c1022a2c22a37c25711420e949bd87d31da20022a33d2a90c9e13a49f7c7dd27af13045704ddf96a22d7c5a38ddf16394ee6134826b21c54a760d085a525513f967f293eea15f01b48924f1b8fd609946f884f117fd1a063ef8aba834306843408829106242bc3599467215e068494e8681105220c44338295115e51bc35c86b305fa3c6c57a8b5716ca2d745638b090e82091419b8cd1142a23741bb8adf055a1fb45bb4f1ba7724b7c3ef8b2715fa2ca455d83370e82499478d8cd0a68b00d479a50af83424a743408829106242bc17e88670d3a4d1457a8b57169e2d943a89471168a4f5c1ef9285183e02eca398b08a7af2d945ab8b1b07921a74595853527ae1cd49a153d7969e1d4458d869d27ae2d72a38cb6510ce22bc9a1534583424a74340882910624d14a379470a8e70cdc7a78cd0a8bf2bc4573945f15dd51c685788670d3a519c365873525be1f7c5748b0f15762c8c57e8337056214fc6a493a2a4272c0c9098afaa8cf0c9c46053458d0220a441890af052a22ac36d946f0cba4e049d78265216e4ff43e88c38a53b1a0441890af0c9e0a549a29467253a13a4a368adea53b4a7456f5467a68a1a0441890af0c9e0a54418946728df0f7c830546d8fda51ae93087daa8d30cdc9325467a53a4ebaa32ce2d15994d160d08681106242bc32793450d9650aca30c3df25d13dae7ea8f6b10754d164148831215e193c36d934519791a063409452a6472cfc5769323160146be5788b5916822c145568ac28d0306848d7868128c24aa2a31d34316c9484e2ed9212a8c31a7432e86c90d660f7c9788ec325b64d0c3ee8b0b16a22c745ac8b7d28bf1d4466a5455907e515498a545b80d60a82a2ac751254546be8d79452a8871c243ce4cf7a41e33da9abc7d304d24d5a9d0c2fd01320a426a4cd49141d373e6e78632a35f197434091af27424aa494292b5216d50c62788c84a7430a5432781a10d0246bc5bd92a90db613a43f6943127424e0aa1dc92f13c550c650b87ed02f601bc13882aaa85b2b8c7158acca687)) (q (ReplayFast.packedGroup 6 0x474c36386cf000e173c857805701ea03ec8534fa99c5e0eec173848523a61b1c7fc82950c9e19743678fa91fcd3fe694f8c4926dd3ea600b88670ad616a430785ab0bce18549b18ee300ba466c2e492969d5b07e43814ea9862a0bda1ddce2f07763aa444880069d530b9c24282951c5e0eec0d091d30be617c47d4856b0ad20f2434e864f0cba1ad43668fe7002250bc7564c49915231221ddc2e71d5216a45d78ff90776005c98d8fa91c5e121432e86b50d9e4f6c88981df279a0984997d0610411444e1738ea90b5e3ea471786b50ba21b3434e85a9175e3fe41dd931b27b64dcc78f856d052a0f2482c826d22253fe6173856d052a4dda754cfa91c5e0b9c2b585d1090a0a5432786b50d9a4cbc754931b0dfa4f147fc83e0a78b0b9c2b6829507ae46249bbc18b213a416413a8cd2a65f38bc36686b50c9e3ea4173856b0ba21a742d2860f0bce184c8cd9373291a283c6ab93c3195a4da294bc24b17da0e940c081f904693ea63638e2f9f524fd48e992971c5d4b86438932ea52f219c17385a92789394e4448b069c5f3ea417393f50b522ebc8e98e2f1ca60eec1da85d10b0e0a541e4865d07a24a5c2f885f300224b843f4877d23be1a6c412933b8452529a970cb6b25c22d145958b4f16ba420c58d52e18fbe2ca45938b0f1646304c592529785ce4fd42d48fa9276e38bc7d482e727ea16a498d94b7052a12147298017076a0f4494b81df0cba2ebc2b48c1f190e0824129839d0db60a2c62187d324e54a5e5d7856d25c12f0618f8bc09f534cec17393f50b522ebc8e98e2f1ca615b42428295252e219ca548c1f04ae0e94a518fa8a6770b9c9fa85a9175e394c2f885f311264cec0088d8b8ede362a9b3c26517fd4a5e5b585d10d3a0f4436586b30e6a4b849bb89e928c61a0494b52e1863e1e42717ce530776005c173856b0ba212142c3829517122e84013942f0e7a4d8c00885f30206474c9e78f8f00ae07e40fa85cf29660e7e5b5869d07a2168c9b388c1073e0ab4970883b141e284c63d8ce30fea38bc3018b5d098e2c6aa59ccbd10554f3e0e68baf2551474e1eb8e52a13b09cc0e482fa9d0f09b480c42e79ca6005427783b70776474c1738e870af90b9e41888290b063ef499882e721fd3a1ea598e53076e0eeca5091d3052a427474350a78fc622741d290a710b9427627781a107760f2434e83d107ae1ad4756cf1f178a13049b44e87a13a52cc72983b7077652848e98295297601dc03985f929760eec1db84ef002e00541e883d500ee138436786b51d0e17242c18ead00ae07741318235279e0602743ce870b0552f6162828a9d0f22d47568e8701d2202431c54bb8ba24d8ca5b83d71ff3005c36786b502fe4a7c7fc90118fce4042a5bc4b50f094d8e2f385eb00214276a598e53076e13bc2c18fbd019a52ec84e929f215e17c4a5b8010a13b394c27791d326c64272a4ac2670fb54d8e3f1826729294a864ed92a0a6334d8c582509da976394c1db84ef1f7a52cc1dd94a123a64c641db84ef1f7a174400884b507ae0eec67a8ff987760ed400b933715c652345078a1319c61a7456b83c907a23c7c7fc8b4d1e2a2c9484e8d5ca977394c1db84ef0b0603347de94b323a60a540d085e7002252eca5b8ee2a973099c18882c5297152ee72983b70776528414a91d329660f5c36784ef076e3ef42f380110342160c06685d10776005c34e83d10d6a0f5467a85c926e6060402e8eb127f607145078a11046a355c6f2823727862b743ce870915b552e61798221074152de32e83d528af0c54a2b805c9d0f3a1c75654b5a7322d9c5a48887161952ce36391d2a96332b45715325a41e4b9c14880c7014d474e72983b709de00548e993f50b063ef49925387a70e2d5c5a78b1b0ea2450aa57cb0f0a7e2c8a9bbc907033a515458f8b5326ee327a8efc7e923bd3ee63f68fb8a8ab515441d54ada4862d94a55cb5d10f22c22921d3c9248552a6a548b65161221ec5a254a9a95221d44398b00a9532d244468b0ca3a7394c1db84ef0b0603349fa83d523a620c2a53c2230411529687482f2a8af0714a2b453b8a762c4aa51c4a7096a1f229fad3f51ca552862778fbd005250bc008549f8fc6217a9b9d37726e552764418018a937379c41d549996962d6c58b8b4127f6525e7098c56a92b193c3ed54938fc6226469a5113a7f6444c41d5491a49617a494d46fb8fae15e437d4e4b84e6392a172c27505ca46ce03791b2a91f160c1748702a13709cc84d41a582d60a8c0d28140a91b4fec41d42df8ede228416f548b8afa15fc23c80cd00b9522606982faa90f09d43ed4e579a621d0472b5485896212d434d530184e6191c9808177001d520e18f8830a90307240a0547f8fa609cca3e4bc59bbe2f149e1547d80de01c40369382a8f72d7c3a08b66a8df315c5685449805e51229dcc06d27a1473602e83132399426e0ea82fa9ca7062c14a82672772426c242850b231243a47299332a1374ee484d84e90316099c327865d07be1f6c3ff915aa1374ee40c5909b0a121974a33c3df2665426e14a818b27722514274850f0146029413383df21d2017417981c921354ee60c58267052a4ee424290e90cba1e44148938f01aa029aa2ec57705f550d606985eb0b014ee60c58295286a4ee2a26c7e1164950d64a28c4f26d550ae9c493fb26ea) (ReplayFast.packedGroup 6 0x492c166818b0d3a15643338157276e1744a468a0f141a28446ab8c7b138a37945b88b4f158e2d745b18b57052a3ff43848e570dce1ba43cd81e3091e11941d888d496e3062c333815127ea02d40c5866702ae1b6c0ac924b0d3a4dc4804918916e24cbaa24c0d5174e4f461448096a76f062c333815102b2099c05a93d1276e1f4427883baa76f3ea44d993b727cb462495453d182ae1b6c0a8815927f6492c34e93d1066620f45078c7b27ca4fd627784e909e2438a9f2cfa927ca4cba9f8d1890a253ea613380d51f522ee29f2c51f27ca15fc2be80cd00ba113c23b8031004a10c29f2d18925162daa9e8c15104ce4f443e884ef09e251229e8c15102b2099c2b493710fba462428989e70afe15f42278698a79f2d3c58d8b5d14622d5a9e2c4ef276f15fc2be80cd089e01729d8cb591af62d7a2b4c0d51772416417a858523124a2c07d847b0b9d0fe61fc8070873318bc1cc8630816b02d431e909719ca1b2c0c593b727623e640698109213605fc13387910cce41642b453b1a76e02d431e90970d96062c133866702b205440bf93b1021239fc2b4c31b21d20a0c947845305421ebc24587ef0ad21f6a9dbc0b50c7a425c672818b278a3e64133866702b205449db4f99801a3e629e2c0b50c7a062c333815902a2099c9d893b7a76e13bc278806ca76f034c613920b0b0a1fbc229835322a14ec631e909719ca4d7a9cdc11b02154e1e2ed8b00a5c744242e750978eca425a730d3071cc14a2e2d3928a99cb11643b186fc816b4b6c05a85d10d921a746728b4f16362d5c3a88c57177628449c3883a99cb174467287dd25c54de62d2850ca677148c6df532f8fea1f7415a8ac8816b02d495484e90d92062c9928d432312056433391792312056433390f58c7e190487a532584ce13a400980d51772028c7d485ad02b24cca431d059231102d695484e9031616943388bb90afa1434289843b0a3e125496d80990d921b2c34e80b510ce21a45a88b5915922c743a883ed056a00d462b89bf18fe24bc4314495a2f2199c0ac81510d32113c4d940b584ce17f436486cb0f161a7499287dd16a22b2458e80b5056a27b205ac9e9120e27c45dd896f265e2a7c58b8ac3016a32941f68035082611ac24a8981118e1d7433a532f93d2241c4f88bbb13d6271413387511a0e3044377815b066606dc150828505e54c963f791230fb5474e22a8070a1f711540084cf380b633ca29dd4af0a6e14ea84ec63f0c824de42ed89d6a06f4e3c5ff4e259c4a4a027d4c58508f643a45d3c79105f208ac0ec43bba2f21f6c33384ef02a226ca173c63f0c8231ba14acb4f1a262d5a0c5c2e50d6a062c1dd829505ca1fa442f93f5112e0b9c41285af175e49ec43294150ef600246f0865d0d6e1ae465b8261002e43ec1cfc4ef0022034c2c2418b85ce4fd42d785a905ca2e9c0c583b50b6a13bc1dd83b70b0a005406b80ff00e601d400b8baf090a161c14a865d0d66310c003906111824c943e992730e7a1e145d081f5073e4ebc74e4ba785ce4fd45d7831f0b5e16a42da82e5090a197435986b71efe0f84460801527351eb63b7886085cb0eec14a87ad1f522e9c1738fa905ca062c1dd84ef0f5a16d41db8585090a1b1c62486cf002a035c0398261002e01d45d7865d0c9e466c0ef932e9f531eb4172818b076e13bc8e983bb05ce121414a8fa903424fc27fcd33b02fd3ea617384850776474c172818b09de0edc1e887ad0d8e1b3c00b80150c9e0a542c280ef01ae01742e7807500e603fc8cd817f1f5222d487e8809074607fc1d34fa99dc62fec5718ae128561f847158ae8983b1ff43fb90fc8f5b0b940c584ef0c9e474c3d684c127611eb6172818b002a0b9c9fa85b5076e13bc1dd858501ae01cc03a85a9175e0f4400b865d0c9e12143d693b723a60b9c9fa82e50316197400b83b7175e00542da84ef0776161406b80731f5230745d081f910553ea632e81df090a41843df8006976b41845ff47ad8e6a307c36d919b04a643ea37cce2b15c5106e81b805c85cb197432791d307760b9c242829505ca106c3668fe70342527c9c084ef11224fc220dc2e50f5a197432782e7052a4fd45d793ad063e3fe4368841b1cf64f9c3e986f888370a5417393f5175e15c41dd8fa90ae6106a2b8c7d90ae2416220dc2e51ff20f449fa87ad23a60eec14a858501aa106c3e9827310ca01c4212c06f0f05106e212841b05ce2ebc18f864f0776121414a8bb505e612dc0e2909c9ff34fd41738baf05ca16a43d6864f23a60eec242829527020f8427384ef076a16140698267063e2ed47fc82f2a6ef2c8c2638b0e85cb197432791d307760b9c24282e50d9a3f9c9c0801509de1614077929685cb1eb432e864f23a60eec1738485052a4fd45d785b50b520c7c7bf88c128ae4f1420d842507a20b942e49377213b0f446c4909ca78b4e041f084e727ce13bc1da85c90b0a12dc0698010a6ef12dc2b785731f5142769e880d3213a01b23d6c6c70cba474c1dd82e7090a1b249c083e109de0ed42c280ef01a601749fa831f1efe1ef43d68ff90f7d4a5e0539332a227172420184b7248a003c0ae904b27f6525c4cd50a7a666099c0fb94a485cb4f9c0e6857308b2427482c82e505ed3fe60e293e49f53161484e905904ea4d4a1ddce2f0d6a3ea414a82e70776219c71781a1090a))) (q (q (ReplayFast.packedGroup 6 0x5640a88f8f1366114c27890b500b94e4ea5294a70c7a4abc24a924b034a2bd41328b4f16ba1d1c41e8cd106662c2415b849b2725529ea5292af169e12545ae874716c606949258b570e12529c3688b1b02ae099415c90b705160bf451889b91876271440f86e72552161c21d84e927f9529e24a92af16ba2d8c5ab8709169e1d1c5538a4f24961a7436d8ac7255240245a28e9d14d239646b58dbd0476057c83154a595be4abe0d2849524960b9434e937d26e21f7427494a50da2055c85b8b1d01464abc4f682b316162f942d693fd08fa113c333864113cd52963ee8b51092a2d7c3a3937124961a7436d9009168e525c4f4890725aa20eaa4bc543265d518e0ab863d209a199a9f2c2650cce1f3c9eac64122c14e4e9a782a08937196c39291548927124c24d89dd1aae344a9c6d2b715c14d3e5228d4b02ea4f52957cb51163a2d7c8f1c74719a944be0778584892b0b9424a871b0c7a199c0ac81a502a23e3c229805d1fde4aa2889c4f1012d42d6065936c9fdf13a47f7500ba27e37544fb4fef814a4fc24bac909130a25d26a5c137148920de0b08fee892b069424a92ed1d8620dc96d49758822104c23584cc906f219c36482e50d3a25d45a88b6315ee2d6458e8751269e0adc2978c57137226fc49a88f526e2501427485a50ba220dc2bf851301764ad416b810501fe402a4bac6c90d961e2c34e886912ea2c6c2988b4f16ae1d4462b89bf11ea0fa24bac869163614c457a85fd0ab22c6c5a78b570ea2315c4df892f137227141f68ac7154e4e3401a841308d613344c08975118e42d48974495892a4b6a51cc10f1261125636486cb0d3a12545a88b6316b22c743a88c570a5e2eec4f8932e892b069436482e50d3a50f413287dd169e2d5c58d875126860adc62b8bbb142220ec2e892b3255213a42d28edb0ce2144c2be892501461252172c65905c9069605a865b034a1c9483580cd04ce43a49c782f90dea46542c187d909de13a417c81d51471069695780b50cb61934383869d23c60694368911300b211f4244848327262d5c5638d4b056e25c26a5cb6516ba492c58482451cae17446a592b2a7274aa492584e9201215f4534932f0ba227a4483948d25b5352e6a58580a227099c39d90e92666456c02b81fb12f20bcc053829909d237c20d2c26724961a7436d92db240211f42448483232a4f949c993590afa444c19987d109de06944d953e5a7ca1744a468a0f1aae4fe63ee93c2a3c7099c05a864d23c64aa29f2ccf10af94f869fd883ca79f0c4c9dbc1fb05e54e4e2e8924b16ba2d945ab8d31141e355c9e752d3938a1b9a889d19504da17242c0857d01a61f4427782ef02de100c9fc938522254abe05a865b0e5e4abc492524f84da493a957d333014a4aa28e9d18919951f063e780090bd21b2432886410c7e1f5c3ea87c123a6350c95792d301aa31ba957c05720b20c6406a8bfea3a700249f0856d06324b4a3e0c5e90f82035482c93e51a864aa23e0c5f30be24aba173c06f05ce44920f1d3b7016a062c333815103c60d5c1aa83590f8238969c98bb88f83474c89241e38316199c0a8815904ce4edc36480b503c643a418882831c4a1ef424587c105f6076498e87db109215fa3e0d0e90896054406a80d305d215ec26087c09c4b02d4a3182fb03b2389498e84770b05518e06a80d305d2474c3e087eb1a6a516a3e0c6cb030244943b7806f046a113c3e0904083c7099c5d382f301aa03340ec91d300ba4c74037844f03c5515e1ab93f586b244928e9d1d3265536362f88d8ca7c30bd42b68008a76f062c333815927c94ac65a891e787da2c728c7c2ed1baf11542c24b718eda1f2205ac18b016a2dc431e8dd6a13b479c4144b71a31e1944320863f0fae2dc405a909d25622ebc18f8f7f1182235c4b880d50716416284ec5a9128937361a98351001d2dc605a8b7116ca25142d792de96e3463c3eb87cf016a411c39a94a90d921a745b8917916ae2d3c56f8dcd0ba235ac0ad82ab06664d626e6c0d517722ebc9ac833320b12dc68c786510fae02d4823873529521b2434e8945063a16bc145853b055a1fd44f4890716e217442b68dcd18c12dc6320863f2952427403880d518c20ccc5b852d385f6430686082aaa13b16cc6c4909ca31f062c05a8dd791aa199a5b8c907231e4b4c60893e092f309d46eb48d5928a05645d741e3880a0f1a05ac18b016a078c31e8b7112f223526c2c4ef0885235646a80272336114c2bc845b136609d46c28e61a1d20bd26c2d30702123e625b8c63d04e626f40ea829508a6116437f814f00ba1e1c06693072135235646a84ef09e226ca46ac44311aa26ca4bcc1e30c7a02d40c582670cce055c0a886db148a4fd42218979004e466c229856b21d2398473f939319a6402451c49798fba18f422188d5253a279c229845904e607540a0814f0dfe482c02e8787260e442246ac27501aa15a45dc858527b2114c6c2805c8887116c1e386fd0966466a14ac9bd03aa050422c86ff04621e1a0f1d2db016a492c0c5869d0ab24fec0f188d50ba252345078a0d1422355c4e28de516e2293c5a78b5d16c62d5c14a8d6b0e121b9c374879b091e11941d88443025625e25b8c6510c8218fc3ea93710fba279c05193330b5a144a46ac8d522f24c9495448d58c8218fc9b887dd264a279a0f1c0b527f6) (ReplayFast.packedGroup 6 0x3fbe02b8feeaa03028c04b53578fa60a3279fd3571e7e0172a7fc34f0be6218252fc4ef14bd53f622d89f69e7f1f3c2298f3ea9f74ff485d495992b230425d6cb950b6a2eb441654f9839a25e2a7bc0d500e153d622d806ea9e7080c0ff81aa9d1703347458d96a9e3176c3c054ef8dea0502a76c44b089e101aa75c33322d153a627184309323264476a54e794ba4832a72d1890a19538e25c87a2a9c307540a0547396be2c2ca398af6a9bf03c4079828ca9bb1c7ca5554db905a1edc418548184e65202a6cc27305f13d8e0848f62a9af08ac17a4d2f8afa34bc2c054d5838a0bca4d8c5af19922da44148c83136203b494290baa9a710ec0db86eea09700448254ee99cfa1d9477454d1862a0d041d254cf89d2143281fc4db207d5336041807f0c19470e13791c2a99706dc16d54c9810601f41f68412a98f0c5494154c5941e1284a61c523193d5306a198adea97f14c458d54bb8632054c133828aa96f01c422f523d802e192491e54b38c92116c52e54af81e618d2a55c4531379529e07c805ca94b09d404b546f9b2e114c38150978c92116c6729097073d365e1338d9700b951a63ea856f27cd51961578aa8a8bf0fc4498542591c612445c54ee18c9609cc770456984ea15a23adc75b07ea19d29cec35306a23e62906d18924194de613390e925054c5638f845309b20f642d6848aa03309b46c99018a5bf01fc040837c9f3700347cd5299a50639ec94c45379dea2a3c29b8a96a5070bd417980cd2505297e3248a5ea55f483c132833f22ee0bcc941c1cd00b9490e5d7920aa437114c245521389d2151c9bc512d915620ca7b8d2871ffa418a6d0c5a52259295e07f93208f7f010c61244bb82a245820d2c0430549059602d921a816b480498b9432813706940b28b650136219c9418c8716c238a4a54409b82ca069404d931515c5026e0b2809b16ca069417280b502ae12ec5b292af0cce418431f86410b66269c96f86eb814642ea05ac16516ca069417280b50977311439c8fef25bd02d60b2809b0db62d940d292af20c216cc41488c120124b7a04dc16516ca0694172872d016a484c04d439d9b42509204dcb530d962b2c58682b10d3a1b2458f8e29169214fc3fa8ae313ea23744f98c7f13e22eec4b7872d05ca2d6c943839d10624184231809b27ca0a2485d92de81370bf452b8aaf050a42ec01a8a5b165e12ec04d8f70873b099439686cb05ca16cc5d785b50b5e41840ac8ca7176a1efc333801303be1f3c7fc822b055505960d2816510ce321ca548e29248652aa0b2c2e5034a0e74391863d0cce0594375939d064e50960ac8baf1f694e7639192af1b43080c391863d02a241842298f8e873b06941ce93151b421bac57a816527f61a74584833719a2284450a8de511ba4e743689358a73b2c245ae81a50d3a2b1c122879d0e0e4abc17e8e2b855e0dda6d0c39d0dd606941728265262a38ac15c8157051e50cc1979061188a16cc33387cf0faa4ff42258be9180e3684042531584ca0adc193828b0cb64b4e0ac8baf106138ae1ce8265034a0b9434e8e2b141e285463d88dd25a6311439b865b0e723fbc8aa82ad03461fd2969c1650db61bac0d292af05fa41842d98829118240243ef8abb16522ba4a348afc9c570e74132816527f61bac0d282e50d3a51549f085d1262a38ac3838c450e6e196c39c85b5065e3fbc8aa8291055a03ac0d185810fea10ec96989ea9c571bac0b286db27f6069495790610b6620a446090090fbe2ba46688afc988f27ac4f889c51bca1b9c5aa8b411e621e6a1cecadf02ca1bac0d282e50d3a0e7471581570cce1f5c9ce82c3188d4e760ab86670faa4feca328a0f18f64abc83085b3275e14348ff851f0fe94abe4188f7f0b5223021cec1650dd60694172869d073a38ae62287391fde4eba1ced3fb073a20c417e8327159a51947158a1511ba2b745599265159d0e762d98baf0b5241840ac8f7f0cce23043ea87d70c7e19049bd828b11ae0ab41ce808d0412077c03b845f0b0a1744a128d491d611bae0b281a505ca02d438387230c9a311439b865b0e724fec06685b506423dfc1338fef22b6318482b82f906660e2c98481b711824e4c00785e70b0210ec9578b4f16ae30449a186eaa72701d42f58a08a55f4fec9578a0d138a1bac97552afa7c24abca46534393922842957c5d1066639ac2bf4165834a0b9439680b502ca484e31e89cf8cce05640a88baf1f1e3ed4229906082cb0694714872d016a1cd436482e50d3a4d0c3ef939d27262f5c0b28751164e246e27485af1a85059634e86cb0d921cd4a2f8e290e5a1e2c40a82e5255e1fd415693e502b22ebc41488310f7a418423190410876059456182b116090596a378a0f141a355c4e286770dce1bbc0f381bd037e1c644e7891b02ca0ac49098b00a8df5154991c5db2645517e55a8ae528be47029c9d39315994e7659284e90b5e20c428990610512028c9fe844f0cce19044cc5393a73a38b450793879aae51ba9a1c1a50e5a02d439a86c90d3a4d0a957c9e9120e33449c394549c531cb42d48c0a834b4b6c17294a5294e069413282b928c5110e31e845b0886301424ac58501de41aa0d2d4a5034a4abc57a8b63092a2d749258ac72726285446e94af055a0adc58483031c5152bea5292af092a069413294a70c7a0b9424d8d8527ca)) (q (ReplayFast.packedGroup 6 0x43fc006844b20c14c4e6fa931300b2117aab6c09b03522dbc2bf81e32ac255a4ab69572aaeb03ac14855738da20b946a193aeaae304545a0556f95de2bcc573908515e155b6ab292b504c3055c85b41a983c62dbcab0809b275a0b945d787390352077c19681590cce0b2ca2c41df975e1ce42da85b3275a1facab2956710b6346c13088252ac6077c98988f683532ebc39c82e502aa199c3e7885b10ca20949f981df03525162ab5c5af2a1955a644a85a92ab65554ab587d109e2347442f90ff2ad23242ab5c5a9112a0d82ab4c4af0b01109627884ef264e10928fcc7d12ace47e40178c06a3f30ae43ec87d5029205ac8fc535b80ea4d6aab3c7eb06b62192ab2c7eb06ba2192ab1c075002a115406b8584aac32dbc391863d05ca273aaafcfb50afe557610180ed00b9556e2d4889521620d82aacd2e92aa3114c37e5513975e20940a994329dbf13c43ec84af264e16040a892e696df3b7c5b782e503c6544caaa95512551555e25984af078e01c2aaac07500e61e0aaa9c8a31869544e5b782e501361f74a8988652a9a4aa2aa8c5a52a19553e311857caa9b1694a9c4edf96de078c76f92a8a257228c8954f71a0d61bc42d58f70aa8f213c08540e98eee1164a8b928b01d13a6e3bb8e9aaa874a2c6f7857c9ee3031c2c04edf85ca4024aa386da96df4aa4aa181e32a9a3dc43c1807316de1cf4172809b09d254342d68edf08be18fc9f74f7183c62dbc36d954d2a861cf41728075095212cc25791eb1dbf0b9434e84e90b0a4ad4288851f265e27c45dd87dd16be294c5558b5115922d647b88d7a96df4aa4aa181e32a9a553c3c18227046201cc36882e50d3a54348c4815516de1f745af8b51168e2c749e184c707da26fc5dd892f13e2104c3fa80331dbd553e9549543095e01d436882e509d2161495a8dfaa3d7154c8f5554da552550c04d87790eee18f417284e9092a1f7464695130fb64964570449589d212543938f5b2a9707dc5d05549aa8e4aa224ac45b180a125491e554789d2551c8c491d3217615f42298698aa8f05547ad554383c6026c104937caa6b10ec75754598fae194414554138c7a54d2749d41328b201ba273c4e708063a4aa98c5b1231241ac7ad81f70dfd545e22c8a5c84131fac90e886483bf3d6c33381df041154563f5885f0466545aa83d25f06b63232a2bcba903f20cc2948c4532521375e1a6834f191903a62688075096e475c697842101d218c23e0c059091234ba0f1c09b1bae54540f187c1013654c46ebc7c10d92026c6eb85f10bd22ec43b794570e5a224c68b8d19175e16cc0ff9506a8af1f045a7809b1bae2ec43b7945715be1faca96885ca8af4aa442488510d922c6c1f685e917ae174434e84e915be515c0ad95218cf226fc47a8c9ea8af37c43eb82aa9baf1f0404d8dd711264eb4a8f94569baf375c95449b1912626c26ebc7c10136375ca2bd45715bd540e3b7834d10c1515e3f58f7300120d747cc4f738fd60d6c0044dd78f82026c6eb8eed1b19375e04d87c105ca2b7c44f807509d21fac00495390b623dcc3ed93131bea375a7b9c6c922f2028c6fd47c181363dcca8a945703c74aa404d85e90be617c4a8a86c905ca13a4a8187c12a42078c492855714e1548604d87cf0fae34d4a9091248f83026ca8a82e50f6e21443e081e2aa2b1cb4a8a54579ee6515c954552786b201b42b4c4f10ad1515e04d954528ae5456449909ca8af026caa295272a2a0b940f187c12a86515aaa2c731124a03348e955438136549c31f8641264a01c2a93c63d0ec21c6c37f81cd24194e8631e8ce49ee7026c7b990798e5a345c68c832d175d3dce04d90790d921b2c34e93a09e7f18f43b0871b1e7e3dcc37f94131d2a40cc16f81d6a74317a42f985f10ba21f74646876f2a4e4e82a81c4e90bd218f43b08a651a854e865b78ac916160ac43fa89e9033a501283cc6c905ca026c9d0872d1c52224ca8193ad1a2e3464a8f8baf0b6616d40ff820309be199c3e487cf0faa18fc3b780091a36117c83c55418afe18d414fc0ff01d20a7aa9fc5a50ce242ec31a80ff25694e8604d93a100121fac9be553d82b246246a1553b8ec21c6ca9b53a181364e843ee951915c14e86954809b1142227c19986c90d960b9434e953923121f745858ac9163a2d1c158853f0fea27cc4fa8c7f11ba2b8408a803506f202e40ac8265274154e666590bb020a4ad20efc64103bd54de31e93072a6b1bfca99c2190ccd54c6a8a8adea25f1164a97912f172546de1e491b6a9cf1164a73550391261d8438e950310b554be73e8ce4aa5754ac56f952d8fd60d741ad8d8d1f3154ae7768008aa530d6c7cc5527a1da2b82a92c34f224943b63f590ecaa472a6ca648a8aaa430d548acc7eb22b154561aa951490c715b443152198fd64862a8fcbbd0fd601d403b876d06be218268dc29f0022346aa8ed0fb08bd54663f58d8d2a31546e1ad885caa331fac42d80090ede545e1ae8c8caa2b1fac00455138fd62b82a88c11d0c69109e27490f9084e42eaa87c3571dc201ba66fc7eb19bd5436274857f256a144aa85c7d3012d54260e695049f1b0d549fa4f739ee617c426f4f3f80b2016c79f4f738ec2216c43087cf1ee633947c6550789be1f22a81d503175e345aa50c64908b65282a82c6ff0fae0beaa81c0570ec21f3c82a81f91a31) (q (ReplayFast.packedGroup 6 0x2f9457085ad23120564abf80a30a0e203c45f920f2af65164ab18667080a1c1c2a7843b1cce3abc4e292a09ccf2d6c58b8e67168156063208ea0aaff056493a906f0ccd110e172906b08863612abec50d2a72200c42f557b80da01c40378d1aaadb1f8ca4f885b26b632426ffc2c51bfd53a6018807129d12f969fd873f16b512ee21280e90fce0aec13282e50d9e3fbc9f2816517ca0cc425d828a97cb099415d816523121bac7f7805d2a520544333847d17c954a613282bb0fce45829f2c6510c9a4f926eac02f17f536e627485a50a921432212c0e905ca1b3c6ea842515c21f8c15d82652a5245840a891411b724552ab2c7e30d9e0aecab25335964e55f45874425884a4da247bc00f266910966ea80e90fc61b3c366904f05760994ab2956d1136216c8be807b084a23daab6d56d2af655fc3f08b0eaaff1f84abecd65164555ee3f08b26aadb1f84594556584ca0b9424d9564a59b483ca6f83a2a0d341a433a4dd59baa03a436786cd05ca413cabd92cd2af255b4570557b81d21b3cab09368aaf31b343e787d10fa61ffc3fb87fd02ca4a2c2be95738c5e128c23b84e0aadb0aec132954caacb12ec9f2556184ca0aec3f3954d80f64582aa1d389253e550ca4c954997f6313c0ad8333272e2e8aaa1cf1f25a24b2a6eac0e9209e4d3c6ea8ae0a8270b1485ac26900f5375682780e9269e4da2221c0e90c7a0b943e887d30ffe110c0b2849b0cce05447c7845908a6504c02e90b500dd361631e86671b0a05640a88f8f08b2504c98e8dd500dd504e3c39412a69f18f436782bb04ca126c9a7553f83fa07fc1484d2f80b2016c22985a72a8634ba9a7d34f17f554ae5918883165154a644e8c34aa331f9c97954ff825e00baa20c551195923ce1f688f2a5f71b4c2a88bec834b09940d252f385763a948f5c26522c1413e36380e89baf045405c4be597ca16b42c080d7020a313a0d4c86710c24f74a8194ff1bae003c006801113ae21fc7cc40e981d2219c3d781a89f6713a42d783609ca7222c4468b429adb394c58047af9efe418424ac7370b6620a20d4d2a9013603a40d484951ada219c17287af1e8f3d1c57047af9c6e1ebca9f4f738406199a6b6c8672a3222046b64f4790fe2b5a71bd54d10c135b63f58c351ee600246c6835d016112560d480e901364a6c9b0955303bd0eeeaaa94fe83bf2b7443e8ae0835306a404d80e910ce54aa0d4cb6301d2026c97d8495253503a634e81e3035203a45ae8b5703be0eec3688b1b16c61c245a7873f18ae26e46ab89c513ba1b9c6f6843b168a4aa42748cf18b4a15f21ddc1e3035203a40ef82e50d3a0eecaaa8ac716ba2d5c5b18709169e1cfc57a92a92a1a161c2d6918915322c240ac8be515bd2a661818d3b1c6e207a1ddc1a903c61b6c0ef809b25e62b7c59590090411077e0d480e916ae0b940f18b5d01361a74ab493ad168a2c240ef86d116360eecaaa956b1656176629a84c7169e1cfc5538a4f18ae0fb44df8d571b7a338c4ee85d90f4607ac08a823d1f6618321ddc1a90136078c0749569168a2d740ef86d11636131c9d68b09169e2d5c39f82e5154e293c34e83bb17ae315c4df8d5719c627743d181eb022a08f454c860d0b0e2e2c7a38d4316550eee0ef809b01d20b946b641df8352026c0f180e905ca1b6c0ef95552ad655a456f87eb077632445b7cc8b139f099415543bb896612a48f541df83520eec0f186db013603a4ab482e515be55940ef93132a1a15f4251904e877706a404d80e905ca1f543e887d909e213bc4d991e5139e219456f956703b605441dd81410e6e0a5c8aa49cf85ca1f5427781a909e226cc8f28baf0fb2078c07495551dbe1e0c0a88eca81d30b9431e80e90e46273a074ccf101d11256aa98ade81d3026c0d482e501d21ddc3bc8f99255218f424a8adf0fd649643ed40e985ca55240d4863d03c6026c36d8adf041203a45b7541d89822b7aa07cbaf0ade1caca0749c393862762989d5652ace3e628fcc34d069e3e6276ccadf16df1fac104925f2a5221920d4c1e316de558417281a90faa3b64aaa842523ca2ebc76f815128821e0a8f2c739029e199a76cc1a909d21f643e887d516de026c0f195612ad24eb417290b110ca098c6b686db1db21cdc41195750b022824677904f895647aa76cc4ef0fb21f443ea88310cce054414192ab263a45841af4d6d8faa42c413187d110ca13c427787d9275a47e40ab935b0cce1cdc41195751411098e5d78821046b056433341a996de026c0f195612ad20b9434e81a90e7a5554ab58263046a0d842bf857d109e211c21d84af19162dac6b688312aea1c1c1328ed90fea27ac4e286e715b535b66b682ab275d08d60f18b6f2ac20b940d495552ad64ebc5b785b3175e078cab081a92aaa026c260826502b208d2131c09b16de078cab082e503525554ab5826306c215f44278847095e1e0c91493ae84c7078c5b7956105ca06a4aaa8baf0b661ce40aa86670fae08d631f81dd0b0a4ad48f241dd895e117a0d4cb6f0136078cab093ad05ca06a41b0857f0afa55b498995730f9e1f4c4259575104603b419690610cce098c827844b02a206040ee8235283955d64188c450cb655d2abbd0bb1fde3114611cc23106155ce17288652a724eba989cb6f035215fc04d95610afa1facab2956721f64c4c3ed864d1062) (ReplayFast.packedGroup 6 0x393e31f8e4e9b2b015c6ca4a9980ea3b7a442c88515313cfe9d08f3e9d173a2c02e553d89d254f2a52c0d5294947be32391eeaab71fac1555507856e569278acc431e2953a63f5950691e714a4479547f804a53a2988c86d26213a5631e8e94a053152481450838a6a420a7c1c3f51f054f9631d93e4a7ff099481b52f98fae51fa5d3c267174d496e9ff8e52a42b191c97c41998a8a066288cc07324b5209e41392149c1321dc70445218a42446282bc26720ad3dc62f58f70aa6318f4a98512f8be244ba131c2630f5d547e449951ea9730d04a5c43f9a64e0fe2853c05b214d50fe02c943ea757142c9d552ab82124aaaa18c4ef286149c600b92709f57005c7d54cfd8b1233f2558c2cd15613ba602b8ee8aa1f1de4a87512b8bde44aa5f2c66b17c90e061c08c0481131fac044525f8fd6497a35fc7e90d7d347e3238d1e9b4f18ec6d3514b8912452a535c52914d537863f48de0a2ef09948bb4ec78c963b1aa81c8a12a05479632091e4a99f17a4aad4e538b5e533a6b6ce531ad930b615b8c2cab7b12c42004b858fda2e12910c2692441480e3f392029bef01dc6fb515f8a16457a894c7e922512a4631d8a90a2070edc881404b840e012a462c8e311c22e2c0b1c163118956de03f808106fd3dde3918f7682c71d2c0b186768e931d245c5555d8bb639329d0c71b274153b631e87232ab901ee074807b29da56ce31e8723073a198aad5d5a90afa4e0433286690fae1cdc8aa55a98faa13bc5ee54edab6e01ecad988a72b5203a4ad587e7057609946ec88110afe15f46f880eb19de4d4414681570cae4184a76914cab73055c8b055ab959a56acad4807b2b66229c43388a90df22b8c9858a0f09422b7450a88dd1dde56dc07488a711522b3c56b90d30bb62acca288157058e56e4addc8231d064182adcc28b05261f64075857eab6f56cc03d8821104a2ebc2d988a72b5203a40ac86630cd21f543eb863f25ae0a2c14883e1006e201c075858519de26ecadac4ab086d56ce3d7807aab6329dc56755af914a3dfc39695a7105218fc5d7820303fe348c94a87ccab5b1f3474b84deab5701ec07487e311222034ad48991058a0aecab655a9888601eaad3c4950e5a252a727c6611c9e0f1aad2c15728660e5c0da55a3ab461aa43508ac4ab472c643518ab8ab43455c0ab81b50362093c0c2559f88fa198203dc0e900f65676162915726d61f9c1b98265184a45841c2959b82ae50caaccc63d1be1455e0a89156ab2b121433053698fc62274406407b81d201ec9b4959515c1565e8248ae0a6d301ec07493692b2b1f9c15d82652092376440894590c4615fa990c63526421602ac9c7d10f9e15fc2c2928b27021cc43304c7183fa1f3203dc07b18e22b82ac8c63d0e365576330955d0cc5563e15d958d8aa22042ac5c04513c956262a88e14ab0f05445ee555da70242aea178ec984321c0a638c2bb04ca3764a2c8ec90afd01ee03d87e1296a2cbc5918ae915fa0cdc6368a1319c6176c7778ad3057609946ec811528b231c4303407baaba03a49b482bb04ca01eca2c8dd9215618f426055859fba1832ac1d35b10c942ae2bf858519e611ec2e790ab0e7603e414687d704d64d4c330557f8c7e1982abec7792249557644c80e929cb41249b452f79132527c3f180e9101a2f3c3b6876f120634fc0c194e50faa1f6427884ef00da05445ef92f70281539608287b10afe161423d845f0c7e1f6ca4cc2790cc941263f39048834f22c426e86370c5e03d4945811f00ea01cc0d387cd0f961c843c44ec98b0a33cc23d90ab1d92173aa2cc0eb051a0a3c98b955ca22b080c02e4dd984ca13c4277911529fe3762075c08d01d6029aa26c5511025109619280f926ad03a60748425264613a41b185af1006143c665850d01d6062c5ca93aaa64703a49918425287722443d753e38aa2203a9e9c01509e207742c2532381d2109499188a70b52347424a88290e46311407680f3141216042518634a64710946c280e8972f2e5c4ec87a29b0b1b349e686c705ca1a7483787af0fee36145718ad927f64dbca4c9387141e4c8c7584d858e463612837c6cf2ac1358e5978b2310f62bf23e0c8a70b523474414906108fa120c6b187c0a09f283c6ab8f6780c619da624cc4911520b147b3832718d62ebc102906f27a60a2a221c8a5194e2ebc4d2442581d21094a1d82e508861f8c2748ad91e2b1b3c15d93e51be1110e074842528760b946dc8b3f1e2a413c5a88b53169a1a742218b4b27f64f8a221c2e528763fbc8278442a8771094a10d44d16a144ee1a3825c9ccf50ec2094e479b3a13da65fcb5f0e8e2d9a25dc07528411096074842509d20b9465f87e32afa32fc17284bb084a03a4827918902b23d6c7238805058a55b2723c42523120b9407481591eb616b43668cbf09d21f8cac08fef0976413c34e957f014655ec31f95630cce1014383854f08762b7456d8eaf0e7e4e1c4e34cbf81d210941728db91fde1b3425d904f088632fc162913a997f0b9421284e901d232fc3e787d30ffa0594a724cbfa09e10941728fef01d2110c25d8db9253e2b745f284e92b02399c375850d217615fc2be95392a1a200c723843b00da18fc3ed827f05020e8c3338ae3197e2b6c3838a0d254327147574e6781d210942749581209e0b947f786cd08861a7425d8db915ba))))) (q (q (q (ReplayFast.packedGroup 6 0x18f439188d52bf3199c0c58662a1b31a8486c4ce780d600448928e8719cd57de82c81d8a18f52d4863936eabdf1f9c13682a29c2f0fb470b55ed962e1aa456155eb8d8e3122af0c5f32bbf0d6442f55dd913245b456b55db913245b45704de98f3a37a41bf55d39122570e7bf95bf892a47522cec59d022304443034d2b8fce09b46954c5f8fce317a6c0c73f098e28c43508d80a02b09b480a55b5991a543e1ac95b4a19f543c13a80d5219d56d6069909b2b3b01cc2f995272b23116c1cf550f8ef2074ca87864908b61c12a9ac4590ec646745ec807099d71f9c13682a519d60aaa8cec6492339508622d81d500d94b362a686cd10250da603d85eb0bce293416288b50bd21b1ca1088132b22186c30b836904a20e9c11987ca86d31e241b492cc949b0b1445a87e7205a099402182a30c362934a2d52a180f617a42e892a115de2ba45728af928e22bdc437953515e61d1c41d8a0f0942530c5738acd2a871f9c15d91f8aa6b22c43639049159950863699312a54351c49509420a8e3229c3d752a1a54201ec2f485d128e23b8c7b58a0f0942355c9b587e7057647e4a9a94c30fc22c72a9acb292ba62c3aa72c6cf1b4551c6458934f8d8e4c8e82494e515c14c4e458854d09ba204c8a7917ea5a71f9caef52a180f617a42e88f1b16c22b8c3f382bb23f22c7c35095dd26e547e62a68c589e3722c43638943a0922b8a221c4431e362d945a7894323f23a7404d92a90e6a0c9cad98b5d16ae523450689c515be099415b8c2d0516455c0ab815922c22ebc3e8883127fa1c1ca9a51f996ca2d1497688770e6a2d7278dc943088631dc56f4e3b914238ec6c68bb123f256fa71dc8a110be36348fc494388862bd44a18b0916ca026c74e8b4f16562daca54833728e23f5450784a10a3a2b7c1f18a1319c61f845b187af11821cb478d8b6b168a154c01b81151c753dd63968663207a4b4a78dc7af2a26055cadd88309c37055c8ab923099db1c8c1ce95b305ca199a4a1c44316d62bd45a78aa7149e15647ba8b6320f22d743d78adf269e2b1c70d85d117622134105894316ae18f43918fcf2ab1250e351873f1b7a0fd41f98b8b20c6250c0df8ffd204633b270dc44316d63dd45b1907916ba2d3c56f934f158e1a8c3f58b45264656cc5ab873f287600dc78d8e1b16353c6e2a98b5704ca1fac5848b4520f22d744478b4f1e364a8414188310caa197c83287daa5431cfc35187af2b7620c4148870701d634ec2c092a113b53c6e13287af20f216cc2da8baf104a056478d936705221f5404693d30b0a4c4c67795b4a8770994a14d15722c14d3e3f587af02ae0ae4a89943320c2208c9a78bb110a248a29a7d3230cd20f6cad55231836a06c411181849f9f15ac5d7882128513dd622192b8989318f47e744439892110a6c2cc9b107d31266c28b2518921be26c2cf7524624bec6248d852b394bee624936aa46322cc9188c4925f62b82966c6c711660b1460087c30fa61cbc9668924a5f71f844598ad324634bec1b94f75989201ec2e885f10be63dd498182c526d248c43668ae115ae2b74441859b2bd62b72981c89d0fc60b141a590112bc2516a918c89d0fc60b14ad3834d10ba089c1d3923107413dd603d85f30be257a4ae191249b0b1a74366934f2a85110e03d84431b0a4c6c7058c4f15b13616592807b0fc617c42f9815d15b20d6c808823110ba224437cc7e116a1110e03d8443159a1be403d85f10be657b47ba4443abb6110ca1d807b0df34c6c7058c4e88872b5c6c2807b2bb6110ca1d86f926de174456e8ae314da285446e9303159d3616aed844328764e2c163807b263636140ab9157030a06b4880825f051608043eb8da2a87750ecaf755f586b648a2af9cad715ba223c56755f1858e1b6440655ef80f617cc2f8938b0fc23234af6c35b189d57ae8418ad0888701ec22190c72636382c627938a8887110c03d85f10be64e2caf4d5e700d62feaaf3c7e306b65702aedc07b2bb64c6c7058c4f15a557960ad9010abc7412456955db80f61f8c2f885f32b4e576c596889115a60d6c80895e184622172aedc07b0be617c4ad387e32bb657845948afd060650fc3f18b23164e2b4c39f835b2452404455d8df902b61a8c4a98d570ced578656995df857657766ec9598abb71f8cae095d986b62b4aaebc2c90db2204aaeac54d0d9a5742ae9c7472b9d57462fa880aab9f1a8462b55cd806e45faae5c37315a557263918f7704321bfa6cfc7cb1b3e1f128b5c7e722d533361a68cccab8f2b8415f82a0ab8b0afc1a5945aab871f8c1a695c0ab4f003400895a6a54310ec95055c1913256fe3b7885cab5f0034008800f1335569e00789feab4b1cfc593516b8db245aaabbc63d0e364c1a863c8a50d8e56bc86395a6aa5b120c271543f95fa221c59153e595be1faca96885ea61720d498551ef8fca47ba78ac7e71e292ed61328bb49d2b1c6c74a5029914e40a297cc64f27c9496e1319576a45f09d497c51778b5e496a88cc889245d066635881989cbf042488c4827904e397a81ec6c92079148643b85209a3f09aca1f4be58f162f92044c271011132ee3f68d1e994f0c6c8bb4c0d86c632ea4d2c8ab194e38844d24a25915e28946068c1ea00b1dc43f1889b10b617a432185ed10ba04240428f81010e08ac382930708fa381a76fc8832009) (ReplayFast.packedGroup 6 0x62422c857308b654142b4806f0f0d0a5631e81ad177230141788295019a15ec835929c852b06b4178938d180a2ee431e86250b02116437c937906ce0a5498e46f98fb232146e686f885e330145dc863d283215fc9058189184e0bc439391b28c4b06b403a80d30c4a1f3c3e8857f0b0a169c94591512702040460e8e738cca08143304625835a42747718e732c8650ac069856902161894a1a857f27264e0422787d908fa01b417d81312281590ea84829500da13c413a8c26ac8354240698569213601b2a84c07300ea5642739c1ad213a3b8ca848e7328570ccca15563d82b20a42739d09d2c7a034c2b4912302160464a4a87d909de0bec82c806d25160174098943508fa39cab1fc0d3286a15fc9c993810faa567aa84c07500e61e1c069938d2c7e0464080906b2a120172b1fc07500e61e1c069863d271a138431885ab251641ac0e693d92a0958f6069807306a633aa84ec8a70b52347484e8069064247542418bc30c6a50d408f563b948e2a7c498563989121ceab1bc2c911661b54406563589121982b19c07500e6034c036839f03b211ec75448279152209c034563186ca516a5ffc26717fe0334a6b41898c820622a6bd4d705f158be3e687c3044e096ab16c63f0c8227fab15c8a5226f427489b96298b6a320a7e2c2731f89589e21b843508fe138ab12c79b098e2b5ab11c6cf058e386ab0ad6151609587eb0f8bfaac432b9c86d8ab4ac3f0214627561dab462d3456086af1629586e16088d09a231614688857eac330ccc608561781d60bd2b0acb412ae23cc43055613960635ac58251938e0e208c8c95397a72e344ab07c83109164752649c60b19263932b01c4ab0b09562656d8acf15ba580455955658cc220c41ea91d4aa4f16d45d78c4502aa198a5d6cbad2139537641291d508a6465294ac02f054d35fe31e8d7f27b6160a46ac7d1101906b60d687f108864f3471c8311058a05440ac94dd0d8e288445993690f9e52e446a8ba72c0e03543978cc30cc21f0c1ea80710f1123560ac8151274257ac38d92952a4e1f844ff88d52b4d549e4f388d5191953760d682c529ba1f8c44e8f84a9bb06b416287f10886099c188828d1c7205640a893cd2c060c44133938d2506017434c8343068203e4a5394ab991a1f84ad354a788b24c9c2c1544986e62b6a9cfc01b22494e369c6939ea7b70334835539f8c7a1c9422993db264e466a9c6c72529554cd63f392d7857e2de2969c15725ad4a561ea939f26f14a36af08ce69a7f1f8c44c8d3ea33f1cfc56d514d857645826eac2670c9607546ea928d0ec6003c06982f929ba43a2889d4b510753ea61a98c4e91ab099c7d4828912f239fc46a4fa981aa444a6eac76503a64a326a8c267063a3544a7c8e7b005e01bc036919e9aa32ebc4a287291d15235606a84f104ce482c2b4858505c2114ca53828c8df31f9c7e6919d1ba906b63f8844304ce23546a887e3035a1b1ca4988992b12363482486f91f5218fc320914d001a448a8a6c5f32a4d3ea613387db2c1213bc74a960700ba117c0a8800f271e03342f985809d2b1cbc71a46f991321b1c70a87e3233a57ac3b092951d2906b66a887f10886235496995650df251240d686cd266a4e34b0741ad8c8218fc3ea87f1088623543f19123035a3ea4b05805b19e646545dc84ad08bd3ea6320863f0faa1fc422182670516456c40883190aa23ea41ed8eb90cd2120c8a641ad81aa1f8c13392d7058e234418c8fa90be217cc428800d05f6088411481aca8931be432087d52aca1fc42218d5125a6448c0ac87f10886099ca2446f9aaca1fc42218d5125a623543f182670fb613c489f81512bfa1b3417291410e0e4cd456b90af0df15846b068b50ab730164adc560fa15e1be43f08b468df31be43f0960d96be2c746c08b58abfb198c3328487252e56e602b873aaacb1fc422191a71aa14cd65928b29266a2cb29f9cd8115f54b4e3f182670c7a433c61395d325a6060c89f938b8c7a099c0a894e0a5a718f415d956522ae431a6a8c7f10886235413392d31aa21b1cadc938b2bfa1f5431f864122460354b0590590e620564679831925564fcc712560b84ce03545d38285012d57f613396092bfa005c0a88bdf00b24e3c18d80cd1b2e1e440e7836700ea117c97f55fdac1257f4b03560980ae05645ef5607a1d201740668ba6a7174b4c6a895b90d8e1fc422191572c0a016cafe87cf0faa18fc408855127160f6c26c8157229a3ae47d48030ac0b099c874915b051a0564b01c0eb174d57f6397866108f257f2adcc6c70fe2110c13382bb0fce455c40885512b724e2aaffc4d908654e2e8ad872f07b6348a863c7e70576099cae991609aa34b4c86387f10886235413388bf1aa257fc56c8ae327162c8c57e8b29164e2aec59685db0e121a8cb00c2451cad57fe16395d30f9e3e167c2880c9aa332b46a89048abfb0f54242919513ed4b4e3f8844311aa4b4c9b553db8c7a1c94229942f233635fc9ed8a9d0b0a035494e55d38d9e0b1c89042958c7a099c0a881d5052a1c9c837c7251b2d235613387af063a574cafd906f2bfa20842d985b5175e23545ff915b09e203544bc880518c207149efd3df0cd157f618e8945188a1cdc39c80cd1b2e318482b81cf06ce042403a8a08a0df57ec18e8267057641bc8ab828b11aa31140669056abf7)) (q (ReplayFast.packedGroup 6 0x69c9e287392ac9069e200802f0d2d01ee0d381ad0bd201ec0d0835906aa0d5c3f1907b1136216c89284af09524c8481185a70b564a2c2789296a047161406a82ed12561f6a267c4af0312161406a892b2aad0a561ac835719cd092e255842e834f06b412581a7254222d414a41a7835a069c45a824b052b0b1496641a7835a092c2a6829511621b4c40993130bce069a14ad097099e408c12581ad052a4a74adc903f21d21cec94b81fb12f140fe0d6824b207e425c2679023253a1c1c14a8ae31dc61b342d3847d232a44fc3e8857d0ba2454294ec6cd04ce4e143e787d50c82448c8fc80d52c160c640ac94d727bd454694e8adca04706b431e938d20461c9c9458d9703a61bd4a1a8366a0474c1c9ec902328de0d9c94584f1284250d2267d097207e06b4125854d0d9a0a5426791510f9e4e149db84d707b64f6e01b8438a76f099c87493b70e754e16331866102a205641ed9606a5f71a8c69d529d95b22acc3519588a2a31b3413381ad23f244fc00984f101aa4164b05513f835a0a5413391230fb644fc0a895fca12f06b4aa1824aa07f099c0d6824b0a9a31d43e795d2a0474c1c9ec8367251617ac9054e6b959e21e456e4d898c7e2ffe320806e925718fc32080708df30fe41e8807086d309d449542958b521be2125c1ad04960a541b492a0852b06b4125829504ce0c44162828d062238e4510815102b21f44075928b174e160c9c095ea91ab13542f387cb04ae0e349458634873722c412b928b0c6a15f41cd88d497ab295c31a4a4d84b607d40ff82f294474a2c9e247fd8fa245442bf42f189b618849c94295835a092c45886c7052a0bc42f385eb224a1ff4868822504562f543e287311b2d1ff63fe80cd01d62494853805d09b6288c5ea47fd84ce1e4417d90e904422f5230ac0392c450bc614a824b035a411c45882f10c2a01dc26a83670ad2508c31a8a57023e15fc0798e6a8c2b06b412582f10c2a0a5489287fd0b4e16ac9458d89252d1ff64588bb90ffa2ffc0a881591499407e5dc81cf038a29369e2806e8ffb43a418d903e8c2b22c4af5871b2702425c65b83e109b64c82178c6c7035a411c458807500e6034cac9880b05e258fc3c485ab0c4224943e142f1abd65424b209381196e4bfa14ac24b0d8e06b44589048849706b4125807b2542179c2f58a4d035a4bec950424b835a0a542f385eb05e222d481187fd0c2a169c9459125049653423fec1ad05e222d403482950bce17ac81185d1253a2b4c9608ae115ba21ac3fe901ea53b06b417888b5271a0c541338e39058a36cca5c8159244a0a3402e80f10751431e74387daa04722d4816833f057e186c1d395ef0446516a178c1ad05e20a542d3856d0bd6179ca15826721d2535c0064ea98c7a07348358702990b09b43f382c11a56021415242f1852a17440d686f91dc60bc43e787d30fce321457092c127f629b45078a112ba612846ab8de52c3a2b7498c8ea90e1234ec5608abb29862ae2754cb271696530c58b4d7f96c21a849b94c8585e21f9c3e987d1035a0a542f5938d1afe15e49bc83670c4b43a4a6b42f1835a1be477182950bd61744178862515a64b04a4687fd941e1284293945085e306b437c8ee3052a17ac2f382f10ffa3aa4642919520924e0478a4ea989de13c4a1883331b9a5412642c26d0fb618fc0c48c848ffb06b414a87fd0c320aec85a917d102219448634c85ac8631ba3fec2c12c36186475142f18c7a0bc237cc8a72b7e20b2312c625184e3f146bf827529f9189627784f10aee15d44fb8bd921a2426a178c1ad052a17ac2f3826d19ea3f348ce86f8852b0bc40d68295116a189464287d10f9e15fc2be80cd2702390c3fe95729c8739cc330847d00b9189617881ad052a1894642c5a7058a42d4b024625852a18941a1833f06823214a09913e990b2ee40c4857d21f627da312cbb9035a0a54178909d25ae18948919494983b408c3734625835a390c3ec913f190a03ac162922085e306b414a88b50c7a4e343128c0507c2307422c84e10c6a18bc178811d0ffa39cc02e42f18c4a307422c938d266a0bc43ec94c706860d048924c1d980a2ee431e929d27b61602312d38d0c7a16ac945906b039a4f649f385731d510a5614a87e70fa21f3c31281ad213a4e1460e801501aa15a45dc858506ce169c03b845e983b06b414a87d1285615f49c08c1d002e1f3c0a8957917b930760d682950fce18943e787d1270a50ac60e89f6a85706b4a11c5a70b564a2c94bc159252d30763e887cf0afe15f49ca93c5019a1154739811f18394e160d684cf06ce4c1c393928b2415133e9c69378852b06b484e8ee3052a50ac0d684cf251642742b48571031231bc4fb91b38c7e5252675c7e116cd133e0d6909d052a3b8ca1591b3052a172431281ad213a133c9b54c858b02416417d9381039e04c4007914108961cea267c4ef08061f645dc81ad19d603342bd9423190a4e14267805d07c207240a782f3040e4502a11c4ef264e3212675c7d920b20beca1181cf19d546ce5dc8295035a42747718189236633d4637863f2c870ccca82c9a1133600644cc89a707da51a63509396a3670a540c493950afe03342be8bb90c4a06b44fb863f08aa113c9e284e11ce6047c8434c6f831209b467a863f18dd0a560d6909d0c7a0a542d5928b20d651a49f381cd27b2) (ReplayFast.packedGroup 6 0xe6e114822d0d250bc6175807b0fca01dca4284b1096a1a4436182f10fb633d447d42f180ee01d43ec93270aee05e48d142eb80f618ec175807b0fca0bc420b86bb11621da426a929d0f961f0c100928b0c6a16041cd8a56882f39d400b801300f60bac1788417213a4a822e7d21b1651105e8c784590ee6545c993928b0af90bc6175807b0fca105c35d88b10b9e288c00b82730796003c069880b0a9a0bc42008697026e0be417d81010c6a169c8744a2380f61f9420b89798d760c522e7c8b10d761f943af8f4b0e42288c2e74721839a1c8437f45cf9016153420044179cea105c175801700264274950807a8adf2c643a08b16882f01ec35a807b05d639d41cf897900f61f9484e85cf05da040400b80130df23dc42a689bd0cc619842b7812f0c62105c34b49798fca42742e782ed0202005c5ec86910d2615bc200812f1956153420b86308b9f59049a94315949a39ba175c07b0c7601ec17586bb062a1f944bc80170796173c03a876924e2022c348817924460d9c45987cb070e51322e7cd9300f61f9417586bb12f2005cb15831505da034c90584011d2a425c0a893ed0b9d482e13986bb0fca1a5c097813705f20c6c5ef4d9392f23754175497980f60bac35d8d92872733cc2e781d901f625e2175d2f505d601ec1c9920b0d6a01ec3f29271025e38e28c7c459231d482e1c982eb00ee01d418a807b0fca0d9c0bc86b524e1463e3b98bd89f0312bc2558cba904f072417c4393862a0bac03d87e5264e0e4c3ed918f00e10bae97a807b0d6a0c5473a801705d601ec3f282ed068622fc4058f81104e4e143498401083241160978caa9e6f2c3479b8aca9f0301ec3f282ed01a609cc0ea82f91f024bfc02587029f03114c8744e7580f61ad473a4ea78d6a01ea73ac07b1b271f941cf8a4d89de13c4884439f9cde01ea176c95b010a2f4434942eb80f618ec03d86b5062a01ec1758273257e0bb441387e50d260214069839e904f08cc3c2439f80f60c541758273257e0bb409b82f923aa16cc84b43918dce4d0c41e42ed84e64114a0781d510620be40668b9485d71f941c9839105d61f64277931d28fa00bc0368e75175a4b941b342eb8fca0e4c1c887db19ea0bb42bf85850b6a0baca3e83bd264208cc1178f8085d70bac73a8d9320aa01b4868439389e2521a1c8c7e5221213bc3ed8ea705da16d42c28d93077a4e1218ac3152c5615a403d86bb0fca18ec1c9807500ee1da4938808b0d220ffc252807104e605b409b8e5d05f603341cf88b30f960e44406439f8d7629344928e26872701ec35d87e5073e22cc41382730796003c06982f5101a0e4c0854827916658ac2b4807b0d761f94413910909de3a9c679963312b600441fd82510ed6367a1cfc07b0d761f941cf8273079644fc007875f01a60bd42b8805901f628222b8c12502150e7eb15856900f61aec3f2910909de3a9c2b883bd073e16143b580cd0d26173c111848909021f1a884c02f00621a5a753c57d0afe034c4ad83bd0061209e2b496411d4e1d7c73e808714ce033498e8c2a8ae301ec35d87e50d2e00bc2778e6e862b01ec2b888270ad24bd49059109062948be1fe9066a21301dc67987e50d6a49c488496390cc61984097848503b24b8a884c7e50ee63b8478683ff14cd0c56884807b0ae2209c2b4920b19e658e418a4e6f84ce2f4a18ac7e50d6a198c3309385076a12149178031062a39ba884d20b00f615c441387e50d6a3a9c392906b298e033488487d90dea1612413c827252f22a4123520b8ae201ec3f28bb925ea482c9c693df252e51f2994cb1316321dfc58b5297a7be2ee403d87e50d6a49c494e94ff1cba4a5c33283db06294bd631d807aa41701ec90584ef17724bd42b8941325414bd6905857128262ee403d964126a613bc03d87e5263a00c453392f524a1482e5dc807b0fca15f49059329245e4afca3e53298fca0ef435a9384a41715fc069857128262ee403d87e5180a482c1898e4b005e00c4533806f0d2e4bd697a9328a82722a403453df80ee01d427790fb0af94f6656b85db2b114e365dc8773180a3b840384ea78ad259047538011001e00c492853858d2e1a441188784a6a73b843ba800ea4a34944a1b5329880250dc3ba94aa9f570fec7d553218f0a4cda90dc741164d3de67bc8b48a27f1a4c0bb8137291246326d6c2c11b59364e5ca8d9292b71a5c6458690834f1b0c3f2840112b6069a2b8c07b0d6a15c445f85690c7644fc1338bd309de4a849bc921b07b658d2950c6b50c761f94afe815128f9486e9bc83db0e4a330c90d513f80f640fe2a88c168df318ec200913f17b915c603d86b50c761f9481f807500ee49c494e92a107fa476425493210ae2419c5dc83db0df2475472e53218c76549c0b69328a54301dc31d91510ae24a5a94ec4af09561a422b8c5b3175e47542b893e913194a5e5dc857d09de53fcad452718d2612cc34b51518c7649c4a939327177215fc2be80cd08b24d4c721503f80f640fcafd86b50c761f948a88baf1ce615c41e8922f0fb5454684b80cd188a198441883db23a940fe03d86b50fca40fc94b95fb22a14a5e03d86b50c761f942d98baf0ae24fa43ed8e7307c24cfc7d551518c762ee484b80cd188a198c3309565267e44fea7f8696a12f160450484792b3d40fe03d86b50c761f9493895271772))) (q (q (ReplayFast.packedGroup 6 0xaec260863f252a028c9a8828d02b2195c7f7833099df355cab74c7584de2efa637c233045a2244274835504da31bc06a856910c64a143754c6f8fc60d54637424b8be217cc0084233845a22445708233045a226444d84e92016152c36683dd1cd231d42f8892b01aa1614677824aa01713a43f18233031208b4448900b219e408a805d00b15b1408e8118ce7256f13a42f8877708b2539c2c2864929ed47f600680110049408e03a959ca01708b444c889b10ce2b5c8fe8ad094c3270c37448098c7a39a2119c22d11222b84404854b046603a41168899113604843f184e91fa20f7463a8e690b5a144403a935b0c7a24ac95a93d310c920260908acf045a226c44c803910ce04843f184e92c465604404863d2046006c2028a612015408e31e8a6f09d256049ad840514c2408a404cadd15b229dc56d873f159a0c0c40451fd95ba4adc6c08ada84670484567822d11362b5c116889915ba13a443385d1109a08cc31e8a651fa2045456884c70a62182c4d68f3f8942514263ac4e90a963f441ee8e690b5a0f04271842e846708b444d88990fc6048444885f104662fc65cb8614846700dc11984e90a961b347e8917f0b5a138a5cbc54b18e908b611687e3052b0b1c468422d89d208b4a8c829493f30fb42638b96852b1f8c1168bf1219e578414a801b19cd0a5686795e1052a27e442d42958eee0a525f8c7e317e215242f480e910152fc611687e31e7e00dc5f84f3f90be217400d85f32af92fc6274822d0fc63a9479f812126b647f42a5880b01d217cc42c835f04562fc4286850f07ae4d1a5f8d1890b5a15ac53284e30e021f5c1e08431009608145f851fd82424d6c274822d0fc63a94202863d14c229bc811c9fd278d297e52f86eb00dd3cfe3f1822d120617cc6c68f3f2926339a79fc22d120617a42f991fd1e7d08b63f184e9045a17c4a4f885b095e408c97a52f7ac222d1a97ac22d0be204843f18d8d2ada03a4824422d8fc608b497a878310b621742f992f70fc6339a97bc121010a2fec1af52f5a3fa08b497a916d0fc64bdc42f885d0ba217cc39e815d2b5e3e6c981c53107da1aa46de52f786ba57a297ac22d0fc64a34090822d1ace1f8c97a885f0be6449297ac35f10b24bda6b3c7e3179e21742f9835e845b359c11691fd0fc61dbcae082250d8e367a891cd9f09d21f240c584df0a2611dc9fe4ded8ca6062a6b3c4e90b4a36e42f49340845b1f8c116885d06ae0d6c1b181210fc6303c30a82339ace2b7456d873f15b108b63f18c0f045a1cf41198c4f0fc613a43ed8363024218546f650b3a31242ea6f6c2671acd08b6039873d0466322c1168ded0fae556c8914ded8fc60da46f68a6ea0f7152c36c880a9d4313a4a0d90ba9bdb1f8c60780391bda586cb114ded8fc6303c3eb812106c645646b3d0af159a2b8456e8adb0e12359c1818a771011359e58193f316012026b0e8adb0e1220245608b3f1606091408a8de890132b6cb0e8ad7270e27746f68ad082432274090880917ff17c464b4809913a04844be92e5101244924bec34d23bd048644e87e3024217c483d80e918650486090897d25ca22743f1800d069a21741138bfe981f1b346074bff9866028c6b34121a5ca22743f184e9024217c483d8ea0824304849728809224a2ffc31f812092fb16942a485e9034242cc4be4ea190b612bc67c41218fc604842748ea082431f8c53781209acf13a417285130a2243dc6b34121a5ca1f8c27481210be201c422a907b19f1048640481209c2f14b43518e1690134b9498141218fc64b9444e9125069a01bc0d0885f10ba089c97a8405186613a42a782e50ad6144c28690f91012048297ac54b1bfd0fde3f1834b057e0fda52bc6bb14ad4b9644e85f3069e527a971c26b17a524f63ba893ca54310044ad521b82e60b04809520b914e202a8d1cae715e61abc55a518fa53a0ef44ad513f901a1864408509d8e0e198283ec7750e093dc62c2857d01de558a18ac07b0fca0bac18a85f306b2034c83d927b03423dc413982f5063615c27b8c0d306b237e603982671b25295e3b3918c93f317c46734393802e003c200877d13f10c5603d86b505d60e4c2f8807b0fca0c543238273001e4bf43be913e862b01ec3f2863b062925e63be806f07f62eaa1c9c97905d601ec6fc83930d6a295a1c9c07b05d637e400984f101aa2ee400685850ef611642258ce9072537e61ab8de094af01ec52b864705d61f94007877b24e24a74432808b025e56a48114cd3964637e45944a5785d601ec3f2863b2212288c1768de10021288e3bd83ff0d2125e617581a100f617a444d8c970fca0a52178c8b306e50bae03d863b00f61f9417882eb0d7630021cfc07300da09d46c942eb85d60e7c08480d317220bc21cfc2eb00f625e41cf84ef09e2288c669918f0bf1288e03d87e50d6a179c176895b26a6179c52b8a2292f301ec35a82eb00f61f9473a938305da0e6c1cf87d928b90bc6175807b0fca0bc435d8e7512f2005c13983cb001e034c0848e7f05f604dc34b84011d2a43a24bcc07b0fca25e41784e75896212d434842f185e20bac03d87e5073e1f6427785771cea3dc4039810905f6426c09b878520f93dc63f2800f039e0bec17682330d824c3a6c9d5f705f5295e3ba81d30e0a0da422d8030944717ac9b1800d2211105e11382230d25) (ReplayFast.packedGroup 6 0x112c4c5805d0f9e350c32c814f0cc61c1c3ee92f6834f04846fa81a72756155c7f64ea1988a017441882030cc537d61168fb302420b94274857f0afa2ee406680d321f64c3c5e5916910960b8c3ed88310ca6350a5e5c2e9179620c26edc8971f650b9609084e9045a15f403b89bb1a8508b609085f10be617a411689b105ca16c42d684df1bb64f7468d892505bd376e2f485f105ca16b426f91890b6208b4090808f0be6078c6ed8df51f31376e116808f0242078c2f485f105ca16b426f91890b6226c46ed8df58ede093449287c69bb717cc2f8935e9adb1fac63a42e582420b942f48b8789d248540d342e5845a26c42f485f30be204845c382e51a372ecc5d842e5845a26c42f48121170e4f742f8808f18260b941c04bb3a88a412a5c3c5f3024217c45d98f99045a023c0f185e909d22e1c0c481a71ea20f5c8ca806e98271dbc45082511b3d2ece116808f0242078c4d885e90be617c427487dd170e099c6a18c8d0fb63d448ca8d88970f214c42487d30f9e08b42f485f109d23ce43e1872f124a033475085f1019a03dc2c194d70496117a53ac255036a08143e349d784e6003c0e792fd05e508b609085e917ae023c2e8822d0b0e16bca48809313371f7447dcb51163a0fb46ed422d824217a427493530bd217c4047812111f6524411682e51ea20f5c1ef9285232a033402e8999029e4bf432093b70cc526664d0801913ae266c4cc89e70e123602049cb5716ba2d8c384809291f717a4047812109d20d8c4248189034e0f247a883d7232a268400c89d71366266c6098998870304840d3429d9ada4ea2049cb1b16ae2d145ae8d81169d023e2748093011e16942f486711726301493d8105080202144a6408f81261dc432187e9011e0e042d89531026654bc99f829c8703024c99b808f24f60e043b886430fd213a45c9953908020a7632c8690811f024c2748bb30ee2190c99b87e90be217cc532905b14ea1004a1b8659011e42ea099c7710fd2216c93d8643024246242d79517278e230c1a7808681274cdc3f484e91e4604cc31d87db053a024c2d2938d248e15f214ec7e90ece216c4328d1b0d26228414e90c4812748743f4863b09d21f6c0998f23266e04849e392470afa16142d89189012637d4739807507ae4cfc92c8b8711f61a5a923c63b253a26ec33095b91c85487631d81331e461fa409084e90b5e15f40d3929d137543163f488652682431432282eca18b1fa4432835f268208bc20086949a371fa403a9346970f311c5c3806c988f1914323806c82673c8c99b87e9024213a434e863b0d661ae43ed8659026616c42d685af0b4a4f1c9f990c50ef61a0c68d85a5188e1c1ca9e8666988f1cf42d285af253616b42748c4716362d5c5a28b5d098e1e6c4ed89c52a7a56049c886e7248e01b2623c73d0b4a2f5c2d7929b0b5a13a4a9e9581272201b41e3843b188e4cba862c121278e1fa42748865243a431447d8d1b1bea580c93553f3824204cc2d28bd70d6616bc94d8f230b0e196435c863b0d3a4cdc3f488c310b61cf4a9e86670e0e4fcc5ae8b63158e2bd44428b08826719643f484e90c761f6c35c86b30d3a3c8c99b81210afa15fc04995392a1a143442f8865018e147c433873d026601b4227805d0aae4e348958c4302b2199c3838adf27e74cbc4f88de50fba4fb65af8ac91a762c2a099c0170266077423e86668cb319640c550c58fd201d4082835d1a22161400b8645077a43129e3c7e90efa378442d834d11854e3644a8fb29e473c8c359905a9e473c8c82dc7e90c76416c1eb9386a6a708b490ad3ab26913c8e09085f10be648542d79365024217442f492150b0e16bca48863b0ad61fa42f885f3072613a43ed8f2304d601ba791cbd70a9e0f8c9a98b1b168a3c8c5ae535397ae1f746edcb5f168e376c58e5215824217a42749215278e4d4c9c653c782422ec42f885f3109a0d8c9af52158c761df43f485f10be617a409084e90fb6485420093c7286d48562749214a78f023c0498ea0a71b1fa42f885f3010d4d4e6f68d42a66f18ec3f484e929294c3e13990a2a42b0f5c6a14a238fd21914511427589d218ec0c486611ce61f6c8a593c504ea442282dc5e9024218eca9e8664845b04842f481a789d2350a090c1210a9608b4274925c824308b409084e920b6069c3b8930f242a17c49a9933f1e1948563b886430fc649ec9a08381080225343489215045e4cda9a9c1a7261e08b42748bb30ee2190c3f185f10be629941c980870a264ff404794f4a61f08b42748bb30ee2190c3f18fc5219e09d495b8a67049656420d3d05b045a04843f184e926a618ec35a87db261e52641eb93872682344499f92a101261a5c03981a711f54e1e2f885f325414bd65ff885b10ba17cc1af822f25ea0bb29c1c26726660c640fb82f8a6a708b43f184e926a618ec35a90cb07ae1f6c28292850126442409c9271267e1a5a9a9c22d26421f8c274930f0c761ad47398661101a462444885130e7611f49fe534790ca04146888585077a2eaa9a0c77b2b054c863f188991df54c3e11684e90c7639ba97ac6950c8a56f295fc767179d15c60698570a45b46241eb94fa80a70d6c029505b89d2310c116502386b6477a805c26f257d31be0b9922c8467416cb13422d84661f8c2749599046608b444881210fc613a46378c7504ca)) (q (ReplayFast.packedGroup 6 0x3a431e871b27423ce437f86630f8e0b96110821881a30b942d2808f034e0eec0748381009e048427480d105ca013c0d384e90b4a2e4c0908381271a3e643bc8ed885cb04841c083bb011e069c074804f09d20d7c039863d01a216c48c4906b05ca39cc33183d702aa26cc0bf808915bd0346602857d0afe114c06380d100ba41ac17289b286bf0eec273808f02420e041dd81a701d2013c7cc877906be3b621ddc381034e013c090920d219e1eac1dd950f1f3123ee069822c91ab30142be857f08a6031c73e9408919705647ad4381811e069c3ee88cb01d2013c27495b30701232e0d3804f241a433c3d583bb2b691ed631e8e728f571ddc22c8bd9256d139e0d3804f011e13a45c984591ee216b427343bb8b5e1caca41435f89d216bcab583df2abe3dda0d3c04f024217c42f985e9034e0e241af8d1b009e0d7c09081a7071252443b088670bd217c4867834d1826094466687cf14ca448c2138e7c86bf069c2f485f1011e04841dd8bb106be2d740f18c1286bf04841dd8b1b011e2d3c1f6804f17621de42f48b4517ae174427486a1098e327c31e899314ca0d7a1ddc04f034e04842f4808f0be617c41dd876103c643b460991248777013c0d38389024217a45eb85d1011e13a43ee8b5111f6501474085871326350c4b783c91bbd0e2644b8ef2834f17a40278121034e219c9ee85af16d20a720d3c121009e13a40d3863d2839069e02781a7136213a43ee83818c7a4f5a14fd0cf045b339c3f5912483eb1c040fa87c6834f04842f48bd7011e174402781a716362ec45a28b4f16122d741f686a1098e08b420683c91236230c66f8ade845b131c4b789af1195069e09085e917ae174404781a7045a161c4cd422d811e013c2f885f3024217a45eb81a7118608b414f86a50ba213a46a183c90fba50147ed8dde86bf25bc5c3429fab5e337c568422d82ba337c56c41a786c6013c0d385af0bd2048411684530aae394c7f6863d1f6a196407b8ea0845b16bc2ab907e834f212442688510b5e17cc27490cf1c4a3f1412590a30fb64a6437d87290e02160c1748830809f08b40278867011e0e040d3835f09d216942be86712a060e24074829e8713540c2d284e90afa19c41a2909f01a6218487d876d03ba003c02d81d921510d7e11683810b4a013c43381a70ce213a41c4857c834f13a411683810b4a15f402788671f66023c0909361034e0d7c26d84d501d2117c4dd83c51c6e1eac3304381824208b402788671f664f7461a8adf045a013c4338fb302424f7461a8f46809f013c1c088a309d208b42d2857d0ce2023c09083bb03c6540c5e2829f91aa1db4a0a829f2a82543426d87b5018e0d3c02e83230749235645184e90b4a15f471b886111aa26ea5e2c8a3068a0334a138dda8777013c1168381114613a42d2857d0ce20e2604783bb178a4ad4a868479287250544dd920f10b6128c9ab83890c692f1645184e90b4a15f41a2909f10c212bc3c1901f21510e06274822d009e16942be843b271a023c090838116362d5c5a78b630f5a2d7444f93e48f5b1cfc3848c1d14610e06274822d009e16942be938d011e1eb40748381034e136c26a89bb08be3fbc1e2960900b92e663528c568f5b023c116804f271a0d7c1c0c7dd16a22c7458593c30d4a2eec4f88b7c86bf19c406984e90b4a15f444f81a709b6135422f90fb06ae1eb20d3c89f0ce216945ea409382b21cc4334404f978a0484027808f0126069c7768e3a834f023c090804f178a024c0f18b1b169e0fb45eb8b63168a08b458481a715ea0e042d89189124a58240ac86690f9e1f5c1e493ab051e0ab41af895315be42dc5638aa50d5200d4199841110ca25a439e8b9886bf2d3c1f68dfd15be42dc56386a91f81069e0278121011e2f14049822d06be46240d38ade86bf013c090808f178a0d7c0494bc5809e08b404781211f66224c58d8b4f16ba1a845ab8b45098e16bc2748bd707da28c44df892f170f10341e48d428627094c74741a786aa37d2027c7dd009d054e6b7957a809f048404781a7231216bc0a9822d01d2013c5eb85b116a22c741f686a5124a58240ac86410c7e1f5c33489e707924eac6b7828f03fe0ab43fa89f112de2eec2068c57097234e2027cbd70fba2d445af8b472c1a1a7c3838bc502b2013a0a9c121034e16bc2d69189045a023c0a9834506262e1c9db8267214e0bcc28581f719ee1b6c3344b87868a078c450825710c2217c3b687d309be4f3c3e64153834e16b48c48121170e142c13390e9214e4ccc146835502a60b2a5c3c121045a023c5c381e32a8a54f43344df58fd609b490c90590ede1db40698ce6970f04840d391890b5e16b4116808f09d2230c5c3835504ce43a45b68f23264a1f3c6fa4f2397ae39cc34e87f513e22eec9fc4df593161f6c4958c90970f08b404784e910c2217c2b487cf0fa643a417981c50392555c3c141a7834e0e060908b86834f023c09081a706bf078c274822d0afe03341af83809bb7217c4ccc7cf1c850d7e274939529162494172c641029e198a0d3c2e509d208b42bf857d011e04840d38ddb06be48541c0435f868a2ee406680d321f62664139800f089647320d3c2e509d208b42be8121034e230c6fa8381282a50e43d8820906bd37d604781a702420b94274822d0afa15fc5dc80cd01a643ec4cc800f095e) (q (ReplayFast.packedGroup 6 0x13c9d692a881a317c402780d10ede04cc03d87e32b82226435d822f044a0e4e64486951b3e107465a43698fd6546a099c04f01a241e495440d1826603420a9c89115c104ce027807b0efa1f8c18a85f30be21ad431d81331e1a0bb49c3933f23be13bc8c786611ce622445e995b92c722dea068c153009e0e4c221835701a217cc1b488492b864aa21b4c2670fb60da48bc439382a60e4c2118b4d0d4e2b141dd8adc88471a7c3568ac115b20eee3f595f48727013c975804f274e1f7c1c9436981aa0da463088c323910e4e0a9804f16d62bf459283930d024aa43d78ad310a22124914439393e22eec5d1815b15a61fac13284e68703310c56f4153849a054c56f424d8efa1fa42f985f1009e1f7c0998393263a07d66218ad282a71fa41328052826718ec6d386b702ee256c98e83fb24ed04869bb8b2881af2ebc2b68bc081a31f642bb8bc92639024e5948b0f210a2c92027c04f01ae024c2f4889f1b41024e06b89b1024213a404987610266219c0a988fb01a1054e06b80930ec204cc43389b102424f7402793152a0609441a68ccd08461f3c53284270ce104ce1c0918901ae024c3b085b11cfa3d94a59804f262a13a4099806d28120eea099c04f01ae024c3b0812102a60e048c485b11cfa07d4099824c83eb134c22c81f4870313a4049838101ae1d8446a813317260484126cf9913624d7a099c04f01ae024c98a81330b6218f433841338702035c04987612ace540c8678073009e4c5409084e9180a15fc95a950d0a1e093406580ed00de3a94134935702660a422b5c07300ee1fa493d864305d9108e06b88a1009e4c543b084e904a20d3449587cb0b6243e485d84230a1d0e062f985f10242035c4d893650126035c2b580930242013c06b8153262a1d841c0892b12f30f747f7438189d2013c090809301ae054c98a876110923a941c083cf00de09ac051850f281a093673e805d049a3b721c0c4e91d4a433c02785130dd6297c9fe8979070115ae8c4856b1dd124ae73e805d049a1f12338ce7d283d024e06b89b1012619c409093dd10ce30d442948fb8be617c406b89b10242346a338c0930ce2035c4d8812127ba43b4429cf4715bd19c62f985f101ae26c409093dd10a61dbc13acbb31c75024e02783dd012646242d88121009e035c0a989250ce1024e02783dd09d2013c049857f0afa048406b81530dd63fbc495876f0eda23ec72186410c7e09d4a5b492b89d2013c7f780930afa048406b8153125654e44cc88649257013c7f786eb09d2024c2bf857d0242035c0a9826701a6390c49588630c8218fc6c483c123fa57fca5b47ab82e64692104c9b30b09024e02783dd0125054e35e81e28127024c06b804f0d9209ac37580a323122f143384093809e0f742f985f101ae013c0908fef02a6092c035800f006247f410481e308661364049805c8ce3056433442098ece1af434a41539fde035c0278d89124a374a0a7c7eb06b605d413782aa81af035c804804e81af013c1ee80d68267052416540d782a6082406b91890266053c05187ab0ce12f16025915c8f5713a4a52414f82a6082406b81332312053c338c0e90f690b9e3f58fcc81af08240a984e9172630142be857f08a63fbc375805d01ae23eca86806d029a3d6a06bc073219e035a104c15304120b9c2b591890b6218f4a98906b1eb61de476442e78412054c2748fef21764ff422988cb00b90a7e36891f2841317cc2f8829f02a7013c09084e902a6219c1b19491253616942a3857d0c5e13444dd921282a7013c27481530b4a17a42a386710afa08244dd807509a2511c317420982a6484c0274153809e0f7410482e7178a3fbc02784e90f5603a40a987cf1c8639cc8c4857c82a703a47f784e92b0230748c485ad02b239cc334863f0096054a60ec4e90afe15a4a8647ab8fd21eac35b863b2b0206a45379108978b082417384e90b5e15fcab58bc50ad21f3c92d4bc58b5e1bacab58c4724b5275e35b863b1ce526ce25583bd1a2115a6aaa810510c909d602c844f00da035a104c2e7264a09d4104814f809e0f7413391890b5a056418c89b3099e053c99989d70022141ca3f420985ce013c1ee8fef0ad2082413a932504ce13a42be857f2176034c5e2805b0632133c0a7951c978b1a6423e8bc5182705448a04bc5a78a27da2b4c5af188a2512267c35729a90fe680f90d6841309d402783dd024213a43f5820904da0d543ed84cf0f0615a46c4414f80ee013c1ee84e912560fe4739814f039209cc36892c684eb013c1ee87e90d6e09d24d9c35901a64162173c12109d217441738b5716ba2d1453489b30b0e46242d685af02b22d8c384941d22f24e446b78b0905fa2e1e08a8f97103d26ce02783dd024213a437591792839266e64c8ade85cf13a417385af0ada4fbc3eb950121e9246e210854e85cf013c1ee84e90dd60b9c87a93ee90c718ec46642e7809e0f7437585f30be20d8c92d885110921f5c320863f05cd1eae3f486b7248d139e1ad82aa88e30aac56f446b84ce218a1ddc26b2a010e061de8eb886bf11c4235860282df0d6c0b741a987f60f1a0d3c0370865023e56b8dd7159d013e027808e81a306a442d87cf225d013e02780d10ec20eec1c081a7024213a42d286711a5e227c5c98c0511aa216c7cc87cf0e363a4a047c04f01a21d8404781a70776) (ReplayFast.packedGroup 6 0x412c00c888f2b8a02c2126c7eb0be62ff2104c76f06d101a600d8867009e035c03d8bff00d24b94894912480d3006c433804f01ae01ec5ff87e300d2082435d90df257e1d9c97a85f31ace21740428225196a107434a4209abe6006a0a3c51f1dee3c7a06bd3ad003641e414e40d1911a2b3a034c0d100d217c42f980d70459034602783150036219c89b829c810f3e6491a904a8037013c068824d003601ec0a387711e1a0b9c043820885cf013c03d83fd0df1051e027801b00f61f8c35a80d1257e18ec126868d04120b9c88d877b028e252c1ae8a1714990826027820926d52126028881e828f18ec35a87e30116051c340468d81a2006c027807b257e1a3437cc04f00f618ec35a87e3144649c44248bdd05ce53fa346c04f003601ec31d86b50fc60934346894b09de13c437c494b809e006c03d87e304121ad4923863b01a215f42c28cf32c72031caca805c90931f8c027831500f62ffc44e93408d1b004495046838d8623b224acde527d90ef61de84008413013c00d807b01a22244674949f192e1dc410481050d6a18ec7bf8495212e012c4a542098412013c00d807b01a2224464b88488413013c00d807b01a233a43b88891192e527c3f1868d028e1a0c082880b041213bc200841913ae2ebc84b47fd81a63442211c7310f8d054e31d86b30d21006e12680d1009e054c00d8423088649ec3b886430ffa4aa2211c04f08464aa24c5c8a12695215609b817c8847054c211863d0e463a6a211c15301a2006c126842310aa021e3f5927b0ee2190c1ae808690ab18f467647fd8e4654dc32c95c88037054c12680d10ffa21543f5835500365904116485582a603444d9898b0f9e1f4442a8a5f08b24ed4382498b8ffa054c0688a5f0eee11644c58bd9264e44bc2c287d701aa54d252fc9b306b2297a4d9c15313661f3c3e887d314ca1ddc74d8b9300964a449414a658ffa03440a9964114bf093489249b38ffa03440a99641049a4e7a3fec153049a03443fe89b306aa09b400d8e7b253208b45d7845301a616023fec1530ffa1ddc12693f501a226cc126885f224a5424069909b00da13c492194dd29f11ff606881530ffa26ce3e887d3175a490c4258e7a8ffb03443fe8153049a216c892845917b24c9c99592431042073438049b196be23ee34f8676830b04bc0c245b58fd60d7492b800d25290d163f58c970b6a217a0a9c15305ef013c9544153a75a054a034c897068a0c5c42f882b0fa64f3c5d7806882a7054c027824d11f61fac17b89b10885054e47d8153009e034412687df0fd62ca44ca8bbd0b6b0d74ad341538fbe013c5b582f711f626cc53280d1049a03a40a98b7f0fd62c9c57e87af0b6a21941998a5f055a0ac455d951302ae2a64ad54a5f8f5e1cfc0278a370d3e1e2c3fa89f113ea37945dd88dd0486024c54c8abb048a2a34943882581ca3f722dac7af04ca013c52f8baf0b6a16cc4128159176a0a4404693d282a71e2c3f5878310ca0d740a94a9982ae56eca194a65809e4aea52fc4af153215f24d9c04f049a23ec3f589b186aa0c748b48c61019a03544e79367026e26660fb81d88487090c386879c918b1c3446247fd81a60d6443287d10ffa16cc2bf42f7849a03443f482f7112e2f8c42f8c972a49256e7ee87a2927b1d1478042f791f618ec17382f7049a013c62184ef127a4c9c9dc493d84ca18ec027817902a205046ca81da925705cc93448fb88462b7a267c7a30f421a7435787070cc22c6c33183db02b2133a46ac70d04821e7217bc0d1049a0bdc90c835504da1dec11680d3142e364a17bc0d119ae1fa4126804f05ee0ccc1ac95c30c76213c04391d911aa2b7c56e8acf15ae446455948d58d7245422b8d10f06f9108e02793ae87f303ac14642f785ee1f643f480d110ca09341fc80d305ea0c842b843f98ef608b217bc7e901a221943bd885f049a013c0c4863b0846034c1cf857f0b0a0fe41db8821104a199c0fb82f68847054c7cc424d809e093403d877d01a2378411787e300e60c5421180770efa378411787e30495133e5d792e883c7335c0f143f9975e4f121ddcbdf02aa0172126c04f049a4aa20f1c76f03c62352126c4cf0776013c12680d107f117662ec8b1a87f3099c18e83f891ab224c46a90b1044a1f14b148360899f013caec804f01a201cc03b8ad30fd62dbcab343f987f2133c5d748d58ede224c4304423802a1914211869a87770eec0688de106b61f7c56f442389de0ef467c43bb81a2108c6f0424b8c764782068c04f0be217cc068824b001a003c01883bb00f621263f186818d6a18ec4ad4577980e3e6a1ddc0d10be617c45d8804f02a71f7cad3413385fa4992068c0d10266054c027807b0fc6190c3bc868082a7054c3f083ba82a70344099804f00f615dc0a98d0087770344099804f00f61f8c321877907761a060bd8c208ce3190c361893c8aef013c03d86430fc61de42f985f1045e08ac176894d0e0a1b046934133809e04cc954424d8fbe110a099c0d1219e013c09984430fbe0932273c7231eee1964333424d81a218f40278ad319be3f3c3bc87232ab104ce02792a9049a03443f487790be22b7c66f817b217e3f3c0994427a8061302211c35b0777013c56941338e46369ca50840081a3013c068813300f622744be41338266034206bc897069a0c5c06b882c8267))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x422c0a940fd8c761aec3f2910904d6574cb0488b114de03f4492805d0cc20f6c23f85c51a361da43b5840104ed17163f2958e81fb22c445286bb0c761f948848a6f04d61f6c2788bff11323bac04888672ba6300407e81530d2e33ec697873d0ed605f415d8fa9189e3bbc146833305fa4e244208a13142a338c46e860702461f8408a8afc82472b24585946515ed03f645888a50d7618ec3f2910914de09ac3ed84f1012a02446008bc91a721a3c07e828f05764daa07ec5c50c761f9409180fd0506432c2a8808b02f64daa5e4c3e31162229435d863b0fca4424537826b0fb613c444c8eeb10ce574c0398eef1a8205f4627833317924e226a0c8a517f64daa69cc69324e21dac0064d2f8fca054c3b486809a4f0c0c40f4d1d84d6030c9b64a7d8ebe18ec35d8661282a1dac6d187e5076a1a5c0be8a7d016533ee3f281530ed218ec35d869719163d2c68e8ad7057641240bc8cfb0f521984a0a8a7d168e313c69387e11645349e27d85091ead29f653e83d10aa134763f2880b116202cc56b4d1b8d261f1c20b817c9a231b545f7496596ce32fc41d495f92be25944638049093a07aa67bc73d10c91346268862e904f09cc4134cf3a82e0172676c969033a29aa673c5492415335e4d38c8982b20172623c72d1ba530761f18f0c980f0f9c1f58b8c8223163c0884c03a27a2caa5ffc59116762d1c2c48b2c97fb229c18fc82b10520c7c7104be38fca1b0c4064bd99a76360c7164a3986ee0de411c8a3897a328346368fd515be0ccc6128b0897933814507883e978318ec62e8b8506922f425dac3fb07a210ca5d9c05d188a38d25d8c7d70fb20f1a2fccb2d167616244bd45f78bee006c2fc4bad8912171a5c9cb5d169e2e8c5ab424f8036026a0b8c171049e06ca5b7c239066a366252fc63b0d6e19824d3c0a514be152c1ee8c0314e205444d34a5f9f3a2e4c52f8aa515c5269e27584ed134d2a9605282bb01664d44146865d01f6145252fcb93175a2c3405280590a3e15245a4811516de2b8c13082bb15960a3452f82af20c243a459e8eeb16ce2be42c68607136a237464d8aa496df015c02c8867296a4184711882c94bf2e4c5d88fef0cb215245a48bad1f3a0294147880d0cbe22fc5b78a5e9763029402c836320c2201c1464bad858a3b6c5c9c26515c52dfe1628eda96f71b342a5910a94bf2dec5a9805714be29943eb87d5014a49d41468657243d2dee28c854b07ba1f545384b6f963e150436380a50c762dbc330866307ae054490b89a709da2b8c15d828d01da025a5b7c7e514422c3408a85fd0d8e0294383872d16ce52d45b7865f1fde2cf4775858d0c0e2b8c4d582bb04ca30ec14682fd103d2dbe02c8cab07ae485c8aa8a6585762b8a52fcb1f07da14a43308da30cc60f241ef83d71596054402e9217134e1aa405284ed006a10444b4819d14d6503459e4a57914a001a4e7c5fd1dd6420a4d9c327115220aa4d0c8a7105620a42de906093230b04571494b84ce0a348ad80a5040a017209cc1390fa61f643eb92710d261dd43788fbd001d23de426954690a718f4835866702b205447c7847b00b91f06902904301ee31123bed54b24791be6970932c83432b7c0d093ae8bd32dac3fa41a195c206842d784e9064e17a441887cf0c7e1954ac08d6f11ad17a62d784e9064e496c41883df07ae3d44942865f188a4e4446b8fbd019a09a4973435f86be400a0d0cadf15c209343ef8ad30b5213a41b181a10c32494c329894522ed093600d88c10f5d077e63d8b7c8343006c27483630b5e230430c925322ee0f7c9428659019a3a82027cae3003709340ef87e3003617a444d885b009e01ec5ff8393062a1f040d095150fc20d12126c1df0fc6006c2f4889b009e01ec5ff92e519721a020d0c04f03be01ec00d889b17fe17a41c992bf062a40143e081a10fc641cc126804f1d4e077a126cc170c76491c84b854d0b0a169c94584ef07c239ca0efc24d03be013c4c892a88d1b056433145f38fd235022f8c01111ed15de035857686c31de4ab342f7848a38aa173c7eb06aa217a116c011001a003c4d041e3856a2ada0efc24d05ee006c2f481e303be38a4ab441df86c2077c116801b0bd20b9c42f85a9299e12bc8eb82e31a39078e1b0801b0b52077c2f48bff03c6003468e90ff0b022f0c5044361803617a4173885f0b52041497f8bc32725078e5ff82e7251a077e00d85e9049a0d8456f81e3003617a4126836103be22042f89503159d17c600d85e9049a078c0ef887d06c22b720efc01b0bd209341c981df06c217c42f9876f299e2b822f9c01b0bd255a45af45f183be006c2f4824d06c20e4c3c5956915c1077e0f1801b0bd209341b0835710be2184173876f03bd0d863f5835b10bd078e02792b9003617a4126836103c62b8403b95152acd0e4e3f4877d10b5078e00d85e9299e078c3be956886c3093400d85e906ae217c3f58ae105cf1f4400d85e90b520d8213ac63b24ed0936027801b112a4aa206bc7eb139d01a63e795f88037006c433804f00d2035c03d8bff049a09d42f992e5257e42ba13ac00d0022003c8258a57293a3232126c86712fa477c3be822f044a42bc35d839281af01a400d886725364f7406b87eb049a08246c6827481af006c42980698036219c0278069049a035c03d8bff2046295c0068011001e) (ReplayFast.packedGroup 6 0x41725e3c5771f36379c7cc8011001e01ac00682b1178e02c254ac73f25f5021e0078011001a379c7cc90e3191a021c2bb8f9b1bce3e6435381ab1eae02c415887f513d20674008800f001a00bcad790a300362a5403589f70fd60aac1998f71112a29ac8254f718aee3e6c6f38f990d4e06ac05882b10fea27d446e89f11bca30341168f650e6617c27b2c6a724ca1cfc6bb8d3a9eaf0044006800f2146225c4fb834b22b12f1e1568bc713ed021e0438f4791ae02c2043c36b0162379c7cc8011001e003444080871116279c4d285f08aef3d1c9228187224a1fac2bb4f4b8e5255427a3cde71f324d7c46b88350022003c00689f7057258c418e959a9e8722244774f2d9bce3e640078011001a00c4035869d0d3e057431d87e90d2d3c8e7108832991b3c0464648d78022003c0068f0111ae279a780cde7252530f66a7892712451a06007800d002200c43f28680978f0d2c1504b698cc219a43e7880d050620aa2e0c5b916d106ae0d585312b5d06ae0d585c10a3e003c008800d006200945e38c3d100a0f7421a4c3d987a06ac60785c09bcf587c8924c3d83562dec2e04bc78b8206ac3e0cb7b194106ae0078011001a06aa326c4d7178d17062998f988357149c4ff41638e5a345a017c3dd006201b4038806f004a00bc80485470b722a5421a84310a2a1a7435b86c90da21b3425c87c1144a057400c8f9b1f32491405893c9048a17843a38de722c900be1ee803100da01c40378025209600bc3648c470e5a10d421986690c76152c26c8c3d02ba3e6405892e90b0e16bc7118a9502aa174c7cd86a70f0100be038806f00da412c1ee8031004a00640b1863b0c7a00bc2c385af1c46170454a873909c651fc2e984330a3e152c34e86d11f323e6c4448781056a02c43fa832913d220ac4838897291a4912017c1630c761f543e783dd214600c403880250a2600bc27184330c9a4ba2017c06d00e201bc012802f0e6e20c446b910105120a1489281ab22c1058e038806d00de0f7400c904b2146058c791805900b61cdc5d98fa10cce1b44366815d049e3e6c7cc8a9511ae251444485d301620ac47808a0f289620c44fb82830fd64582791c16300e201b403783dd0032412c018802d004a2524271947f0866147c2a5869d0d6e1b447cc815d049e3e6c44482b5152a11743fa89f113d22eec0ce927f18120fcc7788ba3045a1c8c333960f2155058e038806d00de0f7400c904b005a25242c385af1c46170454a81e11ce6275ca3f85d30d3a1b44366815d0a3e3e6c7cc82b511123c043fa89ad13e227a4088860317760674262927f1fba23841f981629e13151c2dc8f889e0331ec3ef89ff094201b4038806f0a5629ac3fa87dd2b5e1a7c4f38c470be13bb60088e87001a003c4fb863d152a00c40358a1f10760ccc39e82a1217e05743a385f10e361bf4881845d0cce016406c828305e93ba602b81cd20a906160c281b49dbb1fac42d885d0bda53a276cc5d128093b4e23f84850c6939462db8e509d931f7c5b9872d26e13ad6597859b16cd3ab613291209acf367c6b392409d4f0cccaf24ea58fca18ec7868ea19f4e1a5a74dc1570cbe4f6a749c7d30f9e0b0c8904e7b8fa61f4405291309cc31214148938f0a16171a71dc7d31cc138de8bf80751dca18be317863701ea047a71ac7e50a9a1b3426e88b126264b3403b82c5229e490425984369c5b1f9c0594ce18fce3382712c8b50a9a575a702c04b01f619243338485076e37d6756805c9bc313ac1eb85130096199a6efca9300362aba6edc5db0ba62b8c00d8ad48227044c071837e9baf3cb45094ced99da385a6e2c2450d42131c01a81150c1a26b44d780411bfa37946a784130ce643626d0c7470d4236226cac5e11b8d363632c8db89b133d0c62b4d858a92409a6b3c4df00b6096a533c83f10763ad456d83330e7a099c3218ee118c629bc5334d4196ce175c59d4d39aae22c12697c1792025346e4d489071b0933ee2748bd299af3b4c5b34cb58faa13bc52681791e211ece34887b3086d2f266fe8f5895632b4c08a8ae315aa21ec55885891b4929f67ed841090832b3c8b88ae08b8b0be4179810521a109de200922300ee09da1e5cae510de2bda091c5e1108903f635d87e50246054c07e81511eaa1cb43d4880b0c7619948ab82bb26d613ecac04123879622c409143cb8c761aec07e81510cca09a4ae987e50796005c600880b0832488c20082778ed24902091c0fd02a23d54397872d0e0e1aec8ab82bb0c762f7c13487e51802219c44c8807271e18ecae9936b014a269c2878291266613a47f182fd1d6a283450a8c3b11ba2b5c0919279103d03f631d86bb0fca03f400a82771162171442080b314fa446c2a84a7d84ee22c407e87a914f9210613b88a526d6171613b88b11132219c07e863b0d7658243f28c0115220f5c275805d0cc229c40528fef134e1ea428f88070a263bac786804b07c6252c146826511b23ad213bc0fd0c761aec3f28c01209223b440582770a3e0f8c1da83fb07fe32ac330872d124a1cbc2e285491fde3ce420b92410e7a1d9ca5a8cd71dd637122e2c0fd0fca1aec476904904ee18ec1da86610e5a4daa07ec63b0d761f94884826b2ba603f4824880b04ee21042a584191e121712420d2230802105c0be92708b8b1aec07e9322882f105c65a42778c76)) (q (ReplayFast.packedGroup 6 0x2ec64ef87a08eeb1dcc3ba800c923b0c9c1618bb104d624723c2c69324e21e125d8c32725122ec403890ef18d533e627884ef00d92ec635c8e93176133ce56a858915ad2ec639188af115a225c433929700e20b0c3838bb10c7644825d8cdc102ae1f5c133826504d633cc5d883d1267e4e125d8c7d90fae01d494e8e7507fe33e43488bb11dd62b7c39e83d1007206d411b8ae31d6228446f287df15ba04843d04cf38fae09a4135947c80e301c467984871b813cb64548c3280df1d045ae406d80da01ba679c2c31db6483c67940718d721f4c13582690fae44241eb8dc080df01c4037800c8de31bc43484eed88ee1bf2768c0c70b0506ce0528512830b1b548b68039030a06ca748c76b0ed2003270ec89d06e525f6451897c9bd7151c7c44d6f921a36ba6afd01720a13546396866c99b704bc0be4c8d8bc2236450f4bc7800e194c2604bbf961a006c57f47ab86b60d743d5800c94cf14943824a65a31253ea10ec83b043a20fa4ffc52b0c0d27de367936893cf1f8c895889b199a25de00685ed19b525762f0933a863f0c7c62285bf064220b24a5c5e1259125263578c4b12de353c748841090730b1445a88128ff717845cd8a668f1b1b343e083dd16f6303c8a784390c4e3f4428a87d51c391d763c6878f06fd1bae1ae800c8be356945944233a6b6217425a885e845b121c286408780ee0d9a017c02f0cd602c40438015002600c445288911152229c133831d25a608b401b85f129ae1e4413a8fb50e4618f43758c2719ea4cc43fc82328dd7004c969817f002a02441468bfb100a201c119c3670cc201d41198cb68be302c41168031114e3bbc448802f0cd63bac18e826725a600dc04388670192023404a8c45051a251415d8805100e1fec2e38481090a10e46138ae3281615de79f8a0e84eb099c18e82f9174e015c02d81fb0b8e2512053c2bb051900be01880871152099c18e822d014e2c0c31d92e3012200ba116c0870062099c18e84ed014635bc1468159100e388c28740a7863a099c01888a71122021c0588eeb045a004c452886704ea0a2c146815901d602443c88ba70666309c3f380a684eb0c741338031114e224404380b11dd608b496980150026229443382bb100a1fec56c80a71d4a0ccc13a809518c108b65a9863b25c60244532828c8163021c00a80130062224445482eb09d202c45dc91950dd635447a840a79dde2b5c56a8a1f1426285467188dd014e2ca459281f7a1a606ae56992371575029e2c48d5e810f00c4133831d014e0a344038086814f029c4a287390e460c7413381ab062a00c40758ba7002e42d43fd84f3177d021e18e826725a600dc05389450e4606ac18a87070062229444888a9114e219c14690e1057620143fd81510cbe195404387db077e3bac75284352c3a4f6496041ab814e2514018831d188a1cdc052894b21c2201c32f851482bb2d845ad8b531b022c7a073c50d0a1e121c34c40a7806222444538267063a208405891ad014e388c0fb828b1cc2201433440a7a06e04c40fb8087014e03e4146863f100a1fec8c38660814f021c053805d051a1214402957e816316bc175408780e201bc0368de680d707648b4402f805e0a32018c267063a20ac41685a3188a1ce4077938f02a22e9a017c2bb159d00b678883bf0d2d009644882c513660c9c8de8a25004a0e8ca4f80f51da100961a7834d21ee0ea4100825c8033039c7fb8f58802304542a0860c801b003400780110062379c7cc85771f3600940ae802d248a2f1c3f4806b00323cb431d943724a21cf435b95af1e02279c46b80b1111600bc4f88de51a76436c383904b208622542dc8e210b7a20ac1f08f7280d700b4922800f00220034018802502ba1fa43b38152805b379c7cc802d10ea3d1a016cde71f324d7c7a38835004a05742bb8f9b1bce3e640078011001a00c4035836b056200bc4f48907005a06ac3218723010e1cf485f94370dfe0d9c3e98a1f12ba139c7a592990431021e012815d1bce3e642bb8f9b056200bc4f489070022003c035800d010d06ae006806b001e0044012815d1bce3e642bb8f9b056200bc4f48907006208b4043873d0e821a5435985f0805b0cdc016402f8aee3e6c6f38f9903560044007800d1b5e56bc3ef802f13fd021e668883d005b25dc19989f71d0e1fb415540259bce3e64008800d001e009446b80b1010e49144a485771f360ac435381ab10ea1fd44f88bbb0eba3ff40268339005a20e42f28b8c90731d746f38f990aee3e6c46b80b105621a9c0d58087248a21d46f587f48ebb0044006800f004a235c0588087248a0cdc4bb8de71f3215dc7cd82b10d4e06ac43a87f513d2241c3a88839045a3bb40358011001a003c4fb80250666235c0588087248a0cdc4bb8e8705561f3c3a8822d0e7a1d1c2f88721251e01649bc4025802200340078de71f3215dc7cd88d701620ac435381ab010e491443a87f513d2241c3358031004a247c63685f12096287c4ae809b0eba0fb4646475d8cd6021c6f3800d001e00447cc85771f36235c05882b10d4e06ac92288750fea27a4483891f18da287c4ae809b209617c401880250eba3236ad78c8d21c51d7604392451bce3e642bb8f9b11ae02c415886a7035621d43fa89e9120e20f43ae8c730022003c006802d123e31b44f8896f1eaf00d44ba4c8d8a8e) (ReplayFast.packedGroup 6 0x1ec5908b2505ca2c9c4528899116622c45ff8b2f15fa2c8c2eb8dcb1c9926ce3e787d32ba50b964d9863d21f2438c8028b0f136638145ec90e915d2483c31e8abb05ca1ad407e8bdd26d60aec7cf814318b6006c26087710d221a4c703920898b72ca457e8b2d18b62cba5eec6b504ca09f41348cab17ba0ed475242e5a10240145878abb164a1aa403d90e31c0a18f49b582bb05ca130486acdc322c10b9603d8b21164a40145878e0513662f649078afd21d22ba45968b2f10de0cdc86b88f326ea1cf4591871b2bd61b1c45882e51e2d401687189b31c0a18f45ec920f21d22ba487c8abb0d9a2bf417e8b2d200a2c8c86a880d1dde43fc07e889900f62cbc7759310a1ff2bf45918115165a50fc66988bf12ae006c6718b2117fe25ea87cd4e521ef055c9008ad297b343dc5ec90058d9a153474fce2d15a539563f1889b10152f6684090e31c0a4b4c55d90f721fe2ca45878b2d17b20c545908e55165e21ac87c81430a62365459286b522361abc057892326d6241c15d8a1f051a0cccb0b4e55a5a643dc80290f902a245345694bd99c0a4b4c87b863d15d22f64597801b200a226c3ed936b057641248be828d0cb605640488e9f09e52f6687b90ff16522c3c70292d315761abc4d98e5502862f6488483e09cab2cb44358e550d6a316c88dcafd222322d46194c5b90d61abc157824506060cdc62d80ae9cab1abc03d8b2516421d1c86b4bd99c0a2cb443592d3157618f414586670cca0aec16287070d6a2bf472a8bd8a21318f48c350ff8d8e22c4af150f78c7a26cc87b815902a243fc38d95eb2216442488d83e0a21326cc87b815900ba18f40a890ff0e3657ac88583d1222143fe84090f702ae44244d990f702b201740ab90d5051a027c89190ff0aa2432a87fd0ff1575448e0a8806d02ae00dc4d984a91f8a2b4a254cbb507f6138c2548f0ca2370ee48718c26a22301b404f90d50519442e133826b1f1e0edc036510995761b3435a90ff80f62c945908b0f165233b459150f9a1aa0a2a78bc63d0e363c5a70dc6cf1c363a8c3328429007143de86a9081051541c61d183a9044a0972702c9b320e2381287ac6c12bc542061328ad29c0b18f439185a3105203ec02e82031c0a3f9a838c8671122229445488a7165e2ca457e907121021cf43a38b250c861f94360869107c62c8c2ed802f15d23bbc46c8fd4a1031c8c4548afd11222cbc433802f15d233445068937210107de5978afd15d20cdc0fb508193664ba42c3802f20e218f43668f772b6642ac590843b20b61582838d08120e1438686d90879b063342840c6b5005e53b2838c8a5161e2ca44488b2f10ce01ec5928b211f531d1c6b1c6a121ad279e58786a910ce229445488a720b62ca40908afd048a1d1ca4d49b393ce1ca44d089b3005e41c47d48b2500b2358c448800710a620a26b1cb0f16462bf45748b2f1ac60cdc47950718c7a279c02c805b14893a7e00b83c31f1d29163668bb293cf1c9431e89e707b61b3433049e78c7a1c945968fa900f62c845928b0f21c6291474f86670d8e11e41ea8b2913ce2c8c5ff952b20e22cbc3a385d7210141c6592863d29ca2aeca1786fd0eee00344fe8b0f1e3a35d415682c51b8a2bf24f3cfa90c7a1c94a7290e3148a3a7c3638b290cce11fc2428479161e01648708b2f1136279ca1786fd20a241c43bb908721db17bc00650e1964a2aec3548b2d00f62c843a390e0a1c71f9c56950e190d6435a86fc5d70ac2452441d50d798ae35648824a4582a21c9431e8fa929ca29145fd8ad29f53190c3f287250d6a5394330866307b611e41ea8df3215650bc3b9800d1e223ea466d50d585762b4a028c05106fd434632b85129afb35f485048098a962022867c811101e1b4c45f401f803e02e2172c7c30f8a135488182e50e0140fe00b801329fe1a1433147658ec61d940064d7f9afe28945a44d7f864e4f3459e85d30bfa13d445485a3219e2c7c6bf8c41159640fc5a986a926e63e545714d7f963e168c3f2882b16a61cb46bf50cf91521b3478c50c582020aaa043c075010d3bee3f28efaa16f099c17c50b190b6217469a81090019428e28e85d315a9427e1a890d4a12f1e2c2fe8b0d26de436a6eccae305763762845cacb005e2be427a8ae3057641e46eccdd91885421603a807706c941e65868245022a14e43c585fd26de2cf47758607135626d449b88dd0ac6296c16790d2803309143578b9f0e0e00624e7c07b139e41ce2c48b3c9e433c84535505da0ba45ac571505d8db22a645714b8f971e484282dc8a711222c8c2eb8b2ea0970be4179810506cd40de3a39104a04f1f9cb0d5017935a128453549df8f36277c3014011911e131c00850138b6201ea801c0ef00b93f6e2a48f4b0a1e3e1c7e7c0a100d92ee66028bb900d925964b28b509f8b0aec8ab81571f671f9c8f54fa7a2ae09948b08f9f8c7632ac331848722a930ae2778c2a9f370754a6c4f99916e544246bc34f069a235a6c8c89f0fa236427cbc38324710a7e27684eb00da1f541ee829e9eff191c0bb8ecb0d253dce29994be9ee3068c2998f7109da13ac036853102a22c6c35b8f9e9ee314cc0d1851f24ba52fa7a5cfa5244d3d1e331866102b23cfe1ef805c9d2702942dd850e8c4f20ac31388309aeb1f648884c6b8c8601dc3b98d748de3190c23e8e070de1))) (q (q (ReplayFast.packedGroup 6 0x285463d8de511ba16fc0d5837d91121ab41588245151a1fd4300837c8b4700c43918ed50b46001c07d88528b7f1ebc39e85cf0e461bf476a85a308f63c9a05bc1f71652001431d9371016e1ae455d85bf05fa0c74193832d065e2ba457e8e21188a222c8218b2f066e49944a8894f126a241c16a8cd1036e1cf482a85ce8b7f001405b86b915761adc0fb863b26e2289457e8a1b112a2cbc39a88311c4216fc0ac8667196e00549b38ad2943720ac41687391c4102de05b81aa940b00149b8863b143a279e39b90f6910b027c03640b7800a4dc431d87b31c4202dc5128afc8f671ce434640b783ee00149b880b70e6e418439a8cdd165d1cd600293710e462c9c3838b2911161ab42e78d3b13b627644e289070dd2334441e81b729d62ba205bc1f716520914002888b05621ab431d93710cc2198c821894502862cbc5748337068a3ed459390cd141e28540208c7b11ba065c3fa80b706f90d1619b8b29000a222c9b882fd20c2499423c8951129e24d448382d519a206dc39e87010b9d07de002863b26e21acc3968d512c1207dc4558e2110660c9c8308cc32c5d07de0fb87ed15a507de0028b2303ee2bf444693710c76354455d86b30e5a198c0a18661068a2c3c39a869702b6066239ac00526e2354455d8b23111a2c3c158853b1b5e27c44b786b107920f8c7e04345800a2c8c0fb8afd111a1fc431d86b326e21cb46a88f75207a2c8468c8b2f0bae068c01b8115068a0b9425089ad141e181c6148587128a2ba21a2c5530f6620aa172c3e324fd07de002863b0d664dc43968661115a1cd41938833090a171c049c0f9185a2b4a002cb2b0126001407e8b28800b024c3c5800503ee2cbc1728867261a2b4c811834507f317b487642e5910a07dc5978b2b05ca226caf142e596560b945748267012618ecae981f7165e2214002878b2bc600bc1338eef21fe2b4c17e82bb07f23262172cb23110a07dc597801b1642001457e809316560b94593811513ce2c3c87a8891165a2ffc3848d27140a338c777897a93cf10242a88e9e910b024c35a8b2a83ef024c59586b503ed1e5635790da83ef22143ca8a1511ba00145958835012600bcaf188a703ee2c8a442c795142237940028afd10f22cac1728b270e821e2c04987e5165a1c2431d86b5110a2b4c15d8ead23f22aec58786af1a75221641a88bf2bc51e560028afd10f22cac1728b270e8233446988ae9062a3a22002cb2b01260b945938795165e1ad4002877f164622d4ae54005941a271450784a11656024c35a82e5164e1e5459787410fca19ac51b82c51866432c03c88b50a3e2cb459185510e12176c20486e90dce14749b58b79000a06fc57447998efe360c704479581262cac1bdc89d2305024e595879501260dec5978ad30d9a38721bdc2e5164a3814593837b15762ca43cc8b2310ee1a8c03d8b210bae35ac0318ad281272cac592837b1c0a2ca41728abb0d462c9c0498b2b164a01ec59087950f322c8c58789bf11ea29aa3cccb2506f62aec7028b290d460b942f8807b16422c9c3cc8b2f110a36d4587902f164a147c4f389bf11ea3492442c8b5165a0b1443592cd21ae2c3a3ccca2514364daa3cacad316560dec55d8e0516522bf41228b250d460b942f8807b164e1e643ca930d1c8a2cb45ff82bb0e12510c44289dd15d2355c5c1815b174539165958afd0f3222443ca8b2306f62aec7028b29164a1a8c17285f100f62c842e98cad2092147c6de83ed0d9a2c3a5fec89112b7527c42e9555096a17da3cac8351136256c1bd8abb055e2c947028b290d460b942f8807b16422c9c51b8a8f2baa2c3c01a809307da2f3429885df137226fc4e09069138a24bc02284111a9e1e5475783af1de1256e44d87e7164a0dec55d8e0516521a8c1728b2712b62a544ee8d5713ce202c366809292b7381459482e5164e1c1c38489a116591e661bd8abb1c0a2ca457e8245164a1a8c17285f100f62c845938b2f10f21e644ee8a0f152a510c6988cd10e0e2cb42eb895a8f3338145948afd165e21e41bd8abb048a2c9435182e500f62c845938a371aae4a1c3cc8cad0a3e279c59185d71a62395c509870d19c6175c43c8115192604447ee49e78a9a024a4adcb2317fa2ba23ccc37b157638145948afd048a2cbc43c8b250d460b945938d571746056c4f38d7b07c61e644ad49e7964a0dec55d8e0516521a8c17285f1164e2cb480894430666276448393a292b738143f38b2506f62aec59486a305ca17c403d8b21164e279c82d8c590d9a34c49038a11086e3794a714799964a0dec55d8e0516521a8c1728b271aae4a1c57e8b2f10f209142f8807b164228dc28f87991646175c6988e571422284c3868de519c604444ad4e0586f61b1c5698c5b8fce2f7615d943a97b31b1c8244a079b0634c21bdc07b16422c941728b27146e2a3c3678ad3204e33844338bd9165217c43cc8b2306f639144548e1d15d22cb45ff8b2f02ae1c242eb943301c20bf44fd881e8f33147c433854d11362c3c6ca8b2e86f72bf41728b2517b22ca45698b2706f6409c4488b2f10ce1b3c54c8b0f0d4255221bdcb2317b22ca45698ce10a3e409c43382c10fce2c9403d82e5164e2cb45ff81570e1250cc17e881f26ba313c5008a05140e04540ad83331aae338c46e8ba30c1a1e641bd4bd995a6338428f902710ce) (ReplayFast.packedGroup 6 0x98cad994ed21563a541e8845d095e01dc524426395fa0014597887501264dc413193a325d2283c1ed8c7b0a761fd2279cc7b0bd10d164558e212c5e20cc26d906083ef00140908da3157619849b887b3016e07dc5978afd000a4dc43f88007118238844a28831068a2ba20fbc0b715fa00140908da315762ca49b887b3118a2c8c88c800526e204843d988c501262c946d18abb0d4e198c0a880b706662b4c3f58a05280e2c9a090c0b7012600149b881f709e62cbc5048b7302422b4a504cd191a2e224c8308485090219a40ab962e824300149b881f7016e13cc59788c50c7a2c9c3e78a0506660d741ad8121001a346468b88930eda418424087c2940b2c8c57e800526e2281468b89950b0e3d82502c00515fa024c592885305fa16fa462ce212085214e57e8b2911161fc45b582b30fea27c44fa8bbb11ba2e8c669815b21c916fe002801b16424dc44158831112a161c7d18b22824302dc0fb84f3165e006c59080050c7a2c9c57e93710242214c17e906108c616fc18e8ae88b7f0b5c16a81bb0b7d214e0028b29016e07dc2798b2f00362bf49b8882b1062225459188531cc219a2429c00502ae0df688c8aba824302dc57e80051652222c31e8093164a17c45b981f709e62cbc5939371127e250449a8dfd1aae31ec6f289511746056c090815715760df47b2889516450486594888b003619a41e48007112a2c8c1be8abb0dc256ec587853b0242436420a8237006606ba370ce61106116fe0de81bf000a024c5b98b29164a28dc54780bd05a2499c4708441118e0fc46bd89b913820ecc46e83c924ca19a40ab8aba89e7001431e8b270faa2bf40498b2526e228dc54788750ea213cc4d28e2116522dcc4a292e9106220a4574846305fa0cdc6689397141a284450a89351bca237416a82d7048649940df80bb1576055c33495bb08f22c3c2c183e724ce2c82279c093164a00143f8863d164e1d4457e8875106a1904b1687d526e21f7451b8a8f04c62514974883110522ba423182fd11820cdc668878b141a24d416a82d7037e06ec05d82e5164215fc2c184ad1ea219a41448e0d0bed0b9605e9267009211044ea87190721098e5918093164a2c9c3a88afd000a21d441a93710fba1fc451b8a8f0b0e2ebc59085d71076283449a8937138a15842b1843d017609d457483371f86333c16a86e905fa0bfc4158049118227543c5871883ef001431e80b715fa024c592937100b6015c0ac832d19464ba40f78b2f02261a9c55d81f5a8662b4a0f7c01b112a171a089c867164e044c59189a50b522ca45908b7d121a2e6a089c58729e102de049800526e20c9c05b8a2516463274415883116522dcc44b8b2f022618f432081ef00b6056417241ef964e024c59287470b0e00149b88a37151e2ebc59085d722ca283c5068d57126e271468985610ac644cc1d8849701762e9c5748fc3199e06ae46286e8822700143f8937101262c9405b8c9d16520c9c4158897165e1d1c4338b731062289459187b31b462ebc55d8b210bae2dac8b282b51a9102de0029371144a00149b887f10e6e1c8c0498b250e5a17c45948b271d921c1c5918b6b11120b940ab865f15760ad43fa89f113d22fac01b8d7b07c637943cd84b908660482049c0050fe24dc43ee863b03ee2ca405b8b231112044c57e80930e0e1c8c48e8737164e2aec35681ab13e237944b79081034600dc0f781f509e6098c036815105cb4bc456942638c762ca459188890e0e1c8c593891d15761ab439b8c45035627c46f2896f0fe2068c0fa803713d2067468f809f0cbe30b424e82e507fa2c8413180cb03422822279c3d107f612762a9843483eb2c8c58793771c1200d43cd8b2f08261cf43f48e5a83df247455d8723164e311438386b70cb62c3c9c78e09237a2cba0d5c1ab1575024e0f780050126297c587937102262bf419381f7165202dc591863b13e6338c4158831112e161c1318b2f1af2175c59041ef800a18ec0fb8b29016e2c8c4448a1d15761ab40d54093800a4dc4089809315f906ae3f881a31a05024e31d8327106212140d586b70f66024c02e41ab996e0ee40fa411383ee2ca400280b71646222431d8a37151e06ac597801b0fd22c845028abb0d5a0ac412284f30d6e2c3c9bb853b24da1fd438389f113d227cc6f28c4b12de06746718a8d0e7a0b9434d815b031e050c0f7866707924e042068d53093a2c9c385893d0226161c5d2860c822707dc59480b7000a13cc35b9377140a2aec15886ad1646222429d87f513e237945468b0f24da1cf40d58b2f0e0e18ec62582450fd24dc400d8b2112de27a40ce82e50d36056c0c781430cce4e046a98b270dc224f438583c9081a12740f789f511ba27ac49a8a37151e25144188ae905fa0b6c463811311c113ce0028a0515760ac40fb8b290d5a06ac597801b16421fa405b8b2311121fc431d85bf0d2e0f8c5b58d1524fd0ed63f4801b0c76198c6558737188a0ed48309277105e13ca2dfc1f71652281455d800506d602dc59187f10c764dc40ad85bf0cc632ac3838737188a49b48308b0f07a220bc036915702f20b2a417c26b013e0a422dfc1f71652281455d8245000a0ac435680b7164622243f88143031e312c5b5882e83570dac0fb8b29000a02dc59188890fe218ec9b88835118200c43d78ae916420cdc6148a0f1422)) (q (ReplayFast.packedGroup 6 0x1d7c05b40a980661f7c3968c9d02b21974504800710ce195c5848151134a2b7c01987df16ca0f245a287ed188629341dc8b39180601b474e8b6b012a09d457a8c2917a2284c4c48ce30151048601987df0e5a327403381590cba28245b2800710ce055c5638b09134a05440a1866b15be04840ef82cd975e251422141df80661f7c5ab8751168a293c55387e11672300c2eb8e4d141a24d449b85610ac610f4220843f017609d457a8337199e0b5477882ff025a0b92090c6570cba05640ab872d016e1d8c09095b3220642aa090c265063a25149ce82f5090a400a05bcc9d0e5a37cc5c486fd25d232dc5d7910300ee134c049c25b0f8d019e39680330fbe019c52b8adf00661f7c396806714ae001c4498b6510ce3d545a78c9d1612269405b8b1b01261aa45639433063a51e457a40b784ca1cb452b800711262d944338f55169e0f244d286c92b76198c7bb8a99052220c437087cf0c822d5c04c8587175e2dac27b8ff9130e0aac48396188127099401987df0e5a019c52b800711262d944338f55193a2c249c080930cc63ddc31f8cb7128a2bd419b9358812700cc3ef872d00ce295c003889316ca219c7aa8b4f193a2c244d28b45149e2a9c127864f197a2ce460186e116ae175c17e831d1c9a2bd450683371e55019e3968f55193a269401987df1a4619a47d88667169e1a7412786cb0d922d5c320917916722c6c0338b65295202263a890d680cf32743968d1711263464651906109022b7c104817f04b602243e4876d001900ce8408093000a1fc49b880b70d3a093c59080331646019c59785d710e6048418e832715d22bf47ea8a0f18f6077c59486cb0d922aec29d91c083bf024c00287f1016e093c590937102420c745748067165e0c9c57e833705fa00cc59185d710e63f54506893505aa285446e8a0f1aae1a745928a37151e1d1c93286750cee2aec10a812b0da2301c587412180662c8c0028067165e21cc04987f1016e093c59085d7164a4dc40908b290e8e20ec506893703be23041668ae915a6282c05d95750b0e158a166c0050fe20484033803326e202dc0ef88c106d6024c592869d165e2ca43a38b2310e6093c59085d71076283c6ab86770cea284c6718a0d138a24dc49a87dd146e2a3c7e182cd164e3ed42c385611af2125c1d88b0f1de21b4455d42cd8e8e44cc13181f5087e0fc437785670256499a131c70d03761ba20fac8e111d23bfc4638947037a0c3c16a41aba26619d42b08ccf092e11040d54121800a00cc05b87f10d9214ec58786cb15762c8c0338b2f10e6024c1278b2126e23274a6d8afd0b0e0ac46d789eb13d224dc4838c2921722ba2033c0b7000a4dc403381df1126019c090815703e904860908ad283bf20ac4168c450cb64e3a090c0b7012600143f88b2900ce4dc4019824f164a04840ef8c7715f9077e55d80331646001444480b70d3a1fc4158824503be1c1c3ce84f313b9077e03380b70d3a16fa090c73d0be21c8c31e8fb50dfe1bf4260847b0786117425685c700ee486410c938e80cf00149b880b701262c9418e8327065a0cbc8308c4502421cf40ef85f10c7a415437e852508f23ec4a9b828300ce2b4a0efc6cb1a2e224c24087c904b608245694121800a00cc5919371064e2bf444680b70d3a024c5928121161e14ec0ef86cb15760ac466a8dae83bf001409080930fe202dc36d8ad3000a0484587803316464dc41938afd111a024c05b869d164a1fac15c935d0566056c62689ec824300140199371064e0bf405b869d0da21b2457e8abb05622c8c44687f116d631e46694033800a4dc4019811384c60cb41978c45118900ce0498005016e1a745929371146e2a3c597812100660bf418e832715d22bf419b8875107a283c5068a151aae24d446e86770cea0b5410a812b180e2c3c36886c9157649945944033965e02dc002937115a607dc57e803328662aec089872d0e69044e5698005016e4dc40fb8afd165e21d40498b2502421a74089803115d233440ef8a0e8227001405b937115a607dc57e803305220a2c075943315760ab40498b2502422cbc34e88ab16520b34877809106da1f6c31e811286db0ab414c87910a662ba419b891e859b0914002887501261fc41278b210d3a2c949b88a37151e25147da8ae9164e0cdc6689397141e28345088a151aae27146f288dd250e44cc546824301ca5092019cb2f000a21d49b88093164a048434e87f10286055c32d81590cba2aec71082b1128a20cc7da8ae911562c9c19b8cd116521b6c9cb8a0f1422247c12283e30082379428f87a3032e12e4019843083ef22bc15b828b0cb605647914121965e1d1c4d28b28816f00149b880b715fa0484396873720c207dc1318b2f0e6a43dc55d4263912a286a0fbc1f7016e2bf400287f126e204843968b291116024c59287230be22c9c764870704c60ccc56987eb16d6214c159836d228a1fd2131cb23016e2bf4002937102421cb4594837d000a4dc44f3812083ef00149b887f102421cdc830872d165202dc57e8093164a2cbc460873500622aec574815724020cdc5b68b6b123d048605b8afd01262c94002937102421ecc6d18abb0d4e07dc5048b2f068a2c8c1318ae9128a161c5d78b210bae1e02131c00526e2024c5928afd1b462aec3d98a09068a2cbc15886a70cc6054433082cd066e) (q (ReplayFast.packedGroup 6 0x17b400642eb9bae3f5204fc09f00661f842168ac905d61b34033878b0a4e0ed45858521168e42bc08a936b209222fc00d85f9136a237464d90d28a43027c17586cd0a9a38b49b5448587c612121dac2eb058a42d41da88b525990ed604f82eb0d9a0b149b480330fc2019c3c58b47253e4b541da87e726d50ed604f82eb0d9a0b149b4938906d600cc29387e1085a2aac529806726d609946578a0f141a284c2508935138a338c28e859d0a420f8c8b08c4f16f23c340218af70e7a12343b983b516b110b617586cd013e0b1c0ab89b32be23a8c8fc90b5085a4daca19853b870a313a216c0330fc22d1c28f95f110ce0b1c033878b161622fc08a801b0bf22cec5ff89ad1356174c25089370a3a15849b583e308760994a198c4f02de440442788510b6a06d421684b685d7019c3c5853b0e6a0bac1638e190ebf1f9434180390aa222d42b842eb8e6a18ec3f2809f0a760fc4033878b0ebe214c00d82eb149a4dac15d82651c5a56642a886230c32491c45a94590b01214e01987e1013e1d7c4338b1d00ce2b2435787350fca14ec9b582bb1c5a3e9c2a88143113622d458580af1246241c64d91988ebf027c29d93228e6b00cc3f0809f0a762c7499180330fc201ec59d8b510a46019c4338d952712226c5a38bff0bd3174c84145718c760b1c0ab8a1d036a080425f453b813e1b3c35a956126d512fe0ab90888357181c4d689ab1aae24dc4e28fc3035512a635790e087e3005c320958687ab2bb45728ab515ce29dc6e2425f87aa199a0a3c11515f5027e0a387e70576099485a809f0d6a1b3c8b0409f828e0aec85a823904ca1f9c033878b209238b42a88a991f4e00dc0ac825f148a0164197828d013e01b42548fc484bf1f9c31d9160828f051c41a8239005e019c3c580331dde0fc49b7942d15ae176c6368a0f142628542508ce311ba2b3c28e8521222e3bd400083e3097e1f9431d86b51e1a1a5c3d9823104be14ec08a8e1f0ae114ee35a82ad14ee432c0ab8dc1036a10a42a844bf828e00bc11c8eef07e22b5c2ed8835159a2b3c03d8ab0890b1cf478643f18472051c01782c5064e22a49e685a315ae20d4775836b1dde019c3c580330fc221dc7588a0f141a284c2508935126e271467190a3159a148477a800115aa0f8c2c48fc319fa181c25f810d0746451c78693fb15b60ed613181f4845f283449a8937138a3f0c2b08263226610fc0fa421fa1564a7488141478472019c01983f10fca1ad40a382bb04ca486c824807911222d2484585891bb22cf20a3c48507e22b8c31d86b50f66305c11c87e50aa22914197805918661a0c0a385a30f5e00bc033821f105a1c1c2c385bf1d4a0f8c1da8ad70a761cf4349885d045e336a29dd0a30002263c4e289370a760ccc42f85d114fe2b3456a8ddd15b514ee559853b214516fe6e195808a77265c46e90d3159d0fc611c802f00ce1e2c1f884850b462b8c3f18bfd052a00941198c9119d213ce08485f6890b224457143f180f608e4033878b090a1b3c0ab902715323ddc44883f1163e1a845a9448580ce1e2c0198485004a35fa242c07b047200bc0338033090a224457c8b4915962cf42c49078890b099415d87e700f6412497c90d51be10fc6775937286fb21e46684239914e268450d832f1889019e01987e10fbe019c5ae8b5f04722d0ca3888a702262cdc2d18b610bc20b9434e86b50d9a4c7a11cc0670bfa08e4187c30f0ba62cda187c01b25a108e603380330fc22d7c3ef8b5d0a7208e434e86b50d9a1b3c18788a9004a168c965430f8066019c3ef8b5d0fc22d7c29c82390d6a01ec59b8589090a1b342fe802f15e60b345b087e311224f8a11cc03300ce14e43f08b5f0fbe2d740178af3061e53b41be807b166e162411c848500f22034166889116c10df601980670fbe2d7418785fd0fca563401980670fbe12145ae430f8066019c29c87e116be1f7c5ae802f15e60db45b0830f06fa0b342c48b3707e2121615d8adc87e318ec3f290b5149a37c456e437d858a47d2187c06700661f7c5ae87e116be14e41b6807b166e1624187436d91220b92187c02f15e62d8416688a905cb412456e42cda74a2c1c6e58fd484731f8c3f289b32596568c5a6406780661f843ef806716c603f43638239059a22c496684dd0a9a0b148a78e36859b4dac01987e1168e1f7c5b180fd00f61b1c7ca8e2d20922c2c28f886711324b549c481151a3617e211cc0330fc21f7c5b180fd16a201ec3638b1d0472219c4588899168e2ffc9c485351a824dac1328c5b2ba6055ca1982610c7a026407b8b59124a39346918a0f0792391a11cc0330fc21f7c9a78b62843f20a4793882a83bf058411c821e825b499c4708f3d025904866168ade80cf1cb403388a50d8e02a652b8b6880cf1cb401987df0152019c5a780b78c7636a2033c0330fbe019c0a88157158e02a405b8c9d02b2050c4d2872d0cd6077c3288a09059a04820efc66b00661f7c033815102ae2b1c05480b7193a26945a2815902861cb4330869d049e1b2459c8b1b0242345c4498d1920c2120456f85350412096c3e485d30e7a36fa090c0330fbe2c245b294a903bd02de01987df134a2d1431e85a31892224c359824f0d9232f45b28b4f1672300c58d843b0bae14d42b0899d09423492054c06702b2055c01987df0cba195c0908b4f0152) (ReplayFast.packedGroup 6 0x2a9c3f080e3128a16a47108b3903c205643d9866705220a2c156859d158e09140968a0d142a271446e913303ca0ddc072830c83cb099c18e829106662b7c630808d27fd04b601987df013e4aa404d8af501c625142d48b390062219c2908b5702262d945cd806681c7027c95480330fbe026c57a803110ce099c18e806702262d942908b570e821c1c39b873901c6197c148869918c242dc19981b7219a4d0c37440e3813e4aa401987df01362bd40188c4510ce14845ab811316ca019c07189c9142243341998c61019a2e6c59c40e3813e4aa462280df00661f7c04d8af50062208439c87370e0e22bc584886704ce0c74033811316ca14845ab8741149e2a9c3f091930dd20ccc0db90cd1b2e42dc50a8b392aea1a6446e91330cca0a340ab82ad158e09141bb81e50619026e03380330fbe027c954811316ca14845ab87410136283c1be812c8137038c03380330fbe027c954811316ca14845ab82150136198433381f702ae05645638e2110a2285446e82dd161221e469482f700cd0b7619388af1065026e04f80330fbe4aa40898b6500ce1e2c3838737188a1ce483080df0136055c56383e705ba219c43c8b09023a2b7c62a913b1a090f9e199833716122b7c457811d18a90b7603380330fbe027c954811316ca14845ab87410bfa293c55390cd072228345088935138a379413182dd1a76091435786dd0f410b7604f80330fbe14845ab92a902262d945278aa70fc22c244578c87167210fc21e81f48137027c9548707042a038c03380330fbe044c5b2852116ae1d04332869d03ee026c6e08ac705ba43345088de51a7604b216ec09f00661f7c954873702262d941f38066813700cc3ef809f255207dc39b811316ca019c5a7809b16720b741f3c87928ed0b7604f92a9188a1c1c03380330fbe044c5b2852116ae1d0460883910bda283210ac0330fbe027c9549179042a1cdc622865520c220ba10ac0330fbe027c954811316ca2894584833700ce21e431d8b4f0fae355c071852116ae293c553878b042a4e5c5c982dd1c42056419685b505160eb456f83f505723bc456342dd80661f7c04f92a902262d945128b09066e14845ab806710f218ec5a780e3042a4e5c3a0837d141a2714131893522f21f5c3ea8a4f154e4ba4418846305fa0b5c16a80bb037e06f49e8866901362ce405e945f24cd085634e86a30cd2055c56340e380ce00cc3ef809f2552044c5b2852116ae293c553878b0a4e388416e80e30c76194c00392e910622d3c428886707b60bf45078a0d1636355c49a86a11b762e4c16a83e707d604ac10a8b8c81c700cc3ef809f2552038c16ec11316ca0cdc096ca251611038e071809f00661f7c2678b392552149c71083c9025a2c2419388af10661cdc32f9474825b019c01987df013e4aa40898b650a422d5c3a08a4f154e21e41be8391141a1c343858937138a1bbc0de812d0ace15942f18592825b027c01987df0a422d5c03392a902262d943a089c50dde06f40df8a4f154e02f493388e107660fbc46340e3813e00cc3ef84cf1672019c954811316ca14845ab8741149e2a9c220843f087a17e40a18157158e2894584833706fa283449a89c504c61cd416a82dd01c604b239ac06700661f7c04f92a902262d942908b570e820df450689c504c628446f28935048a0cdc43c843d087e11042fe8a4f154e06fc37192670f3a1e8416b86af0602403a2fcc09f00661f7c2678b390bf214845ab843d08824aa42938e2100ce044c5b28741149e2a9c33181f710a2283449a89c504c61cd40df926705ae0bf441988af16120c045ce48518e820df48668b0910ce0c9c41941f782262d9419b8b0915be0c9c13281f68e6b027c9548d2905a917e604f80330fbe14845ab80672552044c5b287410e0e1cdc622865f0bda28341be94768bdb037c04f80330fbe14845ab843d0882019c954811316ca1d045278aa7138a098c3748cd911c1133e04f92a900ce00cc3ef811316ca14845ab87410bfa293c55387af144a219c584837d141a28444e28de504c617b43838c451046197c37380df0bf22b1c1228d3b099e1abc36ec465091e403a2fcc0330fbe027ca6045ed80ce00cc3ef809f2552044c5b2852116ae1d045128b0906fa283c02086590a4e38849748da30cc60f6c563814323022c6a2dac0330fbe027c954832d02b21ce402d806702262d942908b570e821f5c51292e905222c242c3809906fa283c0d18e468a4f027c954832d0e72149c418459d8da2457a293c58700661f7c04f92a9065a05641e4806702262d942908b570e822894584837d141e367456f8265052202640d184f68a4300cc3ef809f2552044c5b280670dba1c8c31e85a3201a219c58485211f6a16a47108b3903c205643d98f5b0d3a149c2da8af50b3a2b1c50e86d1169e257458d45b5a7ce3ba425791028b3b019c12280330fbe027c5278aa70fc20cdc1be8a0d142224d46f28d3b0f4611bc38b89d311d20c0405e82d68a4f18f439e874714ba2d3c35b93808a43027c01987df2552403458485a310ce18f40898b6500ce0bf418e832f15ea0cdc2908ac7048a0abc1bb8951129e24d448382d519a206dc39e8ba88a4300cc3ef809f25520c7457a833705fa18f4391806702ae28746d18fb1169e1b449c087470e060df40db8910885b20b45d6882a876b))))) (q (q (q (ReplayFast.packedGroup 6 0x418462280e3158e0ae40038669097e04361ed8038800f027c01987df255204b41328067013601ac3c5824d180600c41978c45000e2d1414e8b0916720bf40718ac7057235d46138b5726ba05cc34e86d10bb1038e1228539022a296c4ab8ce312f500c601987df013e04b4132809b00ce1e2c954824d18062c2414e806b168a293ca19829105162b1c04c82ad048a2dac075811500622bd40d1837f16de0bfc1808fdd191e18341e489af01c604346f28707169e1e9434e8caa834700cc3ef809f00ce1e2c954809b025a01ac132829101d600c457a8b6b013209346018b09168a254c4ab8d9d19c613dc00883c9163604347a68b4e831f0cdc7ff8c28806300c464c88c08243236c008410d813e01ac01987df2552038c622882f22f2199434e80df0e0e3ec45ab8b0901362d140968265051604545b5806728662b1c12282ad0f160934601829d149e1cfc54a8de913ba278c17f8d5719c64a1cac240e3813e00cc3ef92a900d63ec45ab812d04ca0a44075809b00ce1e2c1268b39168a199c334863b0c821a745a7827515ea174c033873f013e00cc3ef8b0901362d1408a8b6b0f164aa41268c0316720a745278aa70355001e3c5824d16720a745a287cf0fa6199c370800720c223041ed87e91636174c8418b4e81c309a4885406b813e00cc3ef8adf013e4aa407180e117ee00cc3ef809f01362d14071801b1672174c5b58c0300d62bd40ab8ac700ce1e2c14e8b09048a045430389ab136a24dc46e856314b60b3c6cc40e180661f7c04f818f01362d14071801b1672174c5b58121180601ac57a8a4f154e4aa4033878b0e0e1c8c5ab80e10aa626a40d18b1b098e356c3028867021a0a741a58c548347055c01b865f0cb6127474d83fd2a59063e04f80330fbe026c5a280e300362ce42e98b6b0242055c5638067169e04b43518dbf1636068c0c786550cb6197c26080370aa641920d1c0e302ae04b43f5826502a20a0c8b0418f813e00cc3ef809b16d604840ab8ac700ce2d3c3518b4501c6006c59c85d31b7a0fcc1fa8c032552050c5278aa71056219c44b8b09048a04541578607135a0104528412d80661f7c04f8ade824300cc04f87df01362d1439e80e300ce04845ab873f169e1fa40968157031e336c6d38b1b0a6a131c31d86930d3a054493983e300362ce456385d31a8a14720c7c12d01c6027c01987df00ce1cf40908b570e7e2d3c3f4809b0036300c59c8157158e2d142e9818f06960d7458491d9048a2c6c3579099135626bc49b8de50ac21b7c684418f813e00cc3ef809b168a038c00d8b392552019c39e812116ae1cfc5a7863b0982174c5b582650fd2300c0ab8ac702862174433889728062c240ad818f16361adc34883e31b9214720c7c24516721abc84c89ad00820a94156818e825b027c01987df00ce1cf40908b570e7e2d3c31d80e315be13041ad817b2805048604f92a901c600cc3ef806b02a20564391863d0dfe1494782842715bd038e035809f00661f7c0a8815901362d14954806716ca21dc071873d0e8e1d045a78b570c761c8c1ce90ab0dfe2ce4601843b03ae175c2b08077126e440c4d58a5f1aba2c6a071c067013e00cc3ef809b168a2d9443b806b2552038c5ab87230c7a0e748558b39180610ec86f40e3813e00cc3ef8b6500d62bd407180330fbe027c5b2809b168a293c55392a900ce1e2c58488c1066e0df43d78a0d1672300c49a8937138a175c66786e91aee0b52071c09f00661f7c04d92b3013e026c01987df02b24aa4193806b06d6038c59c8baf10622dac62280df0e0e019c5a2887715ea293c55387e11a62283c5068a13094224d44e28ce304c61b9c37481bd024216640fa809f01362dac24b851c82433f7430140e380ce027c01987df01362d1443b8af5149e2a9c3f085890bae08bc41d406b813e00cc3ef815102b2026c5a292a900ce1e2c018831d04ce038c391873720ae2d5cb03869901762ce4601828d00d623045b2838b0bae1d048c98563121e272a035c09f00661f7c0718655283a027c01987df255200c444b8b0902b20544071872300d60c7482b8c45019201b404d87372c0e300c59c80bb16ae196c383886702ae2b1c5a280670fa20efc5d585d3169e158c39f92fb1bca267a071c0330fbe027c13392a90062055c0a881590136019c3c58945175e038c09088c1025a03bc02e847b034601ac0f287d1012a43c476b886483cb027c01987df255200c4033809b01c604843c5941d118101ae133831d108e21344278fbf00d5068e38186fd236a211c3b88d4b08e104b604f80670f164aa401987df0062026c09088c1063a266a090c0330fbe019c04f92a9013600c40718159112e2d940908a0b15bd048604f80330fbe026c5a292a9128a2ebc59c85d70b0e00c44338067017603bc2b1805d126e11ec506883b1a621cf437e8b5681c70564133831d02a21f3c31e9179174e0234090878b11822b7c37b83552181026e01987df013e4aa404d8af501c604b40ac86551c422512096c0670f1600cc3ef809f2552044c29080e30c7617248bc863f01362bd4018886704ce0c745ab8b65105e0a44622808d128a189c63085a90b7a184c0f28b3908c243340d18a0f09422b7c7368bb72739038e04f80330fbe4aa404d8af5006222bc584886704ce0c74033811316ca14845ab8741149e) (ReplayFast.packedGroup 6 0x13bc003414182a20502340c087042a39522bdc89b0fc6527c42e877907f1138e04384e30a9a3952271c4f1058a18f4ae980e3010e1f8c392871b09c615ec9ad83e72b9915ee38d8725010e1f8c07184f1058a138c31e95d3006e1a0437a88071dca15ea37ac7e3181e001a340c63d2ba600dc04387e310be48ac2bdc80722fd13c631e95d3006e038c04387e30fb61c9438d915510224da48ab880d0cbe226c277855109c610cc1df84071d7213c2271c4e3094e13c69ad922a89df29bc631806c81c718f404387e32ba60aec24d9428810f1c94071826721d2021c15d8d0d09363f120b4c6a3173d021e31e80e30e4a43a40b484ef010e1f440038a6f1045021e39280e321d2099c8358c27010e13c43c845778942428a043c0e304ce309c0b4872521d213bc83580870aee074c37a83671a3a01b42bd9333014a001a2bdc63d0cbe196c1e384051012001a2bbc72501c643a4133906b05f213c60778e7b000d13be133863d03aa05447259309209505a6071826720d62dfc00340e3801e41ac392871b02d2001c05289a701c62dfc162920f0fb2099465082930cbe196c2898a71186616ec28f88671dd615dc53640e3800e05a4007906b0e461c6c31e80e304ca0aec552849b0a9222fc40640e39dc6269c383942d01c622fc14a8c0f2c3a063c9858add14221d1c6f2962515a1063e5a68aef16662b045818b3f048a063a071cee3134e15243c68225159e2b64a1684ef141e20f43a380e289df58746ab8add19522b42112c2c702ae386a0b4d06b0fa21f4c0b4804b01f24e3c146865f100229c400341698fa61f44835872502d2455432f81b3000d06b61d48225074505a63f387d120d620043ff81691d26001a0b4c7230e362b8c5708add15ae2b646d087e115a22024569400f8e4e41ac013800f09de13c40d6901309d23fbc05281690cbe143c3e98801051d13c6393802709de1f940b4800689df009c00d87250c7a15ec132868118861fb427884ef00da05440bc92f102821bcc125908505551a060078723003641ac38d868116be2d9c5a8829b12f2001a340c00f0e36009c83587dd0d011a6675a8b4882d318f4274811914de05a2340c01b169e110c5ae8b65168a3fbc1ee8da1163515eea1e872315c115d63f68fcd1f8e01b2212c45918d50aa62738ae685371d1c5a38b1d1c26573a065caf915ce3684576400f8e4e009c003811909d2042c007824f2516006c835863d1fde029432f80cb00da09a48ab958105221fbc076829b29de160a065c0a509d2032ca084169ab0201b209cc0cb00d902860a58168801f001c0508727251641ac31e84e9283204e47688425001d04e6393928b09d2506483580a11bde1bd400781771fde18f432c865f02720502050c7272516009c835863d000e13a48049419023201b406580a10b0642ec6f786592a164a8208cc4e908b648b2085c727251618f4085801309e23f6c971807a82171c9c945863d021601b42778c0508b64d8c7ed807b0fca1ad41cd907c8217009c00d906b0e4a15ec134815122aa0b1415d82a9021601ec0528d8482170544134863d0fca2f4c35a8f7f09d215d4ad488950232042a2bdc7272516009c83587250c7a1a640638d8500f61f9435a81390fb615ec3408773241249c22bac5eb0bce15d4340c681084b074483e4027a0d60334393872521d223147cd86f5004e161461584f100d9009e39388c50de641ac066872521d23e6c13394d7003639fc0069327004e529c2588c271b664abc212938f19b60b1432d86950fdd231631e906f28dd009e31e826700364c9c0138c270e4a41ac87493791d1603e49ab8299010d2296285963d23112256006877301150c3e2fe830e90a746f4244882a89973eec26548518f9e1f5c9ea484787a201b2112c225244920be2f094c5143d208e275806c830304bc0c047af941a20fa3c4c7e51b6d0bb608482ec8e6b152c86741858daa0b2470888b304b2152c0c280771b3d1b76662838f2475194e6ed8ad68c4f1a4c0cf87ca8bf3422c5a445eda19a50022f1c7e522a517661608e188163001c2d780b1217a176441880a5188917660588e53217a0d8c4018823051219a2058c0b106c64eac7f6880707be41842d793ab1062197c1494393a93e325c1c98f8c8b7b4744711873922710c7e453831e8b6b1b1c70a45938d9e164a0fac1f5020243f22d4c7d9243507d687e81f5023d16763bb8779001916668398b2e8b27190493745678bae39322a9c43f239d149e3218d010ee217cc08485f704662a142588cba8a4302a42a49029101d13de9b78ef316aa21dc5a044e78a822bb2267c3ed2a4112fe27a8006893b32b456844719572327c560442780ea01cc3c443b5a1220ed410486ea87df2bfc19b8aea812f025c03643e78a96001a1daccb107f2265217fc85d0212216a13ac00d0bee1dbc5e7424d82122172117c5b9000d02a645286c70e5a02a210ac549000d07de3f1889d237d07d687e805901ea35520f2c85f069e00320d5c6c91d29068e3e383970f8504b63f58c3522560ed2071cb6115e62cdc2f08fd4813f16e4896409b866a0bfc919406b8c86401a003c09f255201ac0038327025a019e13292bc80671c8c31e8fb109ce1b82018cea10d21001e035809f00661f7c04d8b452552019c3c5829d1612093459c8c03025a00c417e832d065e)) (q (ReplayFast.packedGroup 6 0x179463240cb8196001a4bdc53912f5272e2eb8da5139519f69438a068bd316242f440cb95de19f455a8acd01963c2c15f8f9515da1f0457989e715cd032e53280870c7a032c504c6cd0a31032e56687e7019615241e58af314122b94577889b15f219f455a86a314ca18f4043886715ce0fb454c8aa52bf229da552c3c9028600d42988c1b23012a66573867d156a032c5048aef159a1f9c2a483cb15e6226c57c874710ce1a8c6dc8aeb1d5640da53bcfa915d529965778acd0fce032c2a483cb15e6282444d8af90e8e229c57b886715ca19f455a82450d462bc4a21878d19de2772504cacd0196152465640e38fce038c2bd43cb8d8e2fe2065cae5159a1f9c576898914de0aec13280cb0d8e02cc824889914c9032e5768a6f14ee2bdc5778af30796006c06543cb95e62bb4537867d15ce2ad457783cb14122be253bcacd04ca1f9c33e80a91336309c05883cb15f222448248bc71e2929be5668a458a9604f24f3ca0913cd1eee5bd8c0e8cfb2b343678aef19c20b0490190270a922b9c433803915da0fb45228af90bb629943eb926107ae1984383808715e239346c08a0f15e6355c3dd8e490cf929962a48aed15f2176c5778ae707da1f9c52b8af1010e18f433084fb0fb5295e7268a0f1aae24ec33e4a519d5a09848ab8a4d8c7e01b2524c58d14152916576902710ce338428f82c115de006c4fb8a3911222bac57990170ef128e644c916c946f0454505c5d31b3629aa504c01b19da2baa503c53107da25ac4c78c0912e92626443888f1311281698d8e0b054926264c48af693cf2be443b8ae70bfa032c2948af71b2a4f3457544e189c201d42538dce87972bac5778af3156a1a8c122874707960dac4e58a111bca1e8c46284b90d9a152c1ee93da9397175c1ea49a19f7a17da4cfd3bb0521266e766815101450ed63f583b4932f1d3c19c883c932b0fe442f43cb86d60f2c7468879131302a457949879a021fa49ad82ed0be525e68358f4692ef01b4289496580e2368a061c0c3012d257638487410bae281c685494791223a1233fc67f02f2248e05187da921f2d1c2638b5e921346040088abe91b70abc51c4825911e209214dc29b16cd2316447962090f720d488942eb90f60baa44ac0a917f9053e447814e908f028c7ed482389d22992012c0a9004915a608385688307028c0c14593802e164a3cac87b18511be629f8f42873f033c1cf461d911e1e5228dccf927290506134814089db09b484f446d8ee2354a217c4eb1f0d09c63f886f881bb495493040a389d60372036c0a300d90326064806c8187030c03640cf819e01b206ac0d500d9025604a806c8123024403640dd89da01b2046c08d00d9005600a80dc81b3005406c401380260362057cb5f015e2b220b7cac903322c720a7c2af1b8904ce5af8ac9161602be0578b1c825b1c8c38d808716c622540998fe5025a2b82099c723010e1c6c5af8b5120d61c940b789e9033a2b84391871b16be2d440078b3b010e1c94835816f13d2241c81b8b670fd61c8c0438b63001e2d44392906b0e362d7c0b789f511ba27a4483814f066646641a58b0b000e0994391871b16be41ac31e80a509de09840a88ac902660a420b7cb630a661a7c5be92a7265e208c585414f8e46021c5b1871b16be2d4434f814f16fa3094585414f8e46021c5b18533001e2cec5a88c09112a17f438d8b5f0d3e2aac38389eb13e227a449b8de51776241c81b8b67029e1e6c3ce827118ae19d428d816e84e3082c11e83f92aa62c2a0b7c909130a11b20a7cb51181217f4555873d0e9633dc76e89090ba20fe476c88a30c3218744c28c9f0a3a053c58583e308da05a456486d102de10bc138884688db1324232846d0ac12256391808716c614cc0078b3b0e362d7c5a8869f1556294c83580df0e0e4a6c5a38807112a230c58581d105662df43c089f113d227d42c58de5120e067446e880118122b8488787eb1ae61e7244ac723001e2d1c38d808725362d8c2998b5f16a241ac392889513d2241c4008c7715c122565b1869f254e4cbc411c0a527810d8603b80730bee0d82096c8672496337c096480999c22b82403cb3b0ba62d1a400cd4112c91ffe7438c268ef3174c26390a10c1616340e846f5966e2cf45998da116211a065af8b6716a22cec7d48b1c89e31b3c14f880887ab20ec7b5937e84d72dec0034225913a1f8c666885b10be1ddc1a78de683a32d1c08a8b0a81c7337c1ae8976810f1c9c83580e30fb209a40438007030716ec7ed40f58942513a043c0e304ca021c3f1863d044a038c134826b00da099c13287d9010e003c393906b0e461c6c3838183014a0f5c28885130a3e152c2c3804b01ea07448578add15c220045008acf1a4e0f5457741d1858a227483841838e46038c132936a81c7021c3f187250c7a574c07181d121d213c437a863d02a24e2c7709309030513c63bc87770de6379c1ac82f289c71f8c44d857b06b20d5c4bb41d181c618f4ae980870fc6138c24d8805058a1c94007863d0fb608cc8e387ff0dea217442d870502120742271c0e30c7a021c3f187db2ba6003c83587230e361c1c27882c509c61a0485786f502a20fc48ed82fd15ba2b8440089dd1402207c5678ad115b22b5c2c684c702d22af2400c4a115ae2b4456c852907da428a3ffc63d0ef21bcc0c181410deb) (ReplayFast.packedGroup 6 0x3f2479d41f78a924232090c6cd0d3a4fec5938b2b16d61b3c182801b01c607dc53c830716962b045998b030e1216341228120860f1cfc5618b051d6e15040a7430597ca2d4a0fbc6cd16562dac59393fb0e7a2db45a98b4b14862a6c59980e303ee1c243a28a790196220c2c68d7d103e0c1c18285d31ab626ac49b896696db1b3c39f8b3517ca038c53c873f158633b45b5cb150e7e2c5a595d3fb15ba2d843f1873d16561b3458c8b2727f62d840718b430a82006c59b858d169a42bc51b8b0696d32084327c64f0a212cae1a5889d10b92c9e5a88b5f0e7e2d6237dc7e704da467437d4af9997e2d4237dc4e90fce33d47e38bb901aa13b42c19075001a4aac37d45a995ba2b6c6bd8ad8888b1ad4781425397c211120b8c2c10b522f8c0b988bf02e218ec129878495632ac49b04af1918e430c81c4aed927605646288511051a2ba61eb93ba92770a3c49d829295cf1f743708b0a95cb174c2ed8bbe9563205477180e325592a9667d8314949b13a49bc8dd508a61c7c2d6858329420352053c265014d24ee3eb8de127751b86370857b9c460cb42bd46e193361b8444dcc45014a0cbc289865f07ae267a370c6e128c22084611419992760662410c64114991b864cd94610a2515ee2e18e23188a05642bd82910fae4eec317c3d70ccd15ee71181590b863114285857a89c716f413384e31c4616bc41081590dc20a442bdc66723ca2932271c267133625146228737014a39ec99990d10fb512765598ad10c3a2b3a1d3cc45106507d61fc95df001906be0aa81ae81c7085407187e32119038e10a8e550d9a226c60b87e307960e9c271857b01c6021c31e935b260e0fe40fa43a79136085460b83a715b2226c10a87e318a50e9e10a8e550d9e1b3434e889b182e1f8c1e583a7160e2bec5828ab70e7e0fb401a85311b7a41a42e884b9159e18bc039955506ba20b21d3c2151caa1b3c44d87e3101e0e9c15d8ab2874f085472a86cd1136127455282151caa1a7444d87e307962ac465683a6956326dc6568adc936f26dc5184aa5842a226c3f1880f0e930aec56d46bf8e961d221b4c85b06d20fe20cdc63b0d6a1d9c35f8f0d03364cfc6554a998e122a521d3c11315c1097608d83a3074e0c8c12e4a85a0922b6a53bc6c318b929be69d8a359b064412515c01b14922b5233ec035137219f2409c8b10a92204a10dc679043619d236bc8b704b21b5a4d0c73d18ad1b5e26e86d6927b135449e439391321f941c984a72161262644f8d3507f2216a4b3c5530ac124262f7890892bf31ec6d7493d91422dc22ffc5ff1431231645b8e91146a2312484c34f247d23167488f0104a21f12455c34706920032421c8b7241e0e8c1d0811d04ae0172416c3f910c11cae3e78efc8b8322ac2e045a18d72093a293cd010696149a1d6c00f075a1df433144f3895a13ca065c0cb000d167e2a490dc8aeb0044273c9e7135d109614f8e68875b190c2ba41838a9230da08cc6631e8e05640a8818281972b3406583ad0232140c212411981960aec5318039075a03f413281190fca0a349a8820306be147c2a484e70d861a0c91d8cc50dba002a273cae715e62bb4263814307922ad48d18f5907be25cc4b7920f008a26bc4848ae4875b032c1d684e71a42028c212851289cf032c15d8a6315ce03f4579854915da131c28f82650232141c146935105fa03ec10191891c462bac57b85d31106180c4d58c3b103e1c2457886b50c7625e21d6c3ad0195109613287e520161f6c322806c875b38b413287e50cfe2fea08cc119097e2ba42a48acd01960d7e35a8e2c867b04e404b411982322bcc07e80ca82332bb425f8ae90b0e032c3f2833d15f20eb408c859f0b162bdc57584e90162190c1af872b159a3f1ca368425180a116c4d0435f897e2ba406587e515da0cf457c83ad0232167c57b858b15d613a405886430fb6161c1af43ad897e2ba42c380cb0fca037c2d0858f15ee2bac27480b10c862e543ed835fa9424984566433d95da12fc57485870196006c575858d15ee2244414882d0e0e174c1548ae7067a0cac572433d8a52131c0658989022a182c4d78acd1bca0c3455a82c117c50c363578b9e823312fc57480cb061a2b942738af711520464154c54b1ded04661868ae5097e139c57b88a915da4f3457585d70b0e259c5788119156a21dc3c58a2b15062b9c8d182a9098e00d419e8f5908260eb43cc877f0e1a284c671835e867b1d0457585d710ee28ac54189691bfa241c4ee884311aa24f419e44e795da12fc574858d15d613a427384bf15d2161c7e844e782322ad45668ae7097e2ba4576858d15d613a42c380cb0fca0e3c57886430aea3f1c602845b150a26821c7c7090f31094e2ba8c0508b639d44d04119861a2b9441a878b15da12fc57480cb0fca0b24361824714c601e401c8af702e216345758acd198e05cc1c78253054618ec93081190f090c3625f8ae9061a29bc573430d89ce12fc57684c708120dac43b878b01961f9401c82a9022a0c3436185db0c162b344d482c1120e31bc3bf867115e10c36263840910ee1e2c5158a83156a468c4628b9f006a1d3c18689730826257c738430d855e091408a88dd14b646a440e830c89cf2bb4263887713c6338c27381150bb6182a532c6b529d9281e06e921a93cf0abc01a863b1896252479491808bcb))) (q (q (ReplayFast.packedGroup 6 0x5040ad8d4f1896255464d8f36948f18f433380171fce4e044de9316948326cc3c5815d0c7a28d400380a3134e04647a5880502b22bb433383d700d928d63c5815d20d6269c00349b3800e1524a58497b914e168a082c10500251d762a6875c92ef09b455249678dfe1c0c257845c928728d43d148e786c601ea3d5c7bb000d0d46179835306a200323c7c54d1c6a0f2a290c8b5188106e62ec8ae282bb12fc597815d0372229c57187e70a4106e625f8b2f02ba15247ce85cf03721ad43bcce2d15c5173e1638ea28373057425f8b2f0a921e3458f8b6116a61a845b38f9d211a2c345ad89b71595057625f8b2f16b62d845a481b916ce4a7c38482270b9e1de43f2815c8ef32c7c5b08acb0d5e131c01a854102422d6c5b387091a1627746fe841307c610541e48b2f0ef21ad40ae477996b62d845b3870902ba18ec9238cab088a39cc2a781512c72028c4bb45cf96b62d845b38709253e2d2436782c7136620340ae85cf117d089e3dd8e0f0f8106e60dc8b53165e04845b080b1044e2b2c59e8b4919da2c7c2a5875d827a2b8a113d05d163e3bac8c841b9965e1ad409081b90eba417401c8ae30582002c662822718dd1d765a48b6115962b8c3ae8d2101451d763ae8b1f0a9649723aecb0d0d5e425c3abc4e713c506e64548f18824300ac07181b915c6048410a8e2c8e9706e401580e302422d9c453894281bb1eac16080dd198105a615f87e520ce48bc1fd88ab24c20a92015c02b02d2048439e80070bf31f940218da68b33028c003436d805605a40dc859906da001c15d8a628b33006c0588b6686db2b8401581690fca0db40dc81210e7a18ec7868da707fa010c3a48f79165e16646bf905d0bf11d263f28ce905da251a021c54b24ba0f7482280a2805700ac3a4801b15aa1cf41b68169008600ac3a4874b215e006c56887570a521d344d684a1183a428a3abc74915ad1d3629487788e971f946748947112204242fb802f04651d26003873d024205a43f2863b0d261b7e0bc86dd8146310a2f8c4b10d29139e15780350d5e04542a084c718fe24bc67180b91eb2004404c8cfe860b1abc34883050d2500ae02181690fca0db40dc8121161a4dbc58f8f79098e14a40158acb0be2045482488bf01623bac273860a860b0f8c0ad83048be306e4571402b8372010c0b481210e7a00e4571800b8fca00ac53b8173058233143eb82a303fa002a021c1690372048402185f1165e35fc67545f18fca227479245cf80e218ec6d14043858a010a2b7c4b119d1010e09081690fca1cf431d86931e1a06e43c4936915c605e4627826500860e141ff806d05190c2e5828b1700222d02182c4131832353a0b4c36d06161cfc0dc830502d22c9c3f1812111221d24406430b83720db418281690fc6048459388910e7a33a440682ff01c60c2c01782bb046617da185c7e3088e2b620b4c36d03720c1409081690b9e387456c416986da1cfc0dc83050036038c2b7816914f20c2c4b38011162e34e459a888302421b744bd85f08dbb152c7168ada861706e41b683050242387456d416986da06e4182812105ca0db40dc830501c629e400d873f135630ec4da88dd135e37943a588830ade04844b38d3902d21e3c1858dd1000e1d7452d8adb055a2944561430b86da06e4182873f04ce1f8c56d82bb148105a65238883103e0bf46e883090616099c9698ac31fba05a22e7c96706da06e418280e314f2220c00d856f16962ccc38481150a5a174c3038ad9135630ec49b8d27103e158c57782fd017632622b7ca791d6e163439f8b3286db06e45b0801b166e038c5a1812116aa0db45af858d05ca2ac4583811515ba38b428f85d30c0e26ac61d89370ac2158c36f80bb1a4e207c8dd8af287cb02ec04b42e5858a4da20dcc74d15ba1d341728b5f01622cac41a93fb0fca04842e78ce71ef2175c2238f6916aa1d5c3ac8aa3149600bc71680cb0a3e152c3ca82cd0ade283c50a858f0b1612841f288c7171648dc5fd88c911c22b140ad81b9028a239a2e7c12127f61f943a682e516be111c0588b2b106a173c01790491c5a032c453851f1ef216242eb82cc85cb001c40a874d27f61f94090873d05ca3da41628c3314c600e456e82650dba34845bf80a31e1a18ec7d38f4702b2197cb1c851300da0ffc0d242e58e9a04841728e2d15b90b9641a836b102a1d340908549117e0b923a6c00702424fec3f287410e9a2d042a4874910211d3e322864700d91d363a08a851ed24fec090874f00721f9461982c50e9a2b0c36e8ada8e9f04849fd87e5150a3da416283e710211d363a08b6b16b22a7c523874d0e9e15bc357803516da25bc6fe89dd16de26bc2ed8ede96df1abc12087151a1d2db63a08f310ade04849fd87e5150a3da416288110a3e1cf460e8412950b17f43a08b6b106a04841b588bf15092dae3a093fb0fca1cf456d892b02421d040588b6b000e4fec3f28ce7106a3de456d8b2b0bae2db42a58e2c96db1d0456188351ef23da443c93fb0ade1504273961496d71d0409088a92891048609086b527f52cae59b87411669048609086b516562b62012c7e311220a540124b2b8242467c56e4967960e2c1439f8b028be317c4592412192ce0484448902702421b343f1889101c60aec656855125f2266c6f8496796c21ad418241218d6a0482183c5410ba6) (ReplayFast.packedGroup 6 0x26bc6fe8de50f4a1c1c0b4844516c30f2481d4b538a3e2a5c55785db1de9297e2cd868d14be2a9c3f2911116c1297e2cd868d0c86061c35686b115462a2c38d87f70356297c7aa84f1241e01741e88151110a0a343d9c2b714fd166e1ce8aab0b3619be3ee8aa68b371ecc5b0839d15561a3434c80fd15462a5c3f28a870c862d4c5458b1f0b362a3c4bc8059055e15d433795b725be1634181833315264de4541459b8d1a0e7455587b316a62a2c58f80fd15462a5c3f28a870b3615d25a9c0fd16a52d861ce8aab0d1a03f455186af15162d4e4a289918fc22a3a4a2c5f90ee2273a3d9ca8701fa2a8c15787b30d5e2a2c43fc0070f1b15343c647b381fa2a8c3f28a870d1a0e7434c8aab0c8619bcadb92df05fa0c0c1998a831c9629fc8b984ef014e03ac3c8469995561a645438ab111021c8e07e8aa68d33219c7318aa710fe21a44c8439d8c861a34391821f154e0e744a2857b0fbe2a3a1cecf77073a1ecc391866121561a6423c93811c464ba21ced5fb0739087e3f286430e4619847bb802f2b66087a337c68d0c86020403e895312aa01046f281950cde406a5a4cd0d14fd2c7e2a08a96950b2fec53f4991955e2e4c54b475d8fda29fa346c75d0d6a1adc54586b30d3a26447b8868c93231ad415a8aa68d1b2a8c5538643010201f4041868d13e23794625896f032a3dbc20a815b02860f244a68fb10cce492c71841d783ae1134380475d87c61adc54586b30d6a1d723bcc26514fd1d765518aa70d3a01f4041852f082625bc4f882b50d1b36bc433887d000e303455544ab8fb60efc20084ab14ba31aa2face6d16750cf667c833c89e318f434642f984ca45d20e5c1cd05f106e6161897082bb01747d28c7c8297001c027cf9d0396013c2a4814b132220420a5c6cf0395042e0278549039622c436a95d080d3013c2a48069021605742fa83ca80d3072c02785a5029615245ca8069079605720a5c14b02aa211a027c1cb0eba06e4003877902ba2d843ae8b4903962d4c36780870c7a13c43318661163e052c0aa83c907ae0f7cae886a1014601746f188671f9e25bc28789af009e388c5d2477983961b543bc875d950a072c3ae86c30fca001c2a58039058e03f40ae867118de2b8a542c1cb0eba1b0c0038a8502ba190c4b2475d95c61d7400381cb174f0b24586c6cf14a11d765a48007161a04545a9854b163e147c5d380a917562cf47758a6b1b1e1d725d5c007174e02a40ae8c0d100600bcad94ba79692001c586811514822d4c2a58b1f0a3e2d9c5248b3d009e2e9c0ae88bf15c613a43f3826520923f1c8ce87db00da37b485d4ba7800e2d2428f854b163e2904586811516a62d9c5248b3d03961b545778ae28d0722fc3414ba596922cf466b90a094971aa45254b9d8e362e525cdd261012d2e5631e95f89707228c6668b829727228c3f4877116e52e0e4518b7322561ddc780493d949e2e3246bc89f10c2235c49e84d504ae0e347d2863496e7217442d834d07f10da63f5836896e318f43b086fe96db1f3c42f4b6b8d9645ba5adcb3910fe2cc2176ce7505d910761eb84fb08390fde66f83f68c9f1f543274b2f967e220c5a64b0595fe3e5456a4af3910621ac53ccaaf01c62a5a525c3ed0ea241a2027c01b009e29e452581cb15e6057431e800f1b452bce00d81cb15df0b0407e8a5100f5292e525801b25b529e600d8a4b14f21ad496d4ac381aa0be253cc01b049e29e40e54a8583961f94b1b4a798d9e093a149d2750526012cafc4a658a1614145764a4b8b5e001a28dccf90a363d442c14a478d66093a51ad3bb0fb527f63308e730e7526ce35b824e8e5327d446e8c7b047a439c19a8745037a23aa2d9c4530e5216cca4740fb99f203ec07b8ed108b6025a3c3c0170c96259a20ed2612549106631e95f921561df422984e9083205640a8805d0272474a20cc63d2bf242ac22c877d00364c6c2fb82190dfe1e1c3f289fc82d318f436682c522ae05a404386630cc205641ed83d101c2483c4d9805c82d31b3416291570fee432c0b48ea507f6106451a8a5e82d31b343fb82c51f3e05643f291112196291c52f8169083a54b43b98f0c948f1b34162915707b60f44907805d110a029a4d3c21900ee440a46ac6a3141e28446ab8de5250e235449846998c7a3ddc39190ab0cc2440c1ed83d100ee08644b341cb83961a644d3815d000e273e31e86cd044e1c8c28c49a78d321b34003854b07ba1f044d3914f124a10e469184d919111fde1328fab27751a660e58acb0d320b1458f8b490fee03f431d86b5219605744e785508fef2d4c57187e71f2a2d840ae8ced167a01ec27495988d33072c5a48b1f0a522b2c58681150fee2d9ca5a869916a629245718b3d0fce0aec03d84e9134e56640ae86c7124a3e9c7a381590cae20849f846998fca03f431d86b516c2057434c89cf934e25e23fbc0a902ba072c9b7802f1692168c31e8723139e269c4cd8f470fee37c457149cf815205745b08b1f14ca273c5974a41948252d24e7c9cf16a52906054936e946b1c94835920f136722149f546999692150434c814f16a623be35a85748ebb2d245b0936f11dd072e0e58f1b16c1072e10a8a41136622d458688670f1605744bd863d0eba2c7c56586af146a054413486630cce2014910828b05fa03dc52385031e962b8c0e58035055e)) (q (ReplayFast.packedGroup 6 0xac454b8889102a017c01e8061007600fc0218aa10d4e020403e8083032a3dbc0af81430042245c4e880330d3225546f287a312fe2e7a019ca9704ca064455382b11112017c01e8061007600fc0218aa10d4e020c019963b0e7e2a342a188ce8323017c01e8061007600fc0218aa103222aac0548aa3065a2a2c1a48a8f00f62a4c1548a8711fe0f3c55780e30bd22a5a1e7c191155602a455182a9150e23fc021834900f62a4c02f803d00c200ec01f8aa10d461d1c80d89d9120e0df441d8a830bae0c7c54b42a983222aac0548aa300be00f4030803b007e010c55082a9155e1d1c1e742a983222aac4548349151e010c03d8a93065a2a2c02f803d00c200ec01f8aa101522a8c351807f0106038c54b85350b1229fc29e8c35055217444d68604879f0644555832d1516017c01e8061007600fc0218aa101522a8c351808100fa020c1e7851f055227743d18877152e4034525963a879f0644555853d14fd0d261a48a970a920f3c8168a7e879f06445558349152e229c02188e71526017c01e8061007600fc55080a91546038c55787470d4602040418a8711fe250a1a4c32d1516064455580a91546017c01e8061007600fc0218aa106922a4c6ef93cd016213a42d7874710ee2a1c2548a831f6a18f42d991d486930cb4545805f007a018401d803f00862a840c88aab015233b4551432d83222aac1968aaf11221eaa196c32d152e017c01e8061007600fc0218aa103222aac0548aa30d4620d43a388772036276448380070a963fac4e78a930bae5232196c54d01c62abc0c88aab114e010c4738a9300be00f4030803b007e2a840548aa30e8e1a8c0408083128621e45438bed14fd064602f803d00c200ec01f80431542064455186a3065a21fc5518815152e0d24549801b044e01ea1a4caf3010201fc041858d0ba618243838709153e18f45048990865b06445518af300be00f4030803b007e010c55086a300fe2a2c1a48a97065a36845248dde8693017c01e8061007600fc55083ed010201f404180e3155e1d1c80d894313ba2a4c6fe807b1b720f24207432d963e2a2a154cdfd0086147ca91419194fe064454388b300be00f4030803b007e010c5508373269a1a74369851f1516018ca6483ed124e25a20c8c2af074e064496f8333189e29fa0c8c3a700be00f4030803b007e010c550818712a6255c67181910d3a1aa4545878f055238b453f42a9952e205403f80830a3e2d4c2a5860d00362ffa151c7e705763e9a0c8c041010201f40ca815b1509010e3bc804282d30f3c286408b955602a45514043865a050c0b4808100fa020c31d80431516022c55387e50d6a0a8c55181210d5e0aa47b78191055a056c3c488110d2e219c28f83e31cce406a154c6b50c7602040418929008224bc4ee87a30f3e219c3838c170cc2147c5b042a38e46022e045859b15461f7c5478a9105522abc3f482a28553166c551886710ea21cc4348a87152e2aac2dc872d24990a8e31d82a2811718ec0458aaf0fd20a8e00387dd155606364cd87da8117010c54586b1065a050c01e8061007e017c01d81692c76020403e808b15461d0480d89dd13b201044838f6f03224334156815b066629fc3f682a28117001c3ee8a9115561cb42bd92e880871d7419685f900860aa455384170bf2061c1968043055218ec35b86971d7e1cf4748876b0ece2abc66d815b0ed22a9c29b818d10ce21d40458a871556046c1a48c54831b14dc0a1818d0bc22a4c714839c831b020403e883b141e01040c682ad056206945434537952e21cc2ed8c950a6d010e35b863b02861e9455387e50d2e010c00347a595461adc31d86ad0b361d74040807d0d2e1a440ad873d0322562c80d45f9800e17e435b832d0c7605a41ee8fa11ce6452c3d28aa714c6152c14385148f4b3e8438385f915460ff41968143007a018401f805f007605a4b1d808101061ab43d487b3008227743d2859b90fa222c444859b15551ece040807d1ede064415682b102b629fc54388ab05451ea67d08707154602043e887e924fa2abc54b82710bb6395a2fcc7b3154e0aa60548aab13221adc15485f90f523e823d9c417000d1b06289868d81de025a20bc63b188e0e72045c4dd10ce21a44408aaf150e1fa43b38909082e022a2cdca87144a2a5a1d3c88710de29e2196c169065a2a9c3d983a7051e0a4415682c505fa2a1cadb89551bca1a321d3c32d154e1ecc3f2859b0a3e0e9c162908d10222c7c3608a8a874f05a407e8aa3074e279446e8a87055e56dc17e8b488f6703f45518af315561ecc54388ff90f2223c53c47b3864e52f22cdc32d154e05a42cd868d874e03f455143a78f1604841d3459b81320cb455387e500fa01fc4ee88ff01720ab4157828b14fe2a1c61283850f110e9e04080830f42406c383869d1ef90cb6196839d8fba2aaa196c32d0b36219c1ce8a87064e001c052857b074d166e346832d0a66166a34cc2fd064e56dc543468d855a0ac41458327150d166e31d809900fa01fc64087f51b5e1ab40038a8b188e2a8a196c533056a166c3ee8aab215a0a4454382fd065a0cbcadb895318f61fd46d7869d151618ec5d9459b873a2a1c3d9828e873b2204555888d11162a5c4d28aa282d30e7455581870d1a1a642cd8a5f0cde020404187e5058a0b9407e911110222a8c28f8b53135a) (q (ReplayFast.packedGroup 6 0x17fcae9860509e202942d88b7f2c5e1fe428745ff8a522b5452a8d250e7a17fa31bc7e70c122b5c0038b7b15a23f643f1814b0fa61f3c3a88d890d52574c55946098fce17a456e80070a921f4474987cf0c0b1b1c2fcc9251e8d17a600387e71fb21f8c0a587e50fa21f3c4358b7b15a2368456b85491d263d2c0ac8fa915aa15dc6c28db91b1a57e421789791072081c0fd806d27561f8c3f387d30f9e412c98491668b671aa462b45778b4a01ea2b7c7c92492096a068c0d1025e2fec09acad7159e223c4438add01522b82068c13529521fac068413584d204d4433829d27ba52a4399801b1c01034656b80d115bd1536193907119460ea61d4820120e1139e7b18636882f05645328666879f56b441982571c450e4e3558d0a869326ac301424789ce24a210ac6650cd21f5c320863f124a2214148418582ae0b0c12c86cb036a043428b8038821b0b0c365815704b206d4907872f021a19a2067c72f1d05022e7c581551c45020e458863d010e57ac3e184d522061bf2040d001164101fe0ea81cd019e0314228805c80c322b4779800680bf2cdc0548b388087017c36186430ee2010c53b912701c61f9443390af130e3bec1c9862680bf1b0c3218771008629dc57087710c8629dc00d8ad501c61b0c3b891270c8629dc3f2869107c6006c3298acf15ae163408a852d0c0e15dc4d640438fca1a442b78748807f190c3f287710d261a4400d87db1d821bc470386ff007b016c292403b960258dc5a1401d806600744984033842a2a4c0218aa7010201ec0198549082d00ce0218aa701020854549807b06922aac6ef84e9048e017c01e8061007600fc550803314f601fc0418a97079e14b477a8c93011626a454f890714321cf43a38aa3030a2a1c19b8a7f15061f9c4b6421586922aac123805f007a018401d803f01022a840218aa7006629ec03f8215152e16342968a7f14162a2c9018006842b010c553821500862a9c20bc03314f6338453f434980862a9c20b8a93000e0d8c4538a97079e377c0548aa3048e017c01e8061007600fc0408aa1006629ec2968ef514fe26bc1a492030d422a2a20bc007048e017c01e8061007600fc0408aa100862a9c0198a7b0a9a2abc3f180e311222a5c83d852d1516405c20b454d800e010c55380a91546091c02f803d00c200ec01f8081154200cc53d8fa91516480c53f424780be00f4030803b007e02045508043154e091c55580a9154623fc543854d155e21dc54b900d2c7600cc53d8e2515164f3454985e1179915360198a7b00862a9c1238aab01522a8c47f8a87074f0b244fb424780862a9c0198a7b074e2bcc5438aa305921b541238a9710da4da4557424780862a9c0198a7b074e2a1c5798aa30daa0b2440980068103010c553803314f61f942a685b301022aac1d38521150d02062a688670102010c553803314f602a41238aa310f22a1a2d9c54d010220d40198a7b00862a9c36187e5152e290443682c900f22aaa2a6c081006629ec0218aa70d861f945f7851f0a9a2a5c0458333247629fa2a6c043154e00cc53d80fd0fca1b0c5f7854d0a921d7a045c07f01060f3c4f08c6c810300cc53d8043154e1b0c3f28aaf01022aac448880d058229fa040caaf00862a9c04593210101022e0218aa700660b1c53d40819bbe010c5538aaf01c62a5c2c68aa3010226442d98043154e00cc53d86c314c600e40058a7e8103022c0218aa701c62a5c0198a7b0102018402f803f0076020c01e873d0ee258ec38487a113c6338ca66851f1c3116ce5578043154e00cc8938a7a8117010c55380e3152e00cc53d808b224e2a1a045c043154e23fc443808a813f1cb460f809e805b1f54016459b8af6144c1ef83d720c2267a29ec29f24b907d644f89891a6a1db40fa4537853e3e22295c8210a25145e368815705161f5c51793ba8193032402e4417952e174c77a4043808629fa207c07d000d0f3e2e985db1bbd010e003803314f6010c03ec2b90da22942021c03314f648dc5458533008600cc53d807d00c2017c01f807f007600f455086a52a4625cc48280b901320982021c0430fba2aac53f803314f6055c15443499bca25bc1a4901a873b1cdc16e43498e7a00cc53d807d01061d043a38a9f153605cc3f686430d3631741f186c508262a2a0c8c6d11d59010e1598a868067064455382b503222a9c0198349073900ce019805f007a018401d803f00862a840c88aa70d4e2a8c4388747203627744ec8d5718f6241c3fa91650a2e19d21a4c349134a2a5a1a4c03300be00f4030803b007e010c5508191154e1a9c4398349189627c429587f4869300cc0c88aa710e6017c01e8061007600fc0218aa10d4e3dbc0a18a7f05522a1c1a48699063a253c5418907066e1e546088a93173a2a7a1a4c05f007a018401d803f00862a8403e8191154e1a9c53f82651ede050c019887300fe0a4404c854319021fd2154c265064e4af2019caaf00662a8c1548aab065b224c399800685530644337403383222a9c1ce8aaf02262abc54b8033150e225c0c88aa71112017c01e8061007600fc0218aa10d4e020404191bd064e150c2c3882b299a1c1c51e403383222a9c54b8889055200cc53f42a983222a9c158805f007a018401d803f00862a843538083189601044aa89dd0d322e7c00387070af620c2019c191154e) (ReplayFast.packedGroup 6 0x8445ca81490fae2084042933d0b060a4457b884501760bf47a741c98fe2006c96d87dd000e16948c48b47223e056441f81492bf2283c5a8824f104231ec7c58293163a0ab429f86a50fe900a63f8801b25b61f740038333040a07240e7802927ee2b8415b8edb042e16b48c4815925e1085e3958211800e13a4afc8f4702b2196452389b300ba143424586171d7500a62748085004e11ac31e942f005200320e7c333000e13a40e7857d2312056485388212bf1073e199800727ee2b8415b84e90afa46243958416839307240e7420584ca2b820e7c01b0fba003c5ac87f125b6073c492947b16be1c1c199800709d2459450689c50dd206dc1029167010a012c2be42058fe2006c96d87dd001e073c492800727ee2b84108820500b6208a102c73b040a4bc2108c4870cbe4bc20e7c00700b202947f783d70cbe4eec999937b27ed07262e8801b000e13a43ee857d0b4a4b52011c467004507163a384931076283c5068d57138a19d424b8eae837319bc4c041a18e8e068450890cd0422085c530944283431d1c6f28bbb0f3a083c683418b840a081c007818b07ae4eec9d582908317169427485131b7220841278e72829b035428d41498c7657e2037c12100dd04fe8ed80a50b3504263f6892a819f055c15c80cf22b503ee3978668810b042404280e787be43a2042c0e701f604240e2928501aa0334042916703923cfa042c0fb0212071494280d5010a13a414c818881cf03ec08481c5250a035413381510515021607d8109038a4a1406a80cd04ce009c2748085027e191c3ed8149029a4c04148828b00ee12d4258850901ce1a544c6838707163a64a1e81a081cf191c2748e2f0d125204073414d825e0534098805d22ce121c11f8341031617c40064149829206e209fc0fb0212071494280d509d2006c3f78188810b03ec08481c5250a035400d80cd04ce13a409f81cf22ce17140c48077004e021400d87cf0fde4c240a6805d07b2121c2008342827f099c01384e9003600341b3904b096a12c472e81c9027e01743ed84870fde0d0e0c586948213042427480fb0a5607168c485ad0ada0c641e3410981f604242f384ad038a0d0c8c485ad0ada0f1e9c1882700d90d0e27480fb1a861ecc0bbc15102ed071608485e709d20c648c485131a860a240bbc9b30cc90426013800d01f613a413387db00364c6c2d2851300da073c0a0817502ee1fba07dc01b04ce009c27480fb0ba218fc3ed83d71fde3af400681091d864c6c0e2900916ca2d5c5848b1b07a60f1c22a8343080a01743308dc115221c1c5638b5d0d5e58021e9c2670af2113c31241c5804e0f5c2748ebd04ce1f6c00681091fde006c98d9009038a4fa412784051c860f1a0e2c3d71fde006c3f78dc10596059402e8a910fba0682084c31104ce13a400d834129ae11ac8b380cd038a088402e83d30a1a4c6c30c861b074903ee133802701f6042422f91890ae6115222fc267278a4f7c18c800d203e0d42084c26709d204242be918908ab13a431f83d71ce6153c3ed83438d0e093a084c0fb04ce009c27490fb08aa15cc22789bb078a407c9e290e90fb6459c1a0801b0fde05946e082ca81f7099c01384e923a6161418c94d721f501be0378b56804f034c03a84e902120d0c0138e870fca416417d87cf23123ef407d845f073e11f409895f881f7034c17a905908a6426c07d805c804f1ec40138ba1294207348c447b1802e04241a180d31bf10426069807309d209ac0c487b12312474c7de81090f6a144c3f2844f08b601740ec80f721251f960c487ff073d1ed627483d70ffe4a123d8c26b01a613a43da83d71d0e1ffc3d890588f6b034c3da826720b11ed600d826b01a601d4274810919961ed435a86c7097654c48d987fc8687034c1a983430212332c3f291d28f6b01d473987b50c7e1ff23f2c5ad270605648ad82cb0a1620842d086648fc718fc3208ac28f6733e406a85828e1f1c4438785a88f532d1474e85d300362ce23d2c167022e1a5a3d0c7a1157a2b045628fa915711e86562886b159100ce019893c8f3f00cc46a478f80662e3233ec0330cf91de60198af0860f00cc18346bf80661afa2a9c0330aa5000e01980028ed700cc46d476380663d5a3aec033221d1d2601989748e8300cc93347338066430a391c03320c51bc60198ede8d8b00cc7d6469980662e2a34bc03311e119be01988c680cb00cc03246378066234a304c03311d1012601980488bff00cc47245e98066238a2d4c03311c10d8e0198ef0862f2b94580426b8fce1f943e987d10f9e17a4570831704d601ec0588363266256ca135c7e302961f9c2f48ae101522b741358e6b10ee289456b426b8fce1f8c0a58ad50bc23f642f48ae101522b743f28a6d141e12846ab85ff15ae229c1358ad107da1a84a6185a9181a2b4a2ffc7e715aa17a457080a90fc6052c2f087e514da283c2508fd914d609ac56843178fce17a457087e3029602a456e85ff10ce39ac43b831714362b5a2ffc7e70bd22b840548add1fb21f8c0a5800716f60c7c5688ad70ca64eca2f4c7e70c12194c56b85e915ba001c3f1814b1fb21f943e78b7b15a214a431b8adb010e17fc672876315aa1bf4692858d087646e44c745ff8fca1f9c31b8adb010e17a456e95eb000e2dec56886c70c122b5c7ec87e302961f4c3e887cf1e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad46d789eb13e227146f286e927da1e7410682b712e2073c57b42638fba0d0400382630e0e105c22a854708d61a7432d86c90d6e1b445af8b51025a2c9c01b8b590a664cbc4f88de517762b849f68d7b25e20f8c3264455882e098c38387dd068200a42ac8b4708aa11ac34e86c90d6e1b440968b2716b2525c5a88b5f13e227a46f28bbb120e4fb45d1880115c2056c1ba446b800e0f7422f8511104239a222ac3410fba2d1c20b8263000e0f7401485590a3e201c22a937d00fa2b2423581d109261a74356845f16be144c0528924892700dc38383dd265e27c44f489f31bca0674671927f0c160f8c25c84330d921adc9f6812d164d11ae3ee8ac90fe2099400382b71db641ac4928b5916be1ab499789e9120e1dfc63b92da88bf001c3ea80a302a2199222ac0290ab20d043ee8007100e105c131843b0b0e122428384f90096172c07784550fba2d1c00381d113fe2b844d6826509420a4493f815106cf0f8c1b344558fba0d04210c2f915c1105e13187dd0682001c1ee87f1082e107c28985110096151c9ee82f926f9107e00383dd0faa1f6405181510cca0a44364804b2536151c28a441790ce001c0528821124a492c9b0929b0a8e105c3e887d9014614045b9912b02a23b2c1fc84d10019105e0038547104239a46f5865b0b6e0e2e9788ae084c70d0400383dd0fe200a42ac826307160fa41e68235814a208411a805c87d3001c1e9c7d523da028a1e6c38b000e0f7428985110a8e4a6c2e58dd301de1f5c31f8641012d0e2e433800706863e841ee805b07161f3c3ea863f1042144c2db848125364bb49ee80370d9210cc75c8cb88717001c1ee8dd30cce4a6c0a885471f4a028c28642638fba0d040038fa116a20d0c56486a70052156421d826300b2016c1e6815101460e2c410806d0a32153c29983e308424cbc7a589e9168e067493f438b8fba001c1a183dd0ab20f340a880a31f422d4456486a70a2614442c385b70a3e2d1c403932f13d627a449b819d0ac649fc9be80bb07150f363ee80071f422d441a18ac90d4e0f743338f8b0faa208493a864f0a26151c2c38b47100e1e041c9cae1056e2b9a131c341000e0f74014843b04c60e4c33383c78fae208414843938fba001c7d08b5106862b2435383dd02b2054402e80a3014a29c4289851f0a8e03bc5a3932f13d2067493f937d07170f8c13283678a9e025a131c7dd0682001c1a18ac907ba43a490782630d92374c7c587d510424324289434382ae1b447c542638682001c3ee8fa116a23a045af920f161643a457b82fd07ba1024529802908760d9c5ac8b27088210f41a185fd07160e4c4a9895112aa355c4e28de51ffa098c54a87410dc60b6a1c9d20f1616091415882fd03a20dfa1c5c245056224fc4a0893518f637944a887f5151a18041bf434380520d043ee8b59087e11040038b511d022d7c529834313ba355c1b18ba2870f06dc0a04343964e2d645af824516a22a541a186e3066a4a1c0b08d5711d50d9e31e90ab0ccd0d0e5af8b59164e10fc21e8a8d0cde40721a0c0070876052609f857b02910cf63f88f72813b15ec04e42d595961e5455a409d813a20ca14cc6c91f150a4e24c84971b7908fe31e86fc842f05e4153409d988a001c4cd80a5013908461ef848a840b06f40e7c1bf0f1d05de0b582a68293001c97483df039d00a60a48029087605dc0e7c007133615ec2868513014a20847a3866702b20544144805d00da20cc245854f0f7a107c31584a509c905de0148149000e15eca304149805204fe003857b1336226a04ec13f0cbe144a014c7dd0fe210ec0038b3b003613a40a481770052492c76189251fde3a4c1eb865f27762f9a014c7dd000e1fc40bb843b005205240e784e91bd62c742a28039001e2d64383801b25b6081441e8a0f141a284450a84a118f627146f288dd0dd202745af86ab265e27b43ce81570b420ab4732409d836e1f7400387f1039e13a46f58b1d0a8a003c5ac801b25b61e2c49287310e5e02947f78d9707ae197c57b93bb051e0fa40de81bb05224dec156866f05fa2c2c6d78939013a0dda102c00f16b2006c21d8205000d05de21d80290292073c3ee800f16b21fc400d92db000e447c0bb8205a8f61b94492872f014a3fbc1eb865f27764ccc1488af705fa03b416a8581126a17443d741778fe2006c96d911f0fba2d1c0e7800f16b21c1c003883d141e28345088a15094227146f288dd0dd206dc0bb89250e621cbc0528fef1b2e0f5c32f8af727760a3c148937b055a0bf45548b0a82ef1fc400d92db223e1f745a3800709d22d7c1c98b1d1f120f744d9851f0a264b549be88210a3a01f40bb89fd07c600dc1e6806c839f1f740078b590e0e1fc400d92db000e169424485b123122d1c88f892516be51ec8668a111bca07241c98b1d07ba26cc4fe41c9800e1f5c4108bc4829300a4003801b0fba05242d292d5039105260a4800709d215f20a4c0290fba1fc400385d10392073c0a481571592081410b80a51042084210bc7f100364b6c00384e90fba143c85d851f07ba0f7c1eb8b1d00ba4eec76d8ec3161620fc1588d6e840b05440038279050e42ec1ef83d7067a01720a4c00709d22e540a495f9010a093c3eb863f0c82208483f86690b060a445f381390661073e01485d103921fc400d92db000e13a43ee805702b2) (ReplayFast.packedGroup 6 0x4462a5846a8053055c2f182c71b82142449d4003800e1f741a08263163a000c35886ab15922d7c1b18ae080070d043ee8ae1041e0d043ee8263163a04ac014800302222d7c5858b470a7e074415987f513e6338c008855b0df104461a087dd0052098c095820f00062c2c58e8b470a7e001c1b18ac905621fd44f4819d02221fac1d8cb1d168e14fc2ac8807280a49fc3b383e302a504461a087dd04c62c740958b470a7e083c01480031616001c3f8836315920ac43fa89f319c631fc4f489070ab213d496d8d41043a20ec24c866f11f22d1c0e880350222007a1b1c6cb057b0ae452840038fe2099400382b71db6066400192210146155c576419999124bc2001c7dd168e2c742ac84630332243c63b87dd16be1fc41b582650ab24b6c00182bd0d01000e3ee8007163a14fc52984f51592525c01a89f113d237944b789071f5e39c42ee8c2f12c21b14001419980b61f74003882104ca0adc76d892515223b3c3368b5102862b24a4b819913d21fac0ce8d412355083e09583410fe24bb49ee8c77041d07a61328007056e3b6c492837504c20be49108195241e028c2898a9109020b7c0bf4195800e0f7c1eb920f00ba4eecb1e412b86821f740958ae082df001c3ec8501178a0fa2095c12b06821fc40b787f1068209943ee812b03d22b243f982630876001c1b183b1056e3b6c02e83df03290ec63f887dd068204ac4338ec306d21dbc3b683f92a290e2e00381e10a250d8e1328867163a001c02d805702b21cc49788f551d862d4401a836307920e2c1d887c92a7e142c284905087632c7425c84d5082a25a40ce83931db221821c9c35b0dd50e2e39e8b1d23ce03021b1c00703c20fa428985110c1e0da43b6951483d30d043f88007041e0ae452886cb02df492c63b93608257001c095816f07be0f5c1a087dd000e098c01c815703d20294036805d041e50cc15c821582d653ca107c34126f905be1a087dd0256055c003816f0cce20840f4c26115c105be1a087dd087604ac0b78b5f1b822d441318b1d005215640968b5914622eec4f887dd000e1a045be8ae118ee2b9a0b7c157000e1b2c0f0866908be0854025851282570d043ee8263163a294c014843b000e2b24095816f0a5e07840f487310e363e945ac8513088210fc051845f265e049c35989f116a22eec943878e83d3001c3ee852f15920fa428985111f4a188c3108159265e199c7aa89f10fae2d445dd953f1b5616ca0cac72f0b6e06520f0c007014a2084492866702b23e9402e819589b6122a0b7c12b0fba0d045648263163a001c1e483d7032a05bc052806d265e24940a889f11eaa25bc5a891e71f8105be095819506821f7400383d727760f7c1e4878b04c62b242fe8b1d265e00d415a89f113ea312c4b788dd1eb23f04232848f099a26044c2816f26664dec57b8b0b03c21cc47aa92b083c3294c02e80df009219bc19a81e882df1f745648b1d028605bc540820f0cdd06561a087dd04c614bc58e412b8fba0d041318b1d0a5e0d043ee8007032a0f5c9dd83df079210ec1318b1d15922d7c09583630932294c0f0806d265e049c01a82b513e2312c4b782131f820ec43c741e18fba001c49d933326f60a441568af716160bf46d7824513e227d4625896f11ba499419a8697022e00d47e08f350ce6353a0cac3410fba098c58e852f265e1fc43ee834104c610ec58e8ac916be04ac1b181cf000e14bc01489f118960e2c49d8341055a001c3ee87f104c62c7424c8b5f159200d410983931502065409486990d2e245408b802103c23e94289845f0db619ac0b3439386821f74003824507250e2e4f8896f189612645af8ac9163a294c27a80a520d600d415a8b59042610f439f86990d2e258408b8e710f263cd21b1c007028605640a88fa50146151401a82b513da27c4625896f15021e4c1c5412b86821f745af8ac904c62c7421d800702560d8c0a1815902a23e940518545006a0ad44f689f1189625bc54087970717105420983c907c6144c2a7806c86c71c1c13187f1000e073c1ef87f106821f7400382630e0e073c1eb93bb07160d043ee8b5f15922c2c15880070fe2098c38381cf07ae2c741b186630db6105c7b88dae882f1c1c1a080290fba1fc421d89e9120e105c5ac846d220a4b6a20bc9f318fe27c462582b108d20d043ee8263163a294c3f880070e1a1b8c20b809900da3dc40938035230202e4010810f122e17fa20bc9eb126a0ac43ee834114a600a4999829115ee0bf439482db017a154a1b1c3410fba0ac41318b1d14a600a431e863b16b22d44220843f06c626c4106cbbb13e227b20e7c6671fe219a2095c7dd06822b241318b1d0876001c0958b590c7a073c106852f0cce3d6c83587251f4a029449d8513055a1f646d7937b092a27c2106c7dd0c7a2c743f8800707be083439384f127ce1b6c57b846d25b60e2c585908727d908363ee800707ae4eec1ef8ac900ba029449d937b055a4fb4297895f13b9073e1a087dd02562d645af8263163a10ec003815902a23e940518545265e27c46f293ed0f3612e40e783df07ae483c0368420839f001c28980a520d6122c02e412b86821f745af8263163a294c0148441087e073c0a1854502de4cbc4f589f1138a3794374879d041a04ac3c741cf8fba0d041318029087e110457087dd16be2b2458e8a530a8a)) (q (ReplayFast.packedGroup 6 0x2b1c01f86b70aae18ec02780070fa21f6405184eb09d213ec27c84fd02a2488459c83e905220ab43838adf0cfe0adc0a08b09048a07ec0ed82e12805076e0db8b6315622c2417e8207000e13ac3e88af5262e1cec379824b03b6380a0fdcb6315622c245ae863b16ca22ec537873d00de32ec9c594572b7a488ca57419580da143a01fc43b029200fa082c643092900fe01f802b0006001c31d86b90d662b1c5ae82790fa21f640518151020a0654147937b05224ccc1568b0926c20b2c17e8af5048a19fc0a081b70556076e1998fb706ed0416001800709d22ce405187d90fa200ac35c8ac70d6618ec02780a50a060fa4383906b16ae110421f81fb00b62b7c33f814116ae2ce40938b5d149e1e3c15382ab04161d1414282b7020a076c5849361193229bc5b241fb8c76001c02e81fb028219fc56f4279800600fc1c04195800e0f7c28a848907d100fe35a802a805b3b8c07190ae80570d040ca84210876001c31d80fd00521154016851f0a92117c3ed8e6f2b02310c9dd803107ae0f8c7398665104609e414087890a26452c015814b0ee200fc1cd8704805703f421d8835117e3bac01588d9091d117e00384fb08bd00b6003819500520444210863b08aa1c1c07e8341009e10ec40588111c5a219c16284990fb2028c274802d08be04bc1ef850326660a44103873b24121cf43b8814b159e2b745598a6f15a9126600387db277609ec5c041118222001a24bc8bf2b2d12563b9870489273e54570448f82964a7c41d446588d2181a0f4c7410ac5065621d8149000610840038b630c761154383819503d21f6c22f83dd072e2b7a0f4c003161218ec21d80070fb2099c9dd8af50a9e0f5c1f18e730cca09e41408aed0a26147c2c38fa50f524ef428e89ef1a4d0656210863b0876001c23287d927760f5c332827905022bb4289819503d1119600387db0146117c281815107be4dea22ac0070cc619840a883d7014628d20cac0071f4a16ec739850b03291086001826b1e0d07a60d48556809f0d0402741498292001a095c26b0bee00349df949e81872ec4305404f8d3a001c22a82bd009e1154132869d0006001c563812b16361abc3548b5d169e2a443f6863b2c120174052839703d23e9428983d71e2205e40bd80c325423a4426a8e7502a63e6412d8e270cbe0a440768b9a872f1fb40518179005907a60038a910c76582402e80a50fda09940f483d708423d540a880c325423a4403b81532446389c3e1825b072e0be2210c007152218ecb04805d014a099432f938f269107a62ab84208257000c0278ac708aa1a7400383dd08be00dc09580a5104214644928b5d0d46310c5a7412b8006013c003812b0d3a11ac2a38b450f52147c1ee845f08aa0994289858708ca05640a89189167203bc7d08661079a2d3c3e7863d0c7e1a8c5ab8b5d08d2181c301811509722c2421982b703d20f8c52b92da88d326ac49b83e50ac503be2c38003168a099421d80070096122417c85cb16124ef407781150c0e26b425083670a39119600383dd08be144c7c5804b05211156001804f15bd108e0018ade81f70f7c07d404f800e09ac0278029058e2e5c5868614870b09ac2a483ca821709ac1648ca10072310401495072c45013e095869d0876001c085851f0a9615240278423082a587401582e502960b148ab8e6304d6001c2ed8a19141e128428e83e30a9e3a940368c25070a0be2015c007058a455c051863b04d61cf4015869312f2525402b8a66884709ac600404f800e042c2a4854b0256013c5588463110e2afc07e8180809f001c085854b08aa013c232961d091e587431d826b000e2ae456284690845123e31d80070a9609ac158846984ca34844914465800e22642a5869d01fa41245598ad90d522b42231cafb08ca2ada22ac10b025610ec231845488cb1aa407e8b0288c7001c28f854b0a92118c34e80fd0302176c23294510942283c43d940b0e7a021c11f446581fa316a0c0c1811625118e1358ab7157e2ae407e81150bb62b0455983ed14920aec1328abd14ae13a4acc95ec88ab20d400385490d3a22fc8248ab3000e1a742a58549106a22fc82482b185622b42085c69d08d6042c34e8e2d15a22acc34e826b1c5a0f2c158c6af15b9042e34e82b1021638b456e8ad108471abc559441596262afc3578b4282170ac407e810b16262afc0c0c6a9167d042e00382b1082a0f5c34e826b1c5a03f470a810b101622cc1ef88670302208432b9333285a2b444798ad8830309ac34e880b10ce22cc70a8e2d277606040038605014a108c287938f01de054404b4423800e181405280fd0216028c7f1815102823c5c9998291036e502c065942d05fa24420c0c0fd000e042c88681810c0a02949c793330a1e032c7f18eb3141e12845688ad723562b6220ac69d04d6204420a8421800e117c2888a71082f20842fc44158d3a001cb0e8cab08be0a1c28842b18d3a11aa095c69d00062d8c0958b510562202456486a908d62c72158c00316c604ac5a880070a96152458e91e70d521a845648b5f15c209acb1b8b47000e0b0451c8b67296a4b54479833327ee470c13680a3184e295c5ac426386c6588a095c00302562d8a0d7c201035d066e31d826b264222643b3819b02a61294313420f80ae108c0fe8bde82571a7400380fd16be00a456486af163a) (ReplayFast.packedGroup 6 0xcc48d388be8657000c15d826b101e219c00380a50242005c015823f08060d04027843b01c642340a585c906621e845fd815b189e0ccc6e693e1096e28442e88de5258a34ecb0942ff800e0b04586429380061b1c135824f057605447d3428188be16d2127c0030576001c0018b0d00563ecc001423f8222000a105c3dd086a10e425283c120ca39a2088c6cd022107ee44c8bcf1ace129c92041e184d6099c0ea8922839f09ac4ad41c989760d920d5c60913a61c5a0d0cb110ba62c4a0c9c8a906562fd20b7c26b01c6225444880a90256324417f41499582409c56c40f3813a001a056cbf7188a170c634408b8da2170c622808a8157028c28940898e8e29ba042c2af22c5000e0018adf0112000c21d814916c602140158b4f000e09940558b451dce02b4079816f07d21ea453487070326145449d82910aae0adc17e841f170e2c220c9c3e90e0e001c53480030f522d1402780a509fa24948358b5d1ff62d5c39f8bcd1b7a2c6c1f1807d006e10c425c89de82df000c01580850876052404480ab015a03cc0038b6316722d3c527804f0a26143405288210a3e199c2608d430f521c1c492906b16ca4bb403e8b5d16ae252c0d08ac71ad6057c39140f3800e2d8c7738b4516722d3c1ee83df16362f5c9788b0927ba28da056c003010a2ce40158b4f009e001c0a880a3015a0f740b740ad81e6001c0a880a302b202ac044843b0a26143441080ad00da246c33040f3800e054405180ab0112000c0158b4f009e10ec32d865f0caa144c28684c1014a01b428f87a916ca25e4492854f27f63532055c0890006021459c802b169e013c21d80070156055c0a880a31bd605bc079819282df055c5638b1b006a0f2432b816e8327001c6f585130716208436d866081e7000c0448007015605440518deb163610ec0a48085167200ac5a7865f0caa0e2c2608b5d16ca492c7d440ab84ca022421d8149000600ac5a7804f000e02ac1ee807d0a8e37ac5638037085e11ac28a87d501460fa436480a50e0e41ac5ae8b570e7e03cc0338b0926c22a544ee89db1aae271433b86e902b60e1a079c0070a8e0a148aa864d09063ae42038e51073201d491c40ab800e099421d814900062c6c05580f304c20ae4a198363014a0bf40c98b5728c641341ef8df48327000c5ae8b630e12000c5ae8b1b16c6021459c802b169e013c7b983ed179a28c44a585d10ab626e496d955318764d8440f40f380062c6c0558265011200ac5a7804f0876001c563819303f6199c3328b570db6078449287b90f4e1edc28a829101e618d41b4851f0ba24ce45b2419380062c6c00380350156099421d8149010a2ce40158b4f009e0f241ef92f1161205bc2818f7305224ccc1f6820b08220bf457a8b5712d625a449a8beb033a315c64f873d0abe532c382416f963613045b28f731a4a0fb453e40ab8006001c044843b02921f5431e882124ea2d5c2898261056e0f24563820b1611022621d81490006021459c802b169e013c00384f50112108c13280ab271e03bc2fe85b71f4a06640b78f5b16122d5c220843f087a064c58d81ab1042072428882612a7e073c28f86230c422b1c3c587c9006a082c1f6873d004641a44b18983099906ae3338665124a480436d41938006108c13280ab271e001c01580850876052404480ef0b6e06645848fa51eb605bc59c8b4f009e093c2a38ac708d62da4364866709822d749b0870716ca2f9453740ef800e09949c7858716722d142e5848907d2199c334863f0c82208493a8b69056e147c58493dd022a1ea423240ab88460224003815902a23e9405180ab015a37ea049c0770eda024a056c0070146000c0428b3900562d3c027843b014a20840368bd700ba13042a78b6507c610144a58a9d16ad02ae0038151014605647d28423000600ac5a7804f08761ea405580a5104201b4534805d098206ac2a78b6516ba0f8c3a38dbc8157001c0ac8fa50006055c0a880890f522d140518ac7084609942c3843b02922d8c042802b169e144428f80ef079a02ac0af8161000600ac5a7804f0526021459c8a4f08761e3c39184411b7a2d5c39e823e8157000c00380a30a22147c0a18085167200ac5a7804f08760a0452c83e30a9e11a404b8607017602b40558563032601144d14281800e028c027843b131e264c49b8bbb0ac619e405d8366849f001c368834302ae199402583c683f718f43338f5d0cc90226001843b0292021400383c907ba0f7c1eb84ff0a162c6c9dd81fb271e32cc148805d0b962c2402581f901122b7c001863d16ae2c6c21d814904c22b1c105c00316c6021459c802b169e013c1f68531136e3f044a58b5d12d24b6c44f8beb1a6e0da2044c43b0292000c0428b3900562d3c027896716ae2b7c2608b651d8602220fdc00709fe0f5c9dd850b07be05640a8868d00b90216001802b169e001c00d824f16ca0d045b180850b4a16c48c485ad168a0564105827903f6249402581c913fa2ba445241fb82b2013c00180071f1607ea13cc00f1729082e00d8b650e8e1d445ae8b9d16ad07ee6c48b1a810b0d04001801b16ca00ac127800709d22d3c027843b0afa1744042907f27fa147c28983dd1636076c99c8b5683b718f400790ab17290216274857d20be021401fc63d12f100ae01586b5087605240018381000600ac3598b5d0d72))) (q (q (ReplayFast.packedGroup 6 0x194c15d826b062a194c1b38815003622fc17184e919ea204404b813b05fd025e13684e90ba20bbc66585850a0e0f1404b42ef84da0354322916085c70c542748cf504da009c13585d10daa0b049018c85007210d415282e305de1f8a21ac4e90b0a474c2518a7488630fa459f442387d22afa210c3370723000c1c84419801e10621b3c3672092194a20fcb4107d3176c2e9814b0036017a1e7c26b07d20c521b3c367079e176c0a543e989d2406461343cf86ce006c2e9805e86cf0c5c1b386c70d3a09ac40a85d116861ad459f83cf1dd60c5411386cf09d22c4c55f89b71682309c0439018879f17441738ad686cf17441b38eeb0d6a03a21b3c6b5167e174433586c71686000c0888b130f5a2d041b38652879b20541e683cf15621b1c433904902690f3e1e683cf10ce0dcc32943cf879a0f3c40a86c7253d0f3e1e688670ba2527c1a58652879b1f743d443c7864e247441843c18fe229a21d7c86710550e6e2e18c828717219c66493dc86bf1f54287431f8b2a165c2f442a387fa134c21b414f985a2b52079c26b1ae102e68d380ca80bf001c079805f15fe22d459888a916762274459822701721ad437a40b981e6017c57f88a91166227445a822716222cc459b8b3b02961bd431d810b157a0e3c59a8979064a02940538ad4813339cc33084390132330c39d40998cc210e421a87251fa5017e02f81111621017e204831f00720d7c02f82c7161a588a02fc0f300be052c44c8b3706be2ccc35080e316620c7c2a0811511222cec1358abd006a0abc0a785870546200c402842f27762b5497c89b71c2e2cd44b9890509de02e404c829285470c7c55e80f300be052c44c8b3701c62cc456a824785760a8c8ab81430146091c8c0435f80be052c0718b310a82102401c80f311322cdc263836b04d618ec35a8571157a00d41578305109e3d0218fc40901e6017c0a58899166e038c598889106d609ac5908bff0a6a06d455e814f11de2cca0dac593007206c20c9c73d2149017e0c98abd00be2cec079886714760abc0da88b1166e091418f8b330d461d1c1af899710760e2c625804112aa277482992fb0f463f7c38985e914510e2e0c98abd01e600dc0da831f070e2c4401a88b1166e2ccc3a3886706be20f419982af15aa1a8caf28d4e870f001c105c6cd0a96082a1afc0f310ce017c0c98abd055e06d44588b37063e2b5459987470d46091459d8a3b141e284450a80411aae379446e8ffd25f63f7c82987130c12246407988b1166e09ac01082bb230247e4588431f800e2b540da82238a920d7a0dac05f106a0dac07988bf01fa0dac079805f106a22fc363819318b62b520c9c193000d06c60ab86cf058e06c40da82230ae24404686923083271b3c15e8ad480bf0dac0798867114e2cc401783ef18da283c6ab81930d9e0b1c0ab805f2b76145a02fc6cf02ae3ddc59a826b0b9e02a43f8805f162228c459980290ebd064e079886706d600bc1f788a7166231b450a88dd0fe2017c8698abc81e72b540798387166503ce0c9814b15aa409c55e87f107162cec02f87ab16221abc0798aff10f20fb43a3831f01960fbc2549397166225ec59a431f95aa409c1c58b3b0f562c443f8805f157a03cc57f831f0b7a47445988f1f0b0e053a1c5cad5204e2f640c987ab04d6099415d8cad0f121bd459885492a99064e56a8193070f1ad4824419395aa093c8138abd01e62bfc59b824516661a8c0718b31111e064c09089f916221b34824419381c603cc135863d070e021c56a836703262164627436785ce240c1b343878c7a09ac35a838b0be5064e42e84f30df903ce1358c4101e6064c1c383f715a90e1e0c98b33070e2c4407980e316620dac59a8ad5160a0e0459b8d6516750e2e1768d00870f03cc3668e1d15a903ce1b580f3160a2cda079c0f315aa3c2c00340f38f16064c3f88b3101e62cec56a83730d9a1bd20c9cad5057e1e22079cb39032603ca1c0c0e301520d2c0e7436799be09ac42d81c9293d0d9613390a8868301dc03985f684e34cb413893ca813f18ec623809e865718ac31681ac80ab1494380868500a90c1e49b898e813f1cb44568a910d66307c04f83ce85030fb44a542538d9211aa127c89917b108fe1e48bc882cb2d4459f8ac126222c0a011c3af08ce094c01140c199c608ec183404f85760564874828a8057150443685db11e63a9c2674003847e0d04001826b0056013c003816515c22b6456880c1070a288456b8acf026a150408a8a2b000e0e141358a21026a2b5c0a5800711e636245248333285a1d4456a8a4d15b5030600380c101460594015823f0072000c1a08ae12c462acc5688ad908762b74127814b10d614c46d08dc71b2a2b5c2e88cf115a9093e00d80e305022b52060c165005608fc01c80032c462acc5688ad904d6013c003958109d22b541f6853101822b6c4a5814b049e038c56e828199da2b5a127c6c70501030611f816515a2000c13595810a6200ac56c83ed0c8200e4b118ab3009e10ec04386fd07d21cf41e480c082cb000c135802b0876093c320826f02ca021c4de86fd285e1c0c85581371e2e0bfc15f82ab039307243bb839285ff09bc1534293857648820b2c007000609ac1278c7509d209bc320834105fe0a4c15d815124420a2c05284fd0a06203c8a081650e0e4554241832b0a76) (ReplayFast.packedGroup 6 0x9ac15e8497057609948ab80fd22c105c65708237027a09acac74047827a010c0238b51048e05c45968f0b15c105c60238043044a1b1c57c813d163a2d44135852115921aa48f3817116ce40d4a61899309422eec50788450cf60ccc0ad95c6808f011c57040a7890a4412023c6b5057e0dcc7ca88b5008e04f458e8ac9168e1ad41358811121e18ec0218b670aa208fc1cb80a7083a111428980a520d5029e2828507088a012c0534171827a2c740218b67000e13a40c18b47046e00e41348b510c76124c4878ae102e22b2411f8cf5075908fe5af86af0a522d643bf8799141e08fc84e4171857e060c1358313231205c2134c007030604f4021824789260a6c5af4237827a010c36386b516be0a6c5a8418384d636340c14225916a3d4a0fdd207070d04f61f3813d15c1069e11488548087069c021826b000e152c0dac0b315c1069e36680428337276c4e280031d5d05ce097817e81ef1f54132801b1a1a0a3c07b931728ae0cc48aa877703f2471c38140438086576c0b9819b00860bc4570419b959205cc0718b47163a14a400d88070086066c5a894050d52264c5dd8ae12bce26840fd419b81c61d9c95f834103f505ce363804381c62d1c58e804315922d7c00d805f02e633b45a841738d6a010c5648b1d01c62d1c17280fd16162d7c0b9824715c105ce07e8b5f0d6a0b94585804315922c740718b47003609ac5ff8b2d0a6a15d2021c01b00862cb458e80e3168e14d45ff83a71616201c0b99405094226b48368d3f16bd05ce1d386cf033606d2021c3a70d9e038c0b982250c76066c021909d16be0db40d342258036038c4038b47163a15041d3822482e7006c0718807168e2c742a083a707ae05cc112d405094226b4112902715c105ce31d8172844b038c5a3801b00be219c44c874d16bd05ce367826b1e2205cc57041a781c62d1c58e84c70f1600b400d803903a2150440380c3046e34cc57041a5834e1552085c07306b2364a05fc63f076e198205cc2692309025e3979594808f05cc5e082a0801f001c023826b1442003c02388150ba2025c7758fe3044e02e405f822502164eec1eb8fef1ce6390c411410b844a02fc162826b017220448ab810b16fe3d1c13c806d0a0e14247398e431c9e160495a807500e60694202817d0f0909e616293eb051e012c32f90ba844b0b143eb882127d649d41918657216502fe13582670622525441093ea817309ac35a80e91c721944a4a4097808e37fc172854b0d3a1ad4007841f061e1c2409080030dce271c6ab83e9220d003e023826b0ba20894775800709d2003c13c863d079e1df451a4047812e017c05c858d008e27744a98317086a108c1b38eeb11320c3c122826b079a174405f881b02220abc1bb8415066633dc69d40bf886a108c18b809701720abc023895306ce3bac44c830f048a0f3440e83770666313c32940b987d20c5c1e680471402025c02f89dd133a254c21a842306ce3bac44c830f048a09ac51f80b90222105400380030aca02ec1579053017e207c6938d3b05fa032c09082671f36068631e84ee817f025c02f85df008e254c18b843508460d9c7758899061e09141e68715103218dc2d4837706fe242c3378335017d02e638981110342130c1864047812e3bac18b80b906ce025c7758899061e0c5c21a842300be0ac42e8826b05261cf44328333061218f421e80870dfa10ec2ef84310dfe1afc2e98a3f079a10fc22f8047086e25443b54437926e159400380bd086d117e21f82450bd238ac3898848887f091438a88491c550c2604b8eeb056218f421a85d1087a021c149873d0dfe06dc13588650666017c1b38899061e10c435f85d3147e0c5c2118245079a16442ae85950b2e17a41848e2b12a224d416c843783c2032a149c5d1012e3bac21a82b1087a021c02f85d30c7a355c1b388990526164421b8a09220d10f631e826b0d6a1dc493d856b1e1a30846f98e070dfa297438291ef1e0a48640be4437861e108c34e86a3082a25142184293812e017c2e982b10c7a3bac1b38899061e10d4211826b0ba20a4c34e86a3082a10c44a2877124f615ac61085bf23b20d740be4293862e10d421182af012e017c2e982b10c7a3bac6ab8317086a108c1b38899061e09141e68293017209ac1bb89511876207c383811108aa1ad488342938c7a3bac13585d1066649ec043865309824044a94812f0b7e0a4c281914085630d9c04b8eeb11320ac4187c30f16850ac604b805f056216342ad83cd062e0d9c04b8eeb113210d42118121083e1c2421b40b98172194a21bc6e70222271420a89db1a750ac620f8709062e10d4211824506ce025c775889902420f3400186e7139227140888a0313b6207ca2180b9056102661ee854b013110d621a86cf04d6001c15e8bf0885318f4043866281730c0c05c41b582ae1b0c1358bef0ae232ac0148429036910d62e88367012e3bac32983c58d86226416091f701ba00e46374097812e194a171c07b09d2546204bc2e3012e09ac2e883c501d22f721e2c01b06ce205407e88be85c70d9c40a801b117e1b5457740978ba20c5401384e90ca633d404b82e31a56321409d84af0b0a0bbe31f80d485c70d9c40a801b117e0c5404b8653004e3a442748cf50576214204bc31509d2194c67a8367102a006c45f82e3012e201435d8850812f)) (q (ReplayFast.packedGroup 6 0xe146008ad70ca62b3cad8811511be29244d488fd12d2017c303808f1f82161c8db4099805200c40038079004601ec568853115c62b8456c8d951b42017c56b84e90a9236146c681891d26208408c818b1e9501ee01b820a8047001c0188029006e008c1058ad0804701e457080e315ae006c56a858d000e13d40188ad900522acc51380350d52150432983ed14d6263c4c9893712de15845448fc100461aa401a83ed0a8229ac4c9896f15122eec267821b02be11043c74079800e00c456c80291566205405480c115ba2b5c03d8ad100f2006c6768ad480f7152c1ee857b1336143203cc81501822b5c568854101522b74571887700622b643298dc6806309ac01880c10fc22b4c2cf854915ba087484682788063194c08180790f1600c400d80a7159e01ec570812b01322b4a095cad515ae00a45598cf31ac226ac4da802f126e2374566856321a60b3c79940a786f600c603c878b020609ac0188ae1000e1ad4796809880631f8456980790f16040c03d881515c62b5c018807300522acc1358a270d6a18ec1138ad10d5e131c1c78adb058a25e48ab8b7f1d4a05f413382371842076c39e80a6820701e409a886715ae00c4014878b043a21dc5708ae3069e527c08182c50a9900c607e8add0062219c10e80c115ae21dc571812b0ef6325c2588f0c843b21ac4418ae301c62b5a018c00704ea00c41628a6280632b4413a826b00622b8435a8f2c806303f456e827504d607dc3298ad7098e1504162802915661abc01a8a270d6a18ec8ab82e500622b8c1f1841312d225bc6fe89071b0e26bc4ee821d16de1bc213ac0fd04ea09e613c8ad115ba1ad429880e301821f845698ae300522acc567826b04f62b543fd828f93ce284213dc02904d603043f08ad30a9220445598035102a038c56782452b6236e46c283c90e9e09ec5528949108250b44aa837684f303043f0878d15a509d607e8007013301ec5708add0132152c4cd925c81331ad45678ad7022a00a4559826b15a2150426389e7135e194c305407b95ae00a4ad88acf15ba00dc559826b102a1f8456986b50c76026456880350a82131c2ba83050b1a1cf402f849d09d21d5a03cc0fd15b900a60148ad1000e01e42a5853c805301ec03c8409005215442f14029805201e203dc07901821f8456985490bc501e61358bf115a601ec56a87e1018233cc03c8acf0d9e2b5c08a81350a722b84054826b11da00bc44889cb15c501e656987e101822b8413582c917e6425403c4135959e04d406080e310de2b8a134c26500d5093632194948407219c9ee829d2952001c1c5816303ff006c59c8b450b0e0e6c711820303fe30fc2e98b4f000615844ce84a123560a6458d41ff9c4607fc1cd8adf0fd60e4ca518bbc83c70d641ab800d0eda1c741268bbd095a078c380424d8e3a1f3c37f81e385c220aa0b7c72d1f961acc0ac834482930acc0f140c3856a3d7a00cc1571b463ab48908665090e4eec9e083d107ae00e48af95a1078e4daa008cb0300222c940718b3f0a72045400d87e116a222442d18b330b122d341358431039e181c19989b511ba0a548698ac080232c0c5a680e3167e006440a8891181a1eec3a58b15018600444d78de50c3a0522061c0e3167e22443dd8b150a82131c606811500362ccc52185870b16163c4148707086205bc061848d0eb900660718b3f00362ccc5a8858d01c62cfc5a8852d01c62cfc08a8019001e181a00ccb4d0fc22c944d689ab135e01046fe89c51bca00645a581210e12091e00186e68033038c59f863d010e2824a728b151582131c00c42418fa62dca0aac6c907ba151c26e823f0872055401b423f8d920f742a384dd1f4a14dc9ed4239856e136c26a88ab108507ee13581fb194106262a4826b0b4a36e427487b5085e062406a4237a53a0ef2119c0f90c71089644c826b0466093413a41b58a2e37041ed920e82e308a40bf414d85822b5a092c0f1024904f66af847f09c1048e4838a1e818308e402140a78a5a017c88289432062284c12080c0810713240248984808f09ac2a590768087020c0b880430a921ad413581b48087020c31d86b502e2011c585804316ce04f458e826b165a148c0918b5f005a029c0a6831515c232d41d69247024220f450889e715920b042ec9027227e553a0a6cae1027a2c74596852300862d9c81a8047024600b40539199141e128428e83e314222d7c04186b5161609ac5c289e71591029e0238123005a2d7c09e8b1d165a148c041863b0d6a2c2c0218b6704d60ccc9fb8ae11b5a25dc564805f206a279c4c98a11014e1472091c0fd01072b8409e8b5123ce05c4023804316ce2c740a693f701060e145af802d1b75020e112804316ce011c0a693f7027a2d448f38171163a2cb403d852300be17d441784a11dc6283c36380830e7a048a112c04316ce011c0a693f716a205c409e8b1d16b24cf411288b1070a409c03d8ac9206a4c0a112c13d23ce011c58e804316ce2d7c0169468829b04f458e8531008605c40a68b67206a011c112886717b23b8a0a6c26b00f636e42bb84e907ae1bec63a814c844b09b45a8804316ce09ac1128a0f1c9a2d646138b5100862d9c7268b5902e204f411b807b10761a0439e86c7010508de0b8813d00860e142748680844b2d4409e8b1d0307128464f4171808605c40238ae1046e) (q (ReplayFast.packedGroup 6 0x175c2c68815273252345098ce3043a0c2c5aa421d902a052c9cc805f2c3a085c2eb948d141e355c6898a111bca1e8498c8a992585085e40a939916862c045a08b3f157e1c2404441fb800e0d8c13586c703c209b415d942883c3013c35a933501fa205445f9048809f013c1118006809f2054003854919c209ac1e58f0b03f65874016805f029609b415d80b325f2029c090804f1f4a211c0a8828b01561c1c5fd87a102b617849628a6f2c25013e136805b009d029e003826d04d6021c0f08923014e0502105c0cb15e90796410816e839b052c5b2417d85aa2ada0b7c5130b360f7c32f92e8827f3b841338e330e3602ac37e807f0f2104d638d863d0dfe374c37e8d692501044e32591c480bf017c09a8b3b000e044c5758081863a138a02fc05f1672020457f82b3026a2cec0408aff00be2ce40898b31111a05bc19b817d027e24043fa413f827e09d4003869d04162af40ab8da31042166a0b7c05f167205bc0e641e39042195ca33416f83c62bac0b7906103ca001c3ea857b07be14aa0f2c1e315d605bc8308737042e0cbc17e8b3d00be2ce40898b3101022bfc44685430566045410e89f511ba2b541bc87eb06660cb459b81e5157a2fa46d1421d80be2ce40898b3101022bfc44687df0fea2c8434e8f46842f1f5c9dd827d04bd05be59e8db1166e07940b78abc83cb020457f805f16720acc0898b310a86223435687f513ea23744f98ce313e237940408aff02262cc408a805f1672150c4468a3b22323ccc199809b15aa182c54687eb0325078e089831d09c6001a0d9c63f0c5d06b63b088930e3a34640f1885d23aa0c843e78bc31d8906a63b0889310ba21843e487cf2946087426f4169912e44a43f48c9703c902b644b80ac829f13147f440f984ce309a040c05f1672073456a81a901f22cf40408b3500c22cdc0898b31029e017c59c8eeb02d227a448381ad16661fb48478c24835b27a4483874722c903e6089832701022cd41c491bd112e03e42164081810209040d4c1a90366085a0a7c05f1672044c598886710e62d6c4448b3d16762cdc19391bd24c6214c2e380f981f2053a040c11300be02045ad82591675020656a808118ee2cf2040c05f167207340898b310bb62b5402f8b3902d227a4483819d0efe06b441d8b3716661cf4359863b013e1fb434883e3010109660898b3100be2ce44448217993a2cda0d4cb3300be2ce40d4869f166d06a602f8b3916661a9c0d4416982262cc402f8b390a8604d43fa8b3b056a05a415441ad90e65572009c0ed002506863f6826f042d0656083810a830f1fa4322925707fe1a6a0b7c15728662b52089c05f16721f7c0ca816f167a017c59c87dd02262cea055d0e907be199c0a88289015505be0d68aff00be2ce443a827b02de06840c389f083432c4402f8b390d5609620c3cc4b15aa0a6c3f6866b035a2bfc0b78187048a09ec588805f16721aac3c58b2110ea27a4483899705620ccc1f7826d053a1cf45958ee103410a760d6805f16722bfc13d8b1110ea05bc3558187048a0a6c3358c4b13d2241c4cb8de5151a12f414e42b198e60a7634b811726890a6e0b781ad15fe017c59c887504f62ccc3a3829d13e227a4483883b17760a6c41e429d9622017c59c86ab10ea096214dc16f16661d1c0c3805f167209ec58886ab1ffa06b457f8339147637945468a29009a23220c3c27b1622017c59c816f0d562c8456a81ad15fe21d455e82bd0d722ccc8f189ec82df2cdc5908ad502de0d8c55e416f966e06b457f805f167221d413d8b111642061c35889ed13d2241c0e681ad15fe017c59c8875208e05bc2e083ef1666304459a429385220a340ab82ca82d3055c55e4099814605a404c427b964209ec149873904810a4e590805f16723e946f5899b039909ee1ee827b1f4a0f4c6f5427b87ba151c13d81590cce190431f806d0c9d09ee0ac8f8a811f028c0b4808e84f3074c31e8e3284eb266c0034273800627143774259867a1fd2120c135167506560d68194839b1f7459d40c989ba1b243e1407f83a6073403f800d089a37dc064421d89063bb210dc8b709aa136c006920f2a060d34128861e8417017c59c86b10d4e2c440818b3283b7096416183a0835b04d40d640eb81d6493a0dac7e9114609044be912b0ef600320d9c05f16721ab43558abd16220b0c0da41ad967622bc19381db02b2055c71081b305ba047439681ad056e2b520edc2a915a906ce02e8e21073906a60c28abc832b017c59c82b315fd062e1fc88c283131b4431e842482fb017c2998b38826b017c3ee8b38825709cca704119800e040e08183dd1b81040e09586b70c76146408c872d020639a42a59452825709943f6863b02061f6a08cc6b70c76040c28c8119188a0f744eb8e230365046635b863b020600dc09583dd19561fdc0a8811912f20294360412b820649f41ee86b70c7614645da81a9094654b208cc6b707ba32ac0a8810313ae18ec28c914b2b72144c72181a900d9040e35b83dd01460544655401985860062053c7030dfe12ec2578c8a8133028c286850f07b23f3c02e408f8146065203dc63b12ca47fa03cd3bb09dd00c61e48fc08053086c3b1402380462b8c03c8ae1000e09ac014813510da07dc56b4029805200c4003807900f62b442988ad907da2acc354803515c209ac04c8add0d8e) (ReplayFast.packedGroup 6 0x111c1b6852d0d3a018c58a83811b7a052c1fa83f326522834102827280c7002c4548788805b011c016800b004617f47ca8063113a0d2c1fb81ce80c7010c00580231f2a2c64441802d2c3a2ae458a8a3302961d1c50c8a0f141a28446ab89371bca01347fe814f1fbe018c02f82e32a922c5a031c3e9004e032c2c681e8805b002c015cba7004500564478f328017002c088803901ba021413580151a22098c2a8401580160b1c08880390d9e455c0d840118036017a005c0230022093c0158043010a03740888011001e00540058027019609ac0a58a4100465154116816504ca285446e91af005a118c52b83ed155a2ae2016c0dd002a00ac021814b010a29040118027001e51545078d57142a23748d780cb02ca1d447b34011805a02140158011117e03740138043002a044413580230576099410e9049140a03a2016c0110296005406e8085004e2d3495192ce80230374008801b00be00ac021800b005a044429680c08057008c00a80b101520374042802700c6219c448814b031e0054058805f00c62244433811101ba02a4b0e802a80c7018c13282bb04d6412497c818c80c7005405481210162044404294410152219c44880e3029500ae00a812101ba002c013814b0bae413c1ea4015800e0374013826b002a2e5c2a58023057602cc0158fb30da61f5417f812f026e05d49a88d0d014a2ea40e48c4e805700541358b9701ba4bca00ac015004609ac132899b184d005606e8085004e0054520802d1a7e089415d95191f66034407b4015802a0374013802b010e018c11282bb2a323ecc5fd812f01ed018e04380430036017c06e801101c2018a008c00b160600445a640e18a3e0306005858d010a003c06e80e116322bec55c8ad1028e3fd406040e1801616347908a49022a2c1a043c26b052900ae00a826b052a00aa00ac01501ba021445f803904c600ae0218085001e03740a580270196002c0b2802305c6017c043879502fa2bec354802a810f010c005805f01ba052c01380cb010a003c0b2852d142a237450784a114d611c45568afa802b219c02180dd0016021400d805f1132005415d8ad115ba003c3a6852901ea26b200ac0dd010a0054070826b1022006c01380870c7a054432e90ab014607ec28640e181ba09ac40180870c7a05440ac866101c213ba00ac0dd002a200c214401580360214013893b024a0294072828b0fae1f649dd801501fa0f5c01740fd91ee1672072c0a50036009c135931704fe0cc4631915503f21e1c03640e38016017c2eb8f1d004e032c41d8a1319c6038c2c481470599038e5948afd161e12a455d40dd808e001a031ccad0045011e0118d210db9002e11680470296021401380cb16020cdc520800b157e0abc51f8063167e03745a18f49261609143518a0f142228546ab8de511ba4bec3d1837701ca07b4237830303561d6c3cf40dd810a018c59f8047029629045808027019609ac05486c7008620443f0800f0a3e2c8c7ea8735141e060c5894063810a018c07e8b4280c7432c28f87890d6a011c0a58085004e032c58083371482002c55f826b0f1622fc1f3821f16260a3c2f64047808e021403180dd0dbe2b5a06ec06304d6008c15082a7072649843bd818680c70214023800b157e2c0459f87c11626060401a83ed0046093c5a18063055e30f2023c08504d62c8c3f0804311223e12005c0850016037405480430fc22c8c07180470072098a071c0850299037604280dd01c6089c0218891204d089e16087e1161a2c8a071c0dd0582021413580e3117e2342071c00b004e02143f880e300be110c20c80b081c7002c0a58085148203741608b43167e3ea458986d922d6145c0ab95ba81bb021456b400b810a038caee808501c62b5c36182c101ba2f8c01c83c5109a002a071c08504d6038c07e868281c702140a5802701962c0419b8a410d86038c058805f15ae0b042ec851f191a0f8c5c740e3810a038c5038ad681c709ac33880a90072008c36182c118dd00463c5888f00210306122802701961fc48698a5b06660cdc17e830320220734686804302e608c44a3408584d603043f0808510ce089c57e8549045a203a042c007070a02142a48ce10045021601380cb01c6052c12a83370f1a15241358241010a2c64298802301661ad46c692c3191a017a120c5490482030440a80e302961ad46c687a0810b038c0a580270196030418183370a9209ac12280230166363402f8085143d09563c6854901c6052c57d8b0704aa017c7d48f45048109562a48d8d048338b4011422d8576008a112c0e3004e240c3b08224804f009c011413182622662113c0e3018221bc0a542238bae078478941478c06181c2638146842f1224116404f8dfa2e242288a7100b900be2868a73091211ec37e402784d609b4003802f09d2309c15d8007005e09b413584e90fb6009c31d8850804f00bc058801b000e09ac90182c118be0cfc3678811101a00e42a488bf004e462412a8e8e804f001c135802f04da009c64284e90fb634ac09d82ef20e900be8d3804f005e010a095c64b0255013e13592d7009d07ee23d8a7283c324dc2c680a780061582027c1e1000e09b4135804f0c7a248c05381511e2d013e40a804f02964e640f0805f000e07ec11388bf204e587410b821d169a2d2c4ae8b14843b052c02f961d042e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee0058f70826f002c9b041318016350a097c00b2495049600592ec8243002c138411180164f72085c00b25b503fe00592d881fb002c94d40f78016477207ac00b1ff503ce0058ec281df002c5eb40e9801622ea072c00b158d038e0058b4481c3002c52740dd80162c2206cc00b118103460058b568197002c5ae40c5801622e2060c00b117902fe0058b628167002c46140b180162c6a054c00b0aad027600587ee812b002c36d408780162d3a03fc02b15c1018611b8690809f002c534404b801647fc56f402f8016155200dc00b15bd004e3b0871b005e227c009801b131620b42f7821b05bd006e3b0802f113e004c5b980610c7a1c6c37e80c92a76215c46b9380802700bc44f863d0ec21c6c37e801300364a0426a9103009655dc00683592a75012e017889f0ec21c6c009928109aa18f437e801b09b6471c22e8861105a185c0e3804f000d00be025802f00c3004c3b0871b022618f437e807f186100be003800b00c21f4c3e880130ec21c6c02581130c7a1bf403f81ad0036374c09a8557109600bc17a847921d1018600587610e36012c089863d0e42001c6e980a30aae013c3ff404b80c218f43b0871b0dfa004c00d80870d9235a404a82190cce11e49c0804b1316228481992dd10b601743e98eda809718f43b0871b0dfa006c00980950432199c88180870d9235a436586b30d3a018402583c100be4a04a8f8867265e27a40ce809d0fd61f741d8409d95a22b5c5358ad8812b18f43b0871b0dfa006c00980870d92012c1158361044206a49be40878e3618f433189a71891018631e87610e361bf4009801b095a0d048819532809718f43b0871b0dfa006c0258477094635a422e86c9017d012e31e87610e361bf4030804b1ba6001a025c00b16362d1421d87a900962d3c8d5830700c50186009871b0ec2224c030928080c7002c00d805f0f522d8c773856080971fa40a986b3046d004e38d8b7080130d5413687eb0556002472e86f7193208a473c8131010e05fc31d88cd0cce0ee404a400984da0d543f582ab001204dc11482e91b250026025820700121cec243963904da0d5417d87eb054a006c0038283050a44d428986650146018c2b480128097002c004826d06aa0bec07687eb054a012c00d809d17d2018c2b486db0026036400387dd050602540468fe107ba144c2a380ee80c71fac1368355054a0aac342817b00860e54031409d84da0d543f582a505720024136835505f603b43f582a50556006c04e80a90ad2004c06c8c8b22b20a0c04692190bee184c30c866306be001a054c26d06aa1fac152863b0506198a04ec35504da1fac00d807500ee004c0bf877b0c7639d490c400984da0d5417d80ed124a021c3f581f504da0d541558009013a08c41a0921880131fac136835505f60aac00d8641025e004c08380090cc502763f5817f0ece054c35992190962397c8c640878fd609b41aa8c3880d318fc1dc866680970d5413687eb0036012c043835504da1fac15580691b2608a417d4069801609b41aa87eb0556027402192190ba2012c5b1801b00d205ec1148b5105e603b406c8095011a0d040fa8619164e2f6c58e8fe1254d01a63f5826d06aa0a9404e80432432012c00683f90962129c05482f301da0e540318153124a01a2054c09d24320fe4025800d094e1fac13683550086006c0ec8e7900ae01a406c809510c50276025809d06aa09b43f582ab054a322c118877b057205fa04ec04b06aa09b43f5801b010f465c009c2f300260bea025c35504da1fac155804b2432397c08391a080971fac1368355055601cc03a804b073e04ec50b812f026e1e0c17d8107018a00245ef404b80161fac1368355054a0aac0398075002e18fc0ca810b2a2a031407f80870ece1a3c3428b85013a198473c82f30096081c1ca805d1186120c23e86310a9e069204ec00b16c60f5c953408780ea09b400b87eb06aa0aac0398783005605fa042c6ff00fe1bf2034c00b054a0aac0bf8e3f17d2067c3e388c280c7002c42e818b10c9011e0058d01031649ea021c7eb145900ee44f8634805b2d1c0e884ca80570d8c003402782ee028a012c00b117604f2011c98f001f24dc053400b800e011c003800b00be13a4011400b804a09ac005800703ee2cfc0138063169a003c0438043165e00ea011c02500c62d34135800b000e07dc59f802700364f34034804300562b041c78b4b2b32008a007c5d1004a09ac005800703ee003c21880850059021e003800b11520c9c04e402d84d6002c00381f7005a4f34775402d84d6002c00381f7001e010a012c26b00160b14012814b005a0ccc5bb8022804b09ac005800703ee0094021800f05ca1a7444e8027228603cc1a58022804b0094005402d804e14c4335806304d6002c00381f7010e2d0c01680a91f52371c02f800f279a010a054c83500c609ac005800703ee009c433929f09ee4f34140805e810f20d4031826b0016001c0fb802707d246ac47984a110ce4a7c27b8a0f26a9018e031800a807707842c6803a810b05a402140639f2a008a01dc9ab214100b659f80270812002c1b5826b03021a8401d8abe804f001c0058027005a2c4c7858022805b152c005802d057e008a013c023148a009a016c26b18b1009e0058023057e0fa42fe8027019609ac519802d102a02a48f888a91e1e) (ReplayFast.packedGroup 6 0xd1c4558383071a135498284af0422031a056c00f097e001438390f3021a003c0b7811b116e006c056800d04a20adc1d040ad821a1c1c007816f023602fc05688b7003601dc15b806703b605cc150416f81b2003c053801b0e0e043445b863509aa22ac26d83a504a2031a0a7c8b70f9a3a5c314814e82c7086c10e805c821b12fc06c800f116e006c0688707000a31dc0e680a70472483c191823f027a16dc0868a9107be02c431a80e5010e0f4c08d86a90a260a0495a822c829f22ac1d240d9803631dc0a7869d0d921acc04386cb02c603940e680b1001e006c1a3803501a222dc383813d149612e406c82b70541058e06880b1001e0fe40e6816f001a058c10f416f82c608820a7c01b0e0e003c45b818d029e05bc006825104721f320c6c4d5096a1f0a0b7c0d1010e22dc2f78221084e07345b580c901ca059605886a902c704f4140414f8c761fb41768c2482431a7435986c9010e36fc05840c7818e048445540c7818e4e6c006812189aa3e640cc40db81ca16cc05840c7818e048400680db09aa3e62090c8b702360dc2063c8b70242046c063841a824322dc00684d51f3201748d88ff3206607e40ee823681b3094411887c8815b1acc46240a7801e006c19f88b7056e0c444b883a102b2054412881d906c9025e029800f116e034407087070e7a002c35987c50f86095c26d873300ba037c38740638ba208b2024c6cb04e5003e00781cd0092014c05f80070036018c00b863f01461302031c99b1ada01b40b74049800e029c068800f039a01240438707015a000c04b8dd3016200440718063060e29aa053c00f039a004407180dd02ca001c05380bf009f16340a580e30006013c08a85611fae181a053c89302c6053c6d84049801e073401e801a801f001c07180d10e0e012400780bf00a6029c00580971ba60364058409780361f5c3ea809703dd03660438d890d52061407240a79eaa05443598081152201b490782f90035027e3208d3c810318fc1eb8660801f003c0248707064e20c2007c04901a220d43838e2306520204043800f10ce3324090400f81c6089c2eb85871c9a003c506408181c6089c2eb8e230652161c04f81030196063405881eb1ab5012605380bf02ca20d407180d10e0e02042bd91fb0416013c06c8049010e2a44974404984f6037419b811512b230441808a130092338c23a40498f1603840f381f10091079e06e833701c21e2c13d80491552079c7db40a7902e034402780a684f7037402582af04ef0d8c07240a781ba038c08a81650036052c30389ab135224dc48380a71c9a07dc621808684eb07dc9f4427382ae19b40f1866884e31c3438585a8809301244ea871884df06cc0364097856e3b6c0c3819909022a441e98263009e025a131c3d306c600dc15b863f10424be417c8aed034602a421984b3080d025e54880870456025c2608dd30d3a073414080b083df0adc76d819907be06fe289850d1042374c05440d7837e00ca049c0e3022a013c3034079913e20b201ec03d04ea310a01ec7070fd600f403c885d188618eca01868508a901e63f583930ef6325c258863b01ad00f601e8079109e18ec1ae835b07260d2c43380090e0e1fac621813b23b2035c0bb83bf07c6129404981ef047a3c4458580bf15922c7434e8b7d13e2312c4b780af1fee3f02049c1770d665824049423d8fba014a0f7c3bf04ca0a5c0bc868b0146024484e83e1262e0a3206bc2650d361a440d5800680f3035c0bc85991885014e0688709019500f63f5826500a61c1c3b88643002601e401e804306aa0214630823c807b190c3b886ff08da004c3f582650022098c11e87db078607bc1c98241007a500a0f7c6430ee21bfc23687eb04ca12b4915844d1f023c1497484ef00ae07ba11ecc77016501e638386430ee211b43f5925f001a115c7c08079000d07ae00789aa82ab055411f873105310076263853f11161e6c3d1801d07d6045430684750b1e1d7200ec4c711161e8c11e81eb0a7e104c2068473022a1be430685d50b1e0072135c79d08de1e8a0e9c1d3030504fe31e813e81131a8c044422390da088a03dc6b900f5098e3f48526810b044c042416f933605ba12fc0571d5109762ac85fa84b315642e642558ab2370a127c55908c109062ac845c81b7156406d405f8b06017a11bc57d00bd08b62bf805e81ab035402f41398272017a115c5ad00bd08a62d8805e818f031c02f40cd819a017a069c0d300bd089e2d7805e844b113c02f42218bd6017a10fc5e700bd08762d5805e8437169c02f42198b4a017a102c45900bd080e225805e83ff116c02f41fb88a6017a0fcccf900bd07de274805e83eb1aa433e408990f202220f4c87914dd01ce039825c839f09dc20141c9826e4fb203dc2bd00f5071e00082048363525c05f41ad8d5226da0d5c7ed0cfd06a609b947282bb151c0ae41a58d960eea0b7c57b02dd030e35880c2819f1b24067419f80021e3a0cac647207d064695380be831f1af4151418d875e03f20c5c2b90321061e27f8a64830709b41a840a18c8202820c0c7ed1a5905fe2a3864c82fb1c9c27841418c8205020bdc893076905de31d8a1c820304047cb41758b02017a0b4c58500bd002e0058f9082cb002c101414f801607fa0a6c00b0525052e00587a88067002c0194147801652b209ec00b1ee5)) (q (ReplayFast.packedGroup 6 0x6460ee8190825f0774097412583ba0492118c1dd280908be0ee93c282230774088422783ba4fda085c1dd021503fe0ee80fe81fb077407e40f383ba03ca10ec1dd14a503a60ee80e8842307745ac40c583ba0312060c1dd018102fe0ee80be841f077458540b383ba02ca104c1dd165908160ee8b5e840707745a8420183ba2d1a0fec1dd16cd07c60ee8b1c83df077419841eb83ba2b220f4c1dd15ed0706115871f0381063e0ee8013172604da076c5470d7a1374076818f1f4a081c10087cb1d22046c273418f916e1af407684dd1f263e92076c6bd0a8e447401b8e91031e38f406ac251001903360668e7d01a901ae076811f0802498465d81f900d502ee11b81ff0175079e0ee8ae083cb003c87580d080d309840ab80690121069e31e87e90ee211b40bb86ff034e25346d3902483c334bc0fc41df844a122a069c0d3044208b20eec6e1000d020e135808283b713b4006408381061e8a0bdc6af03d102ee0fc817a80c702ec03141d9866a40aa0e0c1fb00be035606a80d30ec9069632580110ee206920dec2410e0904167c08104835f11f412741a58e0a3e04120406188da1dc4030418d8fa2063204bc2650fd6025c0c6c0a302d705ac17f4189844a01b20b7c47b049d05b605281770d7237041ef83d700ba01b40b681ae829f0174146802f0465051e0fd8702810b02145c840d5819a047c76380d4823f07fc32486fc80570624015410f9da60f82084d42f137a00340fc8221046d0386102825f137a0382076c6430ee603b2080c0bf0162032c07180fd029603bc263858d03c20d22076c2050df903860b181f90193081410f8236815b1a8c34f80e4814308640fb8dea809b355c026819e80570f74368802b16e9025e3f587da81172714123402b8056022c14f81e480571b4414f83dd06862dd43eb88210a262f14b1c400f8e0e003c00d802b00a602fc25f80050b7247a40e68a251062051c0568097010e289406e806f01a216e406580c71e1202c43508c5707da2eeca348a11066e5234882820b0ba209b48ea8321046e08b4101822501a62f2c06a80a10019031e14f81f71ac602c204bc707001e006c0158053017e12fc00280d1015a16e441882fd23d228940a380dd039a01bc4cd80cb01ca091404386a30e0e47a40e685b901c23c240588c5707da27045dd946911ba284419c809706fe1794337810f04e102b64cd8c42813f147c1404097855e0b7406e403b913e01d403b84d50eda00ec3e487c3023e1b2c02b825a80571c1c007801b012e02b4063802b013e001406481cd113e08241fc40c9810e055405885d1181602fc06880dd001621bc7268a0f1aae16cc13b409f8e0e003c056816e8057031c0688707001e006c04b80ad0212302c05f8711010e037404f8867113e0734005802b01ca0324105826d000e082c0aa80b107da1aa4076813d034903260438cd1141e355c2d9814e813f031c0688707001e006c04b80ad0212302c05f87110202027c10580c9031a0732022c2af006a1aa41f680448193021c06e8835001621bc6688a0f1aae566c07285b30162137436480c90c6a58bc2138057023d027e0808c0b017e03440438009039a03cc005810d01620fb4136813d034a027c09041a58cea4e5c4a589b90666271417994d3046d040660580870202082c00481cd01e6002c0d283ed016213740648635084e48e20d2c20b017e037406880ed000e027e34e8155010202c435480e5013e05ec2f09105142604f447a851c82f7035411640ed841619d49cb89b917760ce44e28a11194a44143f08699046e08b4002892d087603b437781c1024e035411291150365040660580d1010e03743c585fd02de00140aa83630162039409e83ed0d5209ec01a817b00220404430873d008b16cc6de89bf1382177c49780450e9206f441b81de82030e4c08084d5007506363f5885f06d21db41c9417b81ba07340798337272d05be60587e1017d04263838097015a003c00d80d90212302c05f80c7039a002c3ea808702de198c36486cb0162039409081f702e744146ac85b282df05442cc414f821a02c2084c867105203ca06cc7d1113e364410483931329031e383800f0036001c359863b0fda0554040839728d502b6007822f001e02b426a809700361c1c06380770ed218ec35981090f8e083c12d40c7801e025c0638087039a002c06c41218fc20012086c155000d036607981cd000e08640aa80b1220a178450784a1027a327a063c00f015a135403b809700361c1c008889f02f60fe43b6882d0f921f0c06486b30d9615bc02d80c703fa06cc201824f096d02b604b800f0e0e02b43098611000e08642dc8fa502aa02c408680d91b160fe206cc5d104ba03cc06c410d8d6631c47aa40d9839a0344043800b084e39343e18a0f0d3a4082063c05b00ae0962056c007012e006c0078707043216e42dd85b71f4a055405680b1027a031c0e680f30bc220ec50784a11a4a021c0ac8f54818f227c1c980a716da1d9c0d2808701ca0fb401a85b30d5226fc49781591eda1042056c73d015a002c0e68393014d02b63f680b7267e054a053c89f10c1025e00d800f097e001405385b9017e02b463b8097039902b600784bf000a029c7d282570036055410c8707027a31dc0e685e1024204340a740a7897e001406c800f00361c1c053816f015a) (ReplayFast.packedGroup 6 0xadc06a8d2f00ae24946f880b701ea0ee404882f88053005c09780f3024a219c00e8029000d005e3ee801d002e03c403281e703e214bc10286ab0fea27a40ce89f1189637943359237007a31dc0e481f10a5e127c0f58205041e09143558133006a030c09482130f4901963ee80f1002e00740f387e90ece054c35981f10a5e004431d923718ee06040f58daf13d2067412f889f039e01e2016c17700e2053200bc7dd03ce1f74087820501e207c435581fd03d20074335923703d6005c016820f044e019409e8dae80cb091435589e9120e0cec6398065124227c46259344805b1fb40fe813d0bc21fd44f489072315005e3ee801d246e07ac087820501e207c435581fd03d200b4107822701d204f43fa89e913ea241c46e8cd11faa4334932873d047e084417e806b02c209ec00b402d84ca00b400e416183ee09a2087c7dd003a1acc07881e7003a18ec3f68df1072e001a078c7dd003a040c10440b98eb220f2017c1a10145005e3f68269021e07e4835801702f202e40a080f1005e1bcc31c8633094e092a087c7ed04ca09a403581f90eea065400b8c1304424314087414da46e05dc6e08241090e0f5c01c805d277605b4103814c803318ec35c801880e7228c039410d9826198433383d311963e94289850d00da08d4143828908a20cac82040fd83ee232c11a826d0a2503d63f686b30c76483c66181a30ed21efa039c2b706960dd40398e76812f0ae404b40ed825e063c07a40318fd2004435b863b0ee205f46f98da70d2214941fe83fb037900b615b81e1188500ae31d9608805303b403886d6803b001c3ee8203003a09740f88533005200b4102869f010604dc4f689f112de2eec0f3822f0fd6009c04d803103d500763ee8029005a00740038083041e0814101869f0a6604dc3fa81e713e22eec6f2854700560f740f580370136095c1288e411519026e3f58265025a00ea013c15704c2009c05a826e804f0ae40b5401d800e1f74014802d03d2093c04181d1041e080c102869f01fa1fd44fa88dd13e6338c4f8896f1bca08040f38203040a1a7c10e801104ca1fac04d81eb057201f401381f1184e007204dc21d002a434c199809b151a064c3054081ab36019c17c809502a20204036403b87a6309a016c0290fba07a40b0802d031207ac08681e703e200d42a282030d4e17f4107801304221e2c008825d008a1cf43aa8753007625a43a4403b8022080c12e87eb04ca07c42a286a700262fac0ce86790462056c0af85d1033e0aac1d583930806135425b816f035e00ea016c7dd02c200a40098211040600440888201031207ac35381b113e227a44f98bbb033a338c943802d14d607c2016c24f03a20804088878b0812174c70f81b9005906263ee807e82c31f74014808398ee079a014c18901e61f7410181e903fa089c0148259040a06a434f891f141e284450a80070a3e355c63d8de511ba23ec33a8083005606fa041c2050d3e083c10e81eb03922a34932824502c207b4248840b0602209404140298fba079c00387dd03fa0624113820f03d2080c079836303d61a9c0148233042233449cb8a0f18f61fd428f825304b900a6101836303d61a9c3c5812d0c7a374c0f8825d027a23cc6d78f8313e225bc5dd8028804b055c0c582610cce142401241bf93da07c20c4c7dd03fa06240df812f0406081434f90370a66352210dc2010bae20ec5078c7b049e1fd20dfc0070fba06fc0efc0d503cd06fe3ee81e70fba07f40c482010bae0494101818503d61a9c12782630fea351c1184189800e1f741018189040a1a7c09781fd037e02840f889ed13e22eec0f3817503b506fe3ee818903ce064606281f70406081434f8259025e07f4142819907be08ac286851f0fea27a4483823f107506263ee8191029e079a0bac265056e3b6c03a8198829f06240df407587be016c31e8725023a0f4c0ae40598436016431e827f03f601d4835919a80eb01d410f91b102e904767a3866702ae025208dc3df03ee08ac28988210a1a1464609842b03be01b202bc05900ae0474192814e81ab22dc13282b704723b6c492819907be16dc1e98c130a26122c410806d0892199c455828907460e8408d80d484c7099415b8edb03320f7c4928dd309b2098a13ec3df07ae197413e418984720adc13281f71db60864492819907be304c24581890a2507fe13f8198837f0adc13281f71db624940cc83df045606fa09cc1ff02710a1615b826500ae0c94a6f959b20e109fe02d863d20d607ec7c7427da77601b49bd408f8a8e023a00ec257003904261a58f7a81c3086c31e872503f60384084427b8e4e058a13ac63b04e9034e4f48907206d003606980c9001909de2a3802a84e71fac4b68008839f073c511839284e30ccc64642098fbe08220edc20303e208cc5cc411f843207dc06981db0c7a1c6c3b2809d023e431a136c22900b909ae0928203047e393410841dd8012006a0edc1f70432034c06680c903b504060ee810080ff077403f400983ba0022023c1dd008d00b60ee802c804b0774012413383ba04ca12fc1dd076106c60ee81b084bb07748f3425b83ba51ea12cc1dd15f1095e0ee8b26815f077405741d183ba0742128c1dd2761093e0ee8ef8839307740e4424183ba56e20d4c1dd035104de0ee8136816b077405a423f83ba4b52119c1dd2679))) (q (q (ReplayFast.packedGroup 6 0x19e464f815b0ba2071c0a080a707560ccc03683e505ad00ce00b83ed082225a40ce8c9f0066156c1d94049802e007400c80dd001600440718111009d010e00b814b0125008e0008017004611042a980bd01ae0b6a011c56505a61bb200cc017001631dc00d400b800e007400b804300320734043804901ca008c079804b0016088c071815502e602c2025c017004603cc021804901ca00640e680870c7a1c6c6e980b10d5217841f6804b00ae1cf48e540578c7a1c6c6e987211f4a04fc09e82708097005c0e685e10c7a1c6c6e980b101e6038c0328a6b0e7a12848bd4023803a005c021804901ca00640e6808700460344005804a8087001c00b820b039a021c021805701ba03cc6688a0f1aae019c02fc017039a0cdc0344057803a005c0218019039a021c0c2802301ca0344025c22301c605540b24043802e082c00c81cd010e002c31e871b1ba602c401180dd01e60cdc1f6813d1919008e00b863d0e36374c00c81cd010e008c00b80d50035008e00b801d0bc202c4071858d004646aa00cc007002e017c043804901ca018c00c80d1001e010c058806b0b65010e36483dd0086012a00cc05f00ae07dc07c80190139018e00b805f00ae073439e800b023e019202fc007002e0734105805f01ba0cdc079808700c633445078d5700ce01a6068800f0721019e00b863d0e3630546e980da80c7007400b81f7039a082c02f80dd066e0c0c043873d001618f438d8c150dfe1bf46e980e5036e07ec05880fd0d520fb41e48065043204f47e0896b12d224d446f806305b10196060813480bf001c00b814f003500e600b801a803b02fc00bc01d0fba005c10286ad03d600e40034017800e1f7402f801d002e040c02481f10d6207aa01cc01702ae017c0bb8dc1090e4ccc081803902d9017e00e80170fba080c34f86a70d4a08140f581f1019e079a025c1f700bd010e0528416803b005c00e87dd0116010c3ee804b003a005c032835503cd012e3ee80670fba007400b80430096022a032c7710026099c13c80468097099c43180a302a201c4392804b20d5010e00e80170fba022c3ee8065003a005c09681e7002209cc12a804280cf02440f340658fba005c00e808b0fba005c00e81e70c7a026c073802a80bb010c39290e92b3640540b886f6808709cc3f583550c7a099c03494068057099c1aa87eb1c9613ba010d0e9063601d200fc26706aa1fac173804309de1674083909a803b001c3ee81e70fba007408181f1027607f400b923704ea01e40f58065042200d4033820f01e61fd44f889e91bca312c483808f0ef2244c00f820504b602bc1218d4f0252008200fc06701e61f7400e8079042248dc032813b0fea27a4483801704ea07f4107808f0ef223e44f98c7f13e2312c08181f103d600d427a82670d662a4401590e900ba037c052801f0522050c0cb836f143d019e03f801d8fba079c00e80670fba081410780f3040607f403b80d316f901de03b80670fba007410782b301e6020405081f1041a08ba040c7dd00ee007410782b301e607f412787f513d2241c13540778fba019c12c801d01e6083c0fe801716fa27a448391051076003411f406780ce1f7400e820f056603cc10181fd00ee0844040815503e2151414040818fba07f412782010fea24342b3407780ce1f7400e80f3041e080c0fe863d025a374c12e813d16fa178479740678fba079c00b801d01e61f7410781fd00322df44f889e91776241c0ed815504d500763ee81fd003a03fc0ef812e803b1f740f387dd03fa021412c80171b66019400e821b006e080c6538175033208442998077050207c200ec0850fba079c0fb80171b6601941888191056e329c00e806701523d2c040861b0c320ea2042c7dd03ce02343ee80171b66019418881fd067e329c06a82f9124a086c410873d010a08ca046c057002d019e0fb8311194e0be40338199249e0544046822b044a08da006c1f701c20864874800c8153016c0ac915a8093055c365804901f62494025c0a5266500660fb80cd009600640e080c1026a38ec1a987648123005c18880eb05f1015e0fb814f013a015c0f1882100bf017c289408f867202e2025c04b0632099c06681cb0095022e00481e6810703a45ea400d8192074c006407b8fda01ea03fc7ed002e01ee15b8b7880f3005c13386430fda13bc0ea8179034204140958283030501c63f482670c861dc408984ee80bf08ac1148c892665015e13381f70fb5006600c81f901f1012e0b18267019a00640fc805f001a07ec3124019819a07547cd864b21d21c7c0a340178fba006402b8016803301c463b80170032052400380170032012c156815704c201f4acd80b50366029401c806d042a07ba00cc019002e1f7403240778b6e151c08184d702fe023c21780739d7205441cc8066807b01dc3b981d68033001c00c807b002d006603880072b36483c1928261003200f413b817510420f7c08e870702164fec3ee81db042201ae04589b88033006403580718fba079a035c03d018a005c156840f2b360a1490780a9000e09840c6882107be085c08e4065856a07aa02bc2b3041d00f600b87dd056a01fc0f5401d843207dc2a3808f0a1a143c1ec92ee802f1f7400b801d021e020c09b4029836a0424039401d8fba079c00e8029002e04bc43380f3024a18ec3f682650472) (ReplayFast.packedGroup 5 0x740078017001a1fac00980b1000a0374043801901a2009c01b40198016005c00e800f000a03741058303001a1fac0088087002602c43508265026e18f42778097024e0544072809507da04f43318665055e00d438383c91f8225ac4b489731876067446e8d2718120764019400d801a001a00ac00b02a20fc407b812a801b00740078017010e073400980b1000a037400a820b001a034400c8037835a039200cc01d001e005c0058087002602c40e68015041600340688d6501c61d1c3508005026e0ae40ab82612b3652ec063915b014a20847d28f4b0156027c8e5848308fa17440418168801b002c00e8017001e004c0588005026e021c6d080e3001a04f46ca4015801600740078017010e07343a38265000a037409b8303066e0df402f8a1511ba005401280e50572413400c40258016005c00780dd026e0bda00cc00b0c7a099415c8025030e518a00ac00f002e00740e68087002600dc0584013800e002c007801700261fac132800501ba04dc043807d07ba03940568245055e005401d8547003203440cd81e48033309c465801907a500ee005801d002e004406e80e30166163408a803b0416002431e801e8077002c00b801d01ba04dc18180511a4d005600b800b003a1c1c01d80528027001c005800f002e004c04381cd000a037413b80a101ca022400b800b003a0f742a3870700a60f4c4658e9302b9004e003800f003a005c0718087039a1d1c00280dd00fa039405682451cb2002c00b800f003a039407180dd026e28645098a1519c62374021881d0029001600b801b18ee002c00b800f000a004c0588087039a1d1c0978d62808b0adc1328edb007d001600b8005002602c40438017003a003c06880030f59001600b801b003a002c00b800f0026011404a817d016204bc0e68087056e455c0fc8da101c6058c0ba80050a46371c2e880bb045a08dc09c81fe808b005c00d800b003a003c00b81571b66004c05881cd010e4bc402c80379b42038a009c0170026006a00cd06b1f4a029428a40138026001c00582b704ca09dc2a38edb006e066402d84d702fe16dc0ae8099077e01ca009c00f003a005c04381cd0e8e038c11180170036002c06282850332001c00e80170016003c0718087039a1d1c097807d0236039405687070e4a052c72c80d1291a08ec0e28d6b141e057c026400f8016005c065400b800e005c00d800b0c761fb43598103072e37c2005c007002e006c00b801d010e01240aa80b107da002c00885fd0032037400980d1001e1e2c132800901b20d8c09e820b01ca011418186a903ea1cf43a98755126a271400186ed036e1d8c4b48beb033a)) (q (ReplayFast.packedGroup 4 0x1a010c00500f6007e005800d002e004c00c81cd00de04bc1058021056e007a010c01d002e0484002802f1885007e21080dc8033003400b80d08027003400e800b0479003600b801b000e001400587ed001a099c3218103002613bc07b938a801b005c00d800b000a007c010801900621dc43f480110c860994260800d04aa12ac4a68fb90d22011c14b849a801b005c002801d0032099400f87250416008406e83030fd20034072864309de318c0d28a17036e0ccc7db8024803f001400c80310ee21fa4321846d00c21bfc00f902504ca42fc0d585252702232a010c005003a005c005801900621fa40088b830201007e00281a70033005c00d801d002e002c002820b0032073406e83370606007c00680e501da0094091894e803f00140b0800680330064003800500160adc132800d0c8601140d0849b04fa043200cc00b002e082c062801500320374003800f002e001400e80e3002a02c426381cd02c216342eb80ef05d500660058285000e00140cc805b20d61fb4006803f07be304c1e98019115604c4124847b00a90066002805b0079005608c8004802700143f683970499003600b801b246e0012004c66b000b005c00d8013001a00640048005002a0172002c00b001a0064004863d000a007c01580210165006600e80170242) (q (ReplayFast.packedGroup 3 0x3c00b8303002a00b407280b10e861d1434b8699022e00240008025103e276c50189fb061a27240e189330986008a000c011003a000418f4009803a002c002800d0032004c00b8009001e005401680e5048a0c0c05881bb0dda271c4e6804103e60514157803502ce353a00dc01f002e001400580290035009600e80110032004c61d8937138a207c2b282d10dd9008e0078001003a004400980190e861d1434c83030bd2165c05e802305ad00860108c67003d008600f87e900090046008801f802e006c00e80170242003400280170016004c007802101ba007c91b80e5039a01bc081817b0161007e002801f04ea) (ReplayFast.packedGroup 2 0xe40108001001604da000c00d003e005c00181dd0001000e006800b001e00740028017002a02c435780e5005a0482000c011001a001400580170026006400e800f041600540808007000600b4072801b01ba091400082471386510a000c00b000a003400c801d0026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477974 : (runProg 6 (evenMask 217) (s2477974,get4 s2477974 0) p2477974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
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
  have good : Claims4 f s2477974 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3088,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1099 70),Z3876,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1794 u107 107),Z2453⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3277,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u90 Z1303 90),(R Z3986 u27 27),(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u70 Z1946 70),Z2625⟩,⟨⟨(R u71 Z720 71),Z3436,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1484,Z4094,Z1484,Z1484⟩,Z2150,(R Z2750 u125 125)⟩,⟨⟨Z948,Z3689,Z948,Z948⟩,Z1614,(R Z2326 u125 125),Z2854⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3198,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1139 71),Z3902,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1833,Z2472⟩,⟨⟨Z454,Z3299,Z454,Z454⟩,⟨(R Z1369 u75 75),Z4006,(R Z1369 u75 75),(R Z1369 u75 75)⟩,Z1979,Z2653⟩,⟨⟨(R Z787 u76 76),Z3505,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1517,Z4114,Z1517,Z1517⟩,(R u43 Z2224 43),Z2783⟩,⟨⟨Z984,Z3739,Z984,Z984⟩,Z1635,Z2345,Z2883⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3235 u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1176,Z3924,Z1176,Z1176⟩,Z1869,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3315,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1410,Z4042,Z1410,Z1410⟩,Z2022,Z2681⟩,⟨⟨Z840,Z3594,Z840,Z840⟩,⟨Z1562,Z4142,Z1562,Z1562⟩,(R u12 Z2241 12),Z2808⟩,⟨⟨(R Z1025 u5 5),Z3792,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1682 65),Z2372,Z2904⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3261 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1214,(R Z3950 u27 27),Z1214,Z1214⟩,(R Z1903 u69 69),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3372,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1456,(R Z4075 u27 27),Z1456,Z1456⟩,Z2060,Z2704⟩,⟨⟨Z905,Z3633,Z905,Z905⟩,⟨Z1582,Z4164,Z1582,Z1582⟩,(R (R Z2297 u41 41) u61 61),Z2834⟩,⟨⟨Z1057,Z3830,Z1057,Z1057⟩,Z1741,(R u43 Z2394 43),(R u58 (R u57 Z2952 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z3880,Z1105,Z1105⟩,Z1799,Z2459⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3281,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u90 Z1312 90),Z3990,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u70 Z1951 70),Z2629⟩,⟨⟨(R u71 Z732 71),Z3443,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1496,Z4099,Z1496,Z1496⟩,Z2158,Z2755⟩,⟨⟨Z958,Z3708,Z958,Z958⟩,Z1619,Z2330,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1148 71),(R Z3910 u27 27),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1840,Z2476⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3303,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R Z1373 u75 75),Z4010,(R Z1373 u75 75),(R Z1373 u75 75)⟩,(R u71 Z1994 71),Z2657⟩,⟨⟨(R u1 Z795 1),Z3514,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1522,Z4119,Z1522,Z1522⟩,(R u43 Z2228 43),Z2787⟩,⟨⟨Z995,Z3758,Z995,Z995⟩,Z1639,Z2358,Z2887⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3243,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1187,Z3930,Z1187,Z1187⟩,Z1879,(R u121 Z2531 121)⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,⟨Z1419,Z4046,Z1419,Z1419⟩,Z2033,(R u114 Z2685 114)⟩,⟨⟨(R u90 Z873 90),Z3606,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1566,Z4146,Z1566,Z1566⟩,Z2261,Z2812⟩,⟨⟨Z1035,Z3806,Z1035,Z1035⟩,Z1693,Z2378,Z2909⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3265,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3958,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u6 Z1915 6),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3378,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1462,Z4079,Z1462,Z1462⟩,(R u121 Z2096 121),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z925,Z3652,Z925,Z925⟩,Z1586,Z2303,Z2838⟩,⟨⟨(R u6 Z1069 6),Z3858,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u43 Z1751 43),Z2411,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3102 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1118 7),Z3884,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1823,Z2463⟩,⟨⟨(R u65 Z403 65),Z3291,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R (R u90 Z1320 90) u122 122),Z3994,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u7 Z1965 7),Z2641⟩,⟨⟨(R u12 Z752 12),Z3486,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨(R u90 Z1508 90),Z4104,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R Z2167 u122 122),Z2762⟩,⟨⟨Z974,Z3719,Z974,Z974⟩,Z1624,Z2335,Z2866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1155 71),Z3914,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1847,Z2483⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3307,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨Z1393,Z4014,Z1393,Z1393⟩,(R u71 Z2002 71),Z2667⟩,⟨⟨(R u65 Z824 65),Z3525,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1531,Z4132,Z1531,Z1531⟩,(R u43 (R u12 Z2232 12) 43),(R u114 Z2792 114)⟩,⟨⟨Z1001,Z3762,Z1001,Z1001⟩,(R u1 Z1653 1),Z2362,Z2892⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1198,Z3934,Z1198,Z1198⟩,Z1884,(R u114 Z2571 114)⟩,⟨⟨Z619,Z3324,Z619,Z619⟩,⟨Z1436,(R Z4065 u27 27),Z1436,Z1436⟩,Z2042,(R u114 Z2689 114)⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3615,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,⟨Z1571,Z4156,Z1571,Z1571⟩,(R (R Z2271 u76 76) u107 107),Z2817⟩,⟨⟨Z1043,Z3813,Z1043,Z1043⟩,(R u114 Z1722 114),Z2382,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3269,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u121 Z1258 121),Z3970,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1923 6),Z2604⟩,⟨⟨(R u70 Z670 70),Z3385,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1471,Z4085,Z1471,Z1471⟩,(R u121 Z2109 121),Z2729⟩,⟨⟨Z931,Z3658,Z931,Z931⟩,Z1597,Z2309,Z2843⟩,⟨⟨(R u6 Z1077 6),Z3862,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1758,Z2422,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 Z3176 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1127 7),Z3898,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1827,Z2467⟩,⟨⟨Z421,Z3295,Z421,Z421⟩,⟨Z1355,Z4000,Z1355,Z1355⟩,(R u7 Z1974 7),Z2645⟩,⟨⟨Z769,Z3495,Z769,Z769⟩,⟨(R u90 Z1512 90),Z4109,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R u43 (R u11 Z2177 11) 43),(R Z2779 u50 50)⟩,⟨⟨Z978,Z3733,Z978,Z978⟩,Z1629,Z2340,Z2878⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3231,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1168,Z3918,Z1168,Z1168⟩,Z1851,Z2487⟩,⟨⟨(R u12 Z553 12),Z3311,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u90 Z1403 90),Z4036,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2011,(R u114 Z2677 114)⟩,⟨⟨(R u65 Z832 65),Z3545,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1543,Z4137,Z1543,Z1543⟩,(R u12 Z2236 12),(R u114 Z2797 114)⟩,⟨⟨Z1011,Z3786,Z1011,Z1011⟩,(R u65 Z1675 65),Z2367,Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1207,Z3938,Z1207,Z1207⟩,Z1892,(R u114 Z2579 114)⟩,⟨⟨(R Z628 u69 69),Z3335,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1452 u61 61),(R Z4071 u27 27),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2049,Z2693⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3619,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,⟨Z1576,Z4160,Z1576,Z1576⟩,Z2276,Z2821⟩,⟨⟨(R Z1053 u69 69),Z3826,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,(R u43 Z2387 43),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3273,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u90 Z1297 90),Z3978,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R u70 Z1938 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3412,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1479 u125 125),Z4089,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2144,Z2742⟩,⟨⟨Z939,Z3665,Z939,Z939⟩,Z1610,Z2317,Z2847⟩,⟨⟨(R u70 Z1091 70),Z3868,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,(R Z2433 u107 107),Z3084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3095,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1100 70),Z3877,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1796 u107 107),Z2456⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3278,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u90 Z1306 90),Z3987,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u70 Z1947 70),Z2626⟩,⟨⟨(R u71 Z721 71),Z3437,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1485,Z4096,Z1485,Z1485⟩,Z2152,(R Z2751 u125 125)⟩,⟨⟨Z949,Z3691,Z949,Z949⟩,Z1616,(R Z2327 u125 125),Z2855⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3199,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1142 71),Z3905,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,Z2473⟩,⟨⟨(R u90 Z457 90),Z3300,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1370,Z4007,Z1370,Z1370⟩,(R u71 Z1988 71),Z2654⟩,⟨⟨(R Z790 u76 76),Z3508,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨(R u90 Z1518 90),Z4115,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R u43 Z2225 43),(R u114 Z2784 114)⟩,⟨⟨Z986,Z3741,Z986,Z986⟩,Z1636,Z2355,Z2884⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3236 u59 59),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1178,Z3927,Z1178,Z1178⟩,(R Z1874 u5 5),(R u121 Z2525 121)⟩,⟨⟨Z607,Z3316,Z607,Z607⟩,⟨(R u90 Z1412 90),Z4043,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2023,Z2682⟩,⟨⟨Z845,Z3596,Z845,Z845⟩,⟨Z1563,Z4143,Z1563,Z1563⟩,(R u12 Z2242 12),Z2809⟩,⟨⟨(R Z1027 u5 5),Z3801,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1684 65),Z2374,Z2906⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3262,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1215,Z3952,Z1215,Z1215⟩,Z1905,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3373,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1457,(R Z4076 u27 27),Z1457,Z1457⟩,Z2061,Z2710⟩,⟨⟨Z911,Z3635,Z911,Z911⟩,⟨Z1583,Z4165,Z1583,Z1583⟩,(R (R Z2299 u41 41) u61 61),Z2835⟩,⟨⟨(R u6 Z1060 6),Z3831,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,Z2396,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3099 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z3881,Z1110,Z1110⟩,Z1804,Z2460⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3282,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R u90 Z1317 90) u122 122),Z3991,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1952,Z2630⟩,⟨⟨(R Z735 u75 75),Z3446,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1497,Z4100,Z1497,Z1497⟩,Z2161,Z2756⟩,⟨⟨Z959,Z3710,Z959,Z959⟩,Z1620,Z2331,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1150 71),Z3911,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1842,Z2478⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3304,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨(R Z1374 u75 75),Z4011,(R Z1374 u75 75),(R Z1374 u75 75)⟩,(R u71 Z1997 71),Z2664⟩,⟨⟨(R u1 Z804 1),Z3515,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1523,Z4120,Z1523,Z1523⟩,(R u43 Z2229 43),Z2788⟩,⟨⟨Z998,Z3759,Z998,Z998⟩,Z1640,Z2359,Z2888⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3244,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1191,Z3931,Z1191,Z1191⟩,Z1880,(R u121 Z2532 121)⟩,⟨⟨Z613,Z3320,Z613,Z613⟩,⟨(R Z1426 u76 76),Z4047,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2034,(R u114 Z2686 114)⟩,⟨⟨(R u114 Z875 114),Z3610,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨Z1567,Z4153,Z1567,Z1567⟩,Z2263,Z2813⟩,⟨⟨Z1037,Z3808,Z1037,Z1037⟩,(R Z1718 u50 50),Z2379,Z2910⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3266,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3962,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨(R u70 Z664 70),Z3380,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1465,Z4081,Z1465,Z1465⟩,(R u121 Z2098 121),(R Z2724 u61 61)⟩,⟨⟨Z926,Z3653,Z926,Z926⟩,Z1587,Z2304,Z2839⟩,⟨⟨(R u6 Z1073 6),Z3859,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,Z2412,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3104 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1120 7),Z3885,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1824,Z2464⟩,⟨⟨(R u65 Z411 65),Z3292,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R (R u90 Z1321 90) u122 122),Z3997,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u7 Z1967 7),Z2642⟩,⟨⟨Z755,Z3488,Z755,Z755⟩,⟨Z1509,Z4105,Z1509,Z1509⟩,(R Z2168 u122 122),Z2767⟩,⟨⟨Z975,Z3721,Z975,Z975⟩,Z1625,Z2336,Z2869⟩⟩,⟨⟨⟨Z141,(R Z3210 u122 122),Z141,Z141⟩,⟨(R u71 Z1156 71),Z3915,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1848,Z2484⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3308,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨(R u12 Z1394 12),(R Z4033 u27 27),(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u71 Z2003 71),(R u114 Z2674 114)⟩,⟨⟨(R u65 Z826 65),Z3534,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1534,Z4134,Z1534,Z1534⟩,(R u43 (R u12 Z2233 12) 43),Z2793⟩,⟨⟨Z1002,Z3763,Z1002,Z1002⟩,(R (R Z1661 u41 41) u49 49),Z2363,Z2893⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3254,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1200,Z3935,Z1200,Z1200⟩,Z1886,(R u114 Z2573 114)⟩,⟨⟨Z622,Z3327,Z622,Z622⟩,⟨Z1442,(R Z4066 u27 27),Z1442,Z1442⟩,Z2043,Z2690⟩,⟨⟨(R u90 Z882 90),Z3616,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1572,Z4157,Z1572,Z1572⟩,(R (R Z2272 u76 76) u107 107),Z2818⟩,⟨⟨Z1045,Z3816,Z1045,Z1045⟩,Z1724,(R u43 Z2383 43),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3270,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 Z1260 121),Z3972,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1924 6),Z2613⟩,⟨⟨(R u70 Z673 70),Z3386,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1476 u125 125),Z4086,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2112 u107 107),Z2730⟩,⟨⟨Z933,Z3660,Z933,Z933⟩,Z1601,Z2311,Z2844⟩,⟨⟨Z1079,Z3863,Z1079,Z1079⟩,(R u43 Z1760 43),Z2424,(R u58 Z3064 58)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u58 Z3177 58),Z35,Z35⟩,⟨(R u7 Z1129 7),Z3899,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1828,Z2468⟩,⟨⟨(R u12 Z434 12),Z3296,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1357,Z4003,Z1357,Z1357⟩,(R u7 Z1976 7),Z2646⟩,⟨⟨Z775,Z3498,Z775,Z775⟩,⟨(R u90 Z1513 90),Z4110,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R u43 (R u11 Z2188 11) 43),(R u114 Z2780 114)⟩,⟨⟨Z979,Z3735,Z979,Z979⟩,Z1630,Z2341,Z2880⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3232 u59 59) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1170,Z3921,Z1170,Z1170⟩,Z1852,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z580,Z3312,Z580,Z580⟩,⟨(R u90 Z1405 90),Z4037,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2016,Z2678⟩,⟨⟨(R u65 Z834 65),Z3589,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1549,Z4138,Z1549,Z1549⟩,Z2237,Z2803⟩,⟨⟨Z1013,Z3787,Z1013,Z1013⟩,(R u65 Z1676 65),Z2368,Z2900⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3258 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1210,Z3941,Z1210,Z1210⟩,Z1895,(R u114 Z2580 114)⟩,⟨⟨(R Z630 u69 69),Z3337,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4072 u27 27),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2051,Z2698⟩,⟨⟨Z898,Z3620,Z898,Z898⟩,⟨Z1578,Z4161,Z1578,Z1578⟩,Z2278,Z2823⟩,⟨⟨(R Z1054 u69 69),Z3827,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u114 Z1731 114),(R u43 Z2388 43),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z315,Z3274,Z315,Z315⟩,⟨(R u90 Z1298 90),Z3981,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R u70 Z1940 70),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3417,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1480 u125 125),Z4090,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2145,Z2745⟩,⟨⟨Z942,Z3666,Z942,Z942⟩,Z1611,Z2320,Z2849⟩,⟨⟨(R u70 Z1093 70),Z3873,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1775,(R Z2434 u107 107),Z3085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3096,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1102 70),Z3878,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1797 u107 107),Z2457⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3279,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u90 Z1307 90),Z3988,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u70 Z1949 70),Z2627⟩,⟨⟨(R u71 Z726 71),Z3439,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1490,Z4097,Z1490,Z1490⟩,Z2154,(R Z2752 u125 125)⟩,⟨⟨Z950,Z3696,Z950,Z950⟩,Z1617,(R Z2328 u125 125),Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1144 71),Z3906,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,Z2474⟩,⟨⟨(R u90 Z466 90),Z3301,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R Z1371 u75 75),Z4008,(R Z1371 u75 75),(R Z1371 u75 75)⟩,(R u71 Z1991 71),Z2655⟩,⟨⟨(R Z791 u76 76),Z3510,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨(R u90 Z1519 90),Z4117,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R u43 Z2226 43),(R u114 Z2785 114)⟩,⟨⟨Z992,Z3742,Z992,Z992⟩,Z1637,Z2356,Z2885⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3237 u59 59) u61 61),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1181,Z3928,Z1181,Z1181⟩,(R Z1875 u5 5),(R u121 Z2528 121)⟩,⟨⟨Z609,Z3317,Z609,Z609⟩,⟨(R u90 Z1414 90),Z4044,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2025,Z2683⟩,⟨⟨Z846,Z3602,Z846,Z846⟩,⟨Z1564,Z4144,Z1564,Z1564⟩,(R u12 Z2243 12),Z2810⟩,⟨⟨Z1032,Z3803,Z1032,Z1032⟩,(R u65 Z1685 65),Z2376,Z2907⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R Z3263 u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3954,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u6 Z1909 6),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3375,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1459,Z4077,Z1459,Z1459⟩,Z2062,Z2716⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3641,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,⟨Z1584,Z4166,Z1584,Z1584⟩,(R (R Z2301 u41 41) u61 61),Z2836⟩,⟨⟨(R u6 Z1065 6),Z3832,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1748 43),(R u43 Z2399 43),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3100 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1113 7),Z3882,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1820,Z2461⟩,⟨⟨(R u65 Z399 65),Z3283,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R u90 Z1318 90) u122 122),Z3992,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1958,Z2632⟩,⟨⟨Z739,Z3469,Z739,Z739⟩,⟨(R Z1506 u26 26),Z4101,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R Z2164 u122 122),Z2757⟩,⟨⟨Z972,Z3716,Z972,Z972⟩,Z1621,Z2332,Z2861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1152 71),Z3912,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1843,Z2479⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3305,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1375,Z4012,Z1375,Z1375⟩,(R u71 Z1999 71),Z2665⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3519,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R u90 Z1525 90),Z4121,(R u90 Z1525 90),(R u90 Z1525 90)⟩,(R u43 (R u12 Z2230 12) 43),(R u114 Z2790 114)⟩,⟨⟨Z999,Z3760,Z999,Z999⟩,(R u1 Z1644 1),Z2360,Z2890⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1193,Z3932,Z1193,Z1193⟩,Z1881,(R u114 Z2568 114)⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,⟨Z1428,(R Z4063 u27 27),Z1428,Z1428⟩,Z2035,(R u114 Z2687 114)⟩,⟨⟨(R u90 Z876 90),Z3613,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1569,Z4154,Z1569,Z1569⟩,Z2266,Z2814⟩,⟨⟨Z1039,Z3809,Z1039,Z1039⟩,Z1720,Z2380,Z2911⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3267,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u121 Z1255 121),Z3964,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1920 6),Z2600⟩,⟨⟨(R u70 Z667 70),Z3382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1466,Z4082,Z1466,Z1466⟩,(R u121 Z2100 121),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z928,Z3654,Z928,Z928⟩,Z1589,Z2306,Z2840⟩,⟨⟨(R u6 Z1074 6),Z3860,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1754 43),Z2416,(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1122 7),Z3886,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1825,Z2465⟩,⟨⟨(R u65 Z412 65),Z3293,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1349,Z3998,Z1349,Z1349⟩,(R u7 Z1968 7),Z2643⟩,⟨⟨(R u12 Z758 12),Z3489,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1510,Z4107,Z1510,Z1510⟩,(R Z2169 u122 122),Z2768⟩,⟨⟨Z976,Z3722,Z976,Z976⟩,Z1626,Z2337,Z2873⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3211,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1158,Z3916,Z1158,Z1158⟩,Z1849,Z2485⟩,⟨⟨(R u12 Z544 12),Z3309,(R u12 Z544 12),(R u12 Z544 12)⟩,⟨(R u12 Z1395 12),Z4034,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u71 Z2004 71),(R u114 Z2675 114)⟩,⟨⟨(R u65 Z828 65),Z3539,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1536,Z4135,Z1536,Z1536⟩,Z2234,Z2794⟩,⟨⟨Z1003,Z3764,Z1003,Z1003⟩,(R u65 Z1670 65),Z2365,Z2895⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3255,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1202,Z3936,Z1202,Z1202⟩,Z1889,(R u114 Z2574 114)⟩,⟨⟨Z625,Z3328,Z625,Z625⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4068 u27 27),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2045,Z2691⟩,⟨⟨(R u114 Z884 114),Z3617,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨Z1573,Z4158,Z1573,Z1573⟩,(R (R Z2273 u76 76) u107 107),Z2819⟩,⟨⟨Z1048,Z3817,Z1048,Z1048⟩,(R u114 Z1725 114),Z2384,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3271,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1261 121),Z3974,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1925 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3388,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1477 u125 125),Z4087,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2117,Z2736⟩,⟨⟨Z935,Z3661,Z935,Z935⟩,Z1607,Z2313,Z2845⟩,⟨⟨(R u70 Z1086 70),Z3864,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u43 Z1763 43),(R Z2429 u107 107),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3178,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1130 7),Z3900,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1830,Z2469⟩,⟨⟨(R (R Z446 u9 9) u26 26),Z3297,(R (R Z446 u9 9) u26 26),(R (R Z446 u9 9) u26 26)⟩,⟨Z1359,Z4004,Z1359,Z1359⟩,(R u7 Z1977 7),Z2647⟩,⟨⟨Z781,Z3500,Z781,Z781⟩,⟨(R u90 Z1514 90),Z4111,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z2781⟩,⟨⟨Z981,Z3737,Z981,Z981⟩,Z1631,Z2342,Z2881⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3233 u59 59) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1172,Z3922,Z1172,Z1172⟩,Z1860,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z590,Z3313,Z590,Z590⟩,⟨Z1406,Z4039,Z1406,Z1406⟩,Z2017,Z2679⟩,⟨⟨(R u65 Z835 65),Z3591,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R (R Z1555 u15 15) u27 27),Z4139,(R (R Z1555 u15 15) u27 27),(R (R Z1555 u15 15) u27 27)⟩,(R u12 Z2239 12),Z2806⟩,⟨⟨Z1019,Z3789,Z1019,Z1019⟩,(R u65 Z1679 65),Z2369,Z2902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3259 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1212,Z3942,Z1212,Z1212⟩,(R Z1900 u69 69),(R u114 Z2583 114)⟩,⟨⟨(R Z631 u69 69),Z3339,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4073 u27 27),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2054,Z2700⟩,⟨⟨Z899,Z3623,Z899,Z899⟩,⟨Z1579,Z4162,Z1579,Z1579⟩,Z2280,Z2824⟩,⟨⟨(R Z1055 u69 69),Z3828,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u114 Z1733 114),Z2390,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3275,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u90 Z1300 90),Z3982,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u70 Z1941 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z682,Z3432,Z682,Z682⟩,⟨Z1481,Z4091,Z1481,Z1481⟩,Z2147,(R Z2747 u125 125)⟩,⟨⟨Z945,Z3670,Z945,Z945⟩,Z1612,(R Z2323 u125 125),Z2850⟩,⟨⟨(R u70 Z1095 70),Z3874,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2435,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3097,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1103 70),Z3879,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1798 u107 107),Z2458⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3280,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u90 Z1309 90),Z3989,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u70 Z1950 70),Z2628⟩,⟨⟨(R u71 Z727 71),Z3441,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1491,Z4098,Z1491,Z1491⟩,Z2156,Z2753⟩,⟨⟨Z951,Z3707,Z951,Z951⟩,Z1618,Z2329,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3204,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1146 71),(R Z3909 u27 27),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2475⟩,⟨⟨(R Z469 u76 76),Z3302,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1372 u75 75),Z4009,(R Z1372 u75 75),(R Z1372 u75 75)⟩,(R u71 Z1993 71),Z2656⟩,⟨⟨Z792,Z3512,Z792,Z792⟩,⟨(R u90 Z1520 90),Z4118,(R u90 Z1520 90),(R u90 Z1520 90)⟩,(R u43 (R u12 Z2227 12) 43),(R u114 Z2786 114)⟩,⟨⟨Z994,Z3756,Z994,Z994⟩,Z1638,Z2357,Z2886⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3242,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1186,Z3929,Z1186,Z1186⟩,(R Z1877 u5 5),(R u121 Z2529 121)⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,⟨(R u90 Z1416 90),Z4045,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2028,(R u114 Z2684 114)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3603,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,⟨Z1565,Z4145,Z1565,Z1565⟩,Z2260,Z2811⟩,⟨⟨Z1034,Z3805,Z1034,Z1034⟩,Z1687,Z2377,Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3264,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3956,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u6 Z1912 6),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3376,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1460,Z4078,Z1460,Z1460⟩,Z2063,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3651,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,⟨Z1585,Z4167,Z1585,Z1585⟩,(R (R Z2302 u41 41) u61 61),Z2837⟩,⟨⟨(R u6 Z1067 6),Z3854,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,Z2410,(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3101 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1116 7),Z3883,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1822,Z2462⟩,⟨⟨(R u65 Z402 65),Z3284,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R (R u90 Z1319 90) u122 122),Z3993,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R u7 Z1962 7),Z2639⟩,⟨⟨(R u12 Z751 12),Z3479,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨(R Z1507 u26 26),Z4102,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R Z2166 u122 122),Z2761⟩,⟨⟨Z973,Z3718,Z973,Z973⟩,Z1622,Z2333,Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1153 71),Z3913,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1846,Z2482⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3306,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨(R u12 Z1392 12),Z4013,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u71 Z2000 71),Z2666⟩,⟨⟨(R u65 Z821 65),Z3522,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u90 Z1526 90),Z4122,(R u90 Z1526 90),(R u90 Z1526 90)⟩,(R u43 Z2231 43),(R u114 Z2791 114)⟩,⟨⟨Z1000,Z3761,Z1000,Z1000⟩,(R u1 Z1647 1),Z2361,Z2891⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1194,Z3933,Z1194,Z1194⟩,Z1883,(R u114 Z2570 114)⟩,⟨⟨Z618,Z3322,Z618,Z618⟩,⟨Z1431,(R Z4064 u27 27),Z1431,Z1431⟩,Z2039,(R u114 Z2688 114)⟩,⟨⟨(R u114 Z878 114),Z3614,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1570,Z4155,Z1570,Z1570⟩,(R Z2270 u107 107),Z2815⟩,⟨⟨Z1041,Z3810,Z1041,Z1041⟩,Z1721,Z2381,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3268,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u121 Z1257 121),Z3968,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1921 6),Z2601⟩,⟨⟨(R u70 Z668 70),Z3384,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1468,Z4084,Z1468,Z1468⟩,(R u121 Z2107 121),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z929,Z3656,Z929,Z929⟩,Z1595,Z2307,Z2841⟩,⟨⟨(R u6 Z1076 6),Z3861,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u43 Z1757 43),Z2418,(R Z3050 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 Z3175 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1124 7),Z3896,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1826,Z2466⟩,⟨⟨(R Z417 u75 75),Z3294,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1353,Z3999,Z1353,Z1353⟩,(R u7 Z1971 7),Z2644⟩,⟨⟨(R Z763 u15 15),Z3491,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨Z1511,Z4108,Z1511,Z1511⟩,(R u43 Z2175 43),(R Z2778 u50 50)⟩,⟨⟨Z977,Z3724,Z977,Z977⟩,Z1628,Z2339,Z2875⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3221,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1163,Z3917,Z1163,Z1163⟩,Z1850,Z2486⟩,⟨⟨(R u12 Z545 12),Z3310,(R u12 Z545 12),(R u12 Z545 12)⟩,⟨(R u90 Z1402 90),Z4035,(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2005,(R u114 Z2676 114)⟩,⟨⟨(R u65 Z830 65),Z3543,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1538,Z4136,Z1538,Z1538⟩,Z2235,(R u114 Z2796 114)⟩,⟨⟨Z1004,Z3784,Z1004,Z1004⟩,(R u65 Z1673 65),Z2366,Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3256,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1204,Z3937,Z1204,Z1204⟩,Z1890,(R u114 Z2577 114)⟩,⟨⟨(R Z627 u69 69),Z3333,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4069 u27 27),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2048,Z2692⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3618,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,⟨Z1575,Z4159,Z1575,Z1575⟩,(R (R Z2274 u76 76) u107 107),Z2820⟩,⟨⟨(R Z1051 u69 69),Z3823,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u114 Z1727 114),Z2385,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3272,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u90 Z1296 90),Z3976,(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R u70 Z1935 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3390,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1478 u125 125),Z4088,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2139 u41 41),Z2739⟩,⟨⟨Z937,Z3663,Z937,Z937⟩,Z1609,Z2315,Z2846⟩,⟨⟨(R u70 Z1089 70),Z3866,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u3 3),(R Z2430 u107 107),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3182 u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1132,Z3901,Z1132,Z1132⟩,Z1831,Z2470⟩,⟨⟨(R u90 Z453 90),Z3298,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1366,Z4005,Z1366,Z1366⟩,(R u7 Z1978 7),Z2652⟩,⟨⟨(R Z786 u76 76),Z3501,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1516,Z4112,Z1516,Z1516⟩,Z2223,Z2782⟩,⟨⟨Z982,Z3738,Z982,Z982⟩,Z1634,Z2343,Z2882⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3234 u59 59) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1174,Z3923,Z1174,Z1174⟩,Z1866,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3314,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1408,Z4040,Z1408,Z1408⟩,Z2019,Z2680⟩,⟨⟨(R u65 Z837 65),Z3593,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1561,Z4141,Z1561,Z1561⟩,Z2240,Z2807⟩,⟨⟨Z1022,Z3791,Z1022,Z1022⟩,(R u65 Z1681 65),Z2371,Z2903⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3260 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1213,Z3946,Z1213,Z1213⟩,(R Z1901 u69 69),(R u114 Z2586 114)⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨Z1455,(R Z4074 u27 27),Z1455,Z1455⟩,Z2059,Z2703⟩,⟨⟨Z902,Z3632,Z902,Z902⟩,⟨Z1581,Z4163,Z1581,Z1581⟩,Z2291,Z2833⟩,⟨⟨(R Z1056 u69 69),Z3829,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u114 Z1736 114),(R u43 Z2393 43),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3276,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u90 Z1301 90),(R Z3985 u27 27),(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u70 Z1944 70),Z2624⟩,⟨⟨(R u71 Z714 71),Z3434,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1483,Z4093,Z1483,Z1483⟩,Z2148,(R Z2748 u125 125)⟩,⟨⟨Z947,Z3680,Z947,Z947⟩,Z1613,(R Z2325 u125 125),Z2853⟩,⟨⟨(R u70 Z1097 70),Z3875,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2451,Z3087⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477974 ok2477974)
