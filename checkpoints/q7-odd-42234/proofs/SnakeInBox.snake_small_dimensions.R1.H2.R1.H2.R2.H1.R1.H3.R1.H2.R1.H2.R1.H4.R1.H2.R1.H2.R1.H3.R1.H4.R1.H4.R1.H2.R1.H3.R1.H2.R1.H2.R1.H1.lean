import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762097385646) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 3408215) (lf 56628540137507) (lf 56628540137507)) (node (lf 139101174472885) (lf 128655746220096) (lf 139101174472885) (lf 139101174472885)) (lf 66526963769431)) (node (node (lf 1302663) (lf 141303956185273) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 10200743941) (lf 129205167038635) (lf 129205167038635)) (node (lf 141300197728441) (lf 139653681234026) (lf 141300197728441) (lf 141300197728441)) (lf 123710025162911)) (node (node (lf 84628054144109948558278664) (lf 141304358969537) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97318524526761) (lf 15704342535) (lf 97318524526761) (lf 97318524526761)) (lf 99135164195684672269221896) (lf 57731273498697)) (node (node (lf 10805829783) (lf 3178789) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 100066832859176) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 68726792478821))) (node (node (node (lf 172037) (lf 132507192074417) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 3359079) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356211743) (lf 117661971955796) (lf 35738356211743) (lf 35738356211743)) (lf 136903762043093)) (node (node (lf 1204243) (lf 16980476092) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 14362001413) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 106390194929471084095537184)) (node (node (lf 6789122479188201341064) (lf 9482770506747171569856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286613) (lf 12214255633) (lf 33538930286613) (lf 33538930286613)) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 53330676293657) (lf 3178801) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614182553) (lf 102266661453876) (lf 136901614182553) (lf 136901614182553)) (lf 101553901283135817486237712) (lf 130307900350637))) (node (node (node (lf 1122313) (lf 991333) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 3408241) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117039) (lf 136353804124246) (lf 140200686117039) (lf 140200686117039)) (lf 9150593986187843240136)) (node (node (lf 117110136283283) (lf 17114718431) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 16912449541) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 1876069)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396146674501730326) (lf 15301640209) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 1335331) (lf 3522875) (lf 1335331) (lf 1335331)) (node (lf 103916399583387) (lf 109963377180726) (lf 103916399583387) (lf 103916399583387)) (lf 1744981) (lf 1957999))) (node (node (node (lf 9887797121271134814212) (lf 1892567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 3391869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738221944865) (lf 138553498501216) (lf 35738221944865) (lf 35738221944865)) (lf 68725987057693)) (node (node (lf 47832447049751) (lf 70926889590897) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 12885426183) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 61029808136231)) (node (node (lf 85837127663781805736280084) (lf 3227925) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (lf 15906513101) (lf 1630363545496281130)) (node (node (lf 125905692565667) (lf 3457353) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311925) (lf 14631256122) (lf 68723839311925) (lf 68723839311925)) (lf 1540282755513507862) (lf 140203907735787)))) (node (node (node (node (lf 1204357) (lf 62129856716849) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3539287) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100905971869) (lf 139650862661696) (lf 139100905971869) (lf 139100905971869)) (lf 66526426882073)) (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 12080021509) (lf 129205167022243) (lf 129205167022243)) (node (lf 141300197630113) (lf 138555109113976) (lf 141300197630113) (lf 141300197630113)) (lf 140202699612375)) (node (node (lf 84628054252200188107194376) (lf 141304224751857) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030849705) (lf 16643981319) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 62129454243881)) (node (node (lf 12819095707) (lf 3227943) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719513) (lf 116559507521576) (lf 106115288719513) (lf 106115288719513)) (lf 16040714439) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 141303419347121) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 3506535) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705591) (lf 126458065109076) (lf 69823216705591) (lf 69823216705591)) (lf 123709622509721)) (node (node (lf 10403094675) (lf 69826438225983) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 15033171973) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042054213) (lf 141302345490649)) (node (node (lf 7969822190145161576584) (lf 3162371) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 12885426193) (lf 101716973625493) (lf 101716973625493)) (lf 1663051) (lf 128108608659657)) (node (node (lf 123705863954589) (lf 3375413) (lf 123705863954589) (lf 123705863954589)) (node (lf 9150418326558640242840) (lf 117659824472116) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 123709085573321) (lf 132507057823949))) (node (node (node (lf 79791760605864921497911300) (lf 1024085) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 3506545) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551866551) (lf 15302606948) (lf 140200551866551) (lf 140200551866551)) (lf 9150593986187843141784)) (node (node (lf 117110136348821) (lf 1153061708313116862) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 1187847) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819308727) (lf 15704342545) (lf 12819308727) (lf 12819308727)) (lf 6241755211) (lf 132506789159081)) (node (node (lf 11476967587) (lf 3375425) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844155546) (lf 123157516910646) (lf 855787295844155546) (lf 855787295844155546)) (lf 14497259716) (lf 62129856897103))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 3408255) (lf 1400875) (lf 1400875)) (node (lf 96718788228421268288176160) (lf 131956697071716) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 70926889525313) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 14227767303) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 13208364209916567142438)) (node (node (lf 10805813397) (lf 3424537) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136281) (lf 116558433779736) (lf 66524279136281) (lf 66524279136281)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 125906229469349) (lf 3260747) (lf 125906229469349) (lf 125906229469349)) (node (lf 95509714830349899516968988) (lf 128655343566906) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 122610110881991) (lf 132507192058063)))) (node (node (node (node (lf 1335431) (lf 111225898279995991998988336) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 3318163) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808194401632412) (lf 123158724870216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426865737)) (node (node (lf 139273) (lf 8389369917) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 12482723845) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595480224) (lf 8265145767599913156766)) (node (node (lf 119307280507029) (lf 141304224686273) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 17046683655) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906183) (lf 66528037642341)) (node (node (lf 14966841503) (lf 3424553) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 125355600674856) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412361) (lf 110016824868412175078228012))) (node (node (node (lf 73735) (lf 141303419117745) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 3441003) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216672799) (lf 138552693194836) (lf 69823216672799) (lf 69823216672799)) (lf 123709622493337)) (node (node (lf 29138736029715) (lf 14093889002892771967038) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 15435874309) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 141302345441489)) (node (node (lf 32437673615379) (lf 3227907) (lf 32437673615379) (lf 32437673615379)) (node (lf 101167217803412) (lf 14227767313) (lf 101167217803412) (lf 101167217803412)) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 106113677893785) (lf 3408183) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638710399003) (lf 126455917625396) (lf 34638710399003) (lf 34638710399003)) (lf 132505178579145) (lf 139104127590605))) (node (node (node (lf 7379454313395251101828) (lf 696373) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 3408249) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371810785588751548590) (lf 16644784248) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 14899962010)) (node (node (lf 7822230220957683957892) (lf 70927023841377) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 10201653272) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 129757943210148)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 12819292327) (lf 16643981329) (lf 12819292327) (lf 12819292327)) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 55528357437477) (lf 3506497) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026805) (lf 131953610063926) (lf 35738222026805) (lf 35738222026805)) (lf 14295793812) (lf 69826438324327))) (node (node (node (lf 253969) (lf 13872528070709319761976) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 3539327) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691421857) (lf 128658296356966) (lf 106115691421857) (lf 106115691421857)) (lf 69825364418639)) (node (node (lf 7895918115861830975622) (lf 70926620958785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 1785863) (lf 35737416605737) (lf 35737416605737)) (lf 8486466154191170060422) (lf 15638257831)) (node (node (lf 1302559) (lf 3162395) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 125354526933016) (lf 31339638497305) (lf 31339638497305)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 8412526037914533249156) (lf 3490127) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472891) (lf 139650460008506) (lf 139101174472891) (lf 139101174472891)) (lf 14967038151) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 141303419363565) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 3490145) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244535) (lf 131954818023496) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769369)) (node (node (lf 1187977) (lf 17181941996) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 13422362629) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 1843297)) (node (node (lf 119307817394325) (lf 141303956119745) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 11274616849) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 53328528793625) (lf 3260715) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280857) (lf 136350717116456) (lf 136901614280857) (lf 136901614280857)) (lf 62127843418185) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 9445818464107209818288) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 3309933) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117051) (lf 125358687682646) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930377)) (node (node (lf 99516071190675) (lf 17249067231) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 16107044869) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 1153045214564909216)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772698647) (lf 1785873) (lf 31339772698647) (lf 31339772698647)) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 7084274890716363292816) (lf 3522871) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834534455803985946) (lf 138550545711156) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855378520966094717072) (lf 8855504637150434525356))) (node (node (node (lf 237573) (lf 2039991) (lf 237573) (lf 237573)) (node (lf 128105521225897) (lf 3506553) (lf 128105521225897) (lf 128105521225897)) (node (lf 9371806279240076607646) (lf 126458870415456) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332555767885)) (node (node (lf 30238650343447) (lf 70927023808577) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 12080701492) (lf 16040468655) (lf 16040468655)) (lf 47834057990211) (lf 1892455)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 17046683665) (lf 31339772813353) (lf 31339772813353)) (lf 14027432139) (lf 1925227)) (node (node (lf 95119098552483) (lf 3195205) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504349) (lf 105565599039546) (lf 33539064504349) (lf 33539064504349)) (lf 52232775720983) (lf 69826438324271))) (node (node (node (lf 9961593105864873607174) (lf 16712016089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 139269) (lf 102816082665643) (lf 102816082665643)) (node (lf 141300197744825) (lf 139653412798566) (lf 141300197744825) (lf 141300197744825)) (lf 123710025195727)) (node (node (lf 31338296188951) (lf 141304359002337) (lf 31338296188951) (lf 31338296188951)) (node (lf 91880723694654925561987088) (lf 15301640199) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3522845) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 136349643374616) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 62129722712165)) (node (node (lf 56627600613411) (lf 3375445) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021037) (lf 14631305280) (lf 139100906021037) (lf 139100906021037)) (lf 48934106603593) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 286725) (lf 9372022478413690945710) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 3424599) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472877) (lf 131954281152576) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348761)) (node (node (lf 1433735) (lf 141303956054201) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 10201636888) (lf 102816082649251) (lf 102816082649251)) (node (lf 141300197728433) (lf 136355548954736) (lf 141300197728433) (lf 141300197728433)) (lf 140202833862863)) (node (node (lf 84628054252200188107210772) (lf 141304358904033) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783085) (lf 15704580202) (lf 106114751783085) (lf 106114751783085)) (lf 99135754491495030974873608) (lf 57731273498665)) (node (node (lf 12819112095) (lf 3227941) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 102265856147496) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619) (lf 59930565189677))) (node (node (node (lf 303109) (lf 132507191877809) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 3408231) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823350956087) (lf 14631469140) (lf 69823350956087) (lf 69823350956087)) (lf 119311441764505)) (node (node (lf 1543675923) (lf 140754468831420) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 14362386518) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 106390194929471083827036192)) (node (node (lf 7969714099905612644488) (lf 9482770506746634698944) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 12215001142) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262138234951729288) (lf 66527500509225)) (node (node (lf 87045020344130017658339344) (lf 3211569) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7084382990303170461848) (lf 105565196386356) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 101553901350691461298487312) (lf 139104127639757))) (node (node (node (lf 40134926082057) (lf 991317) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 3441009) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117023) (lf 138552827412566) (lf 140200686117023) (lf 140200686117023)) (lf 8265118743802991411352)) (node (node (lf 99516339658901) (lf 17114718399) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 16912523388) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 7047258149)) (node (node (lf 120407194820755) (lf 3178761) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835849238) (lf 15302008932) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1679437) (lf 128108474212521)) (node (node (lf 2617548835) (lf 3277117) (lf 2617548835) (lf 2617548835)) (node (lf 105015911211163) (lf 116560447045686) (lf 105015911211163) (lf 105015911211163)) (lf 6241820693) (lf 62129856929895))) (node (node (node (lf 1286289) (lf 1892535) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 70922862469153) (lf 139653010145376) (lf 70922862469153) (lf 70922862469153)) (lf 12839492372788570325020)) (node (node (lf 84023517546408279781031942) (lf 70926889590881) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 12886007872) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 1612349146718330950)) (node (node (lf 10805813403) (lf 3211543) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023607) (lf 102264782405656) (lf 66524816023607) (lf 66524816023607)) (lf 15906480325) (lf 13355938164705535279146)) (node (node (lf 125906229436579) (lf 3490121) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (lf 1540279456911376406) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 62129722695761) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 3178845) (lf 96218610196643) (lf 96218610196643)) (node (lf 7084401006900703232156) (lf 116561655005256) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287332425)) (node (node (lf 1695919) (lf 8658067565) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 12080685108) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7121298999747529801888) (lf 139654620758136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 122610245099679)) (node (node (lf 88520954929301) (lf 141304224751841) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 16644104312) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 66527500755017)) (node (node (lf 14966579355) (lf 3309863) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519) (lf 62129722662989))) (node (node (node (lf 1351813) (lf 141303419314385) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 3539303) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 128657088397396) (lf 69823216705583) (lf 69823216705583)) (lf 119311441666201)) (node (node (lf 10403111059) (lf 1720445434923434078) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 15033475168) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 123710025179297)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 12886089792) (lf 103915996881045) (lf 103915996881045)) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 106113677910169) (lf 3391797) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433495704) (lf 14631206964) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178595529) (lf 132507057823917))) (node (node (node (lf 110512261243017) (lf 1024053) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 3539313) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866543) (lf 15436824678) (lf 140200551866543) (lf 140200551866543)) (lf 122610245001371)) (node (node (lf 6641530511650192507012) (lf 2105473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 1105937) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416639143) (lf 15704662122) (lf 12416639143) (lf 12416639143)) (lf 7315497035) (lf 136904835670185)) (node (node (lf 11476983971) (lf 3408193) (lf 11476983971) (lf 11476983971)) (node (lf 103366643761306) (lf 125356540198966) (lf 103366643761306) (lf 103366643761306)) (lf 118761551593620) (lf 62129856897071))) (node (node (node (lf 1679517) (lf 8658034777) (lf 1679517) (lf 1679517)) (node (lf 32438613270563) (lf 3441023) (lf 32438613270563) (lf 32438613270563)) (node (lf 96718788228421268019740704) (lf 136354743648356) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 53332690001951)) (node (node (lf 118208171548823) (lf 70926889394241) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688749) (lf 14228185172) (lf 62125695688749) (lf 62125695688749)) (lf 127008023044291) (lf 1612349146650951718)) (node (node (lf 12684894365) (lf 3473689) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 117657945423896) (lf 35737953542185) (lf 35737953542185)) (lf 5436465223) (lf 131407411765419)) (node (node (lf 125906229502117) (lf 3293515) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187765) (lf 131953878499386) (lf 106115557187765) (lf 106115557187765)) (lf 14967054551) (lf 132507192058031)))) (node (node (node (node (lf 1597575) (lf 111225898279995991730552880) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 3375457) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298010295745849426076) (lf 125357748158536) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426865689)) (node (node (lf 270353) (lf 68726792364093) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 12483338298) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933327044768) (lf 9371954918371161129118)) (node (node (lf 119307280507017) (lf 141304224555201) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607913) (lf 17046757502) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013061) (lf 62129454227529)) (node (node (lf 8191210140627843104918) (lf 3457321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 126455112319016) (lf 136902151184565) (lf 136902151184565)) (lf 62127843434569) (lf 110016824881924623227781164))) (node (node (node (lf 188423) (lf 9445818464107210014928) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 3457387) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405495) (lf 139652204838996) (lf 106115691405495) (lf 106115691405495)) (lf 136903762026697)) (node (node (lf 29139004497941) (lf 14093889002892771967038) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15436128358) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 123709622460577)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366241058964) (lf 14228267092) (lf 103366241058964) (lf 103366241058964)) (lf 120410282221763) (lf 136904835915977)) (node (node (lf 123705863938201) (lf 3424567) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064422427) (lf 128654940913716) (lf 33539064422427) (lf 33539064422427)) (lf 132506252353741) (lf 139104127590573))) (node (node (node (lf 237585) (lf 2089209) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 3424633) (lf 128104984289445) (lf 128104984289445)) (node (lf 9371810785588751548574) (lf 16913219708) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 122060489179290)) (node (node (lf 1237015) (lf 70927023841345) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 11274616839) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 127558718357668)) (node (node (lf 4093878299) (lf 3162383) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552431766) (lf 16644186232) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 55528894308389) (lf 3522881) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026797) (lf 136351656640566) (lf 35738222026797) (lf 35738222026797)) (lf 118761551593620) (lf 61030076833871))) (node (node (node (lf 385041) (lf 17249018089) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 57349) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197744829) (lf 131956831289446) (lf 141300197744829) (lf 141300197744829)) (lf 69825364418591)) (node (node (lf 7896026205551489900678) (lf 70926084087873) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695672361) (lf 1785991) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489772093574) (lf 128108608413863)) (node (node (lf 2214846491) (lf 3195163) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119913) (lf 126454038577176) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 129758144315562)) (node (node (lf 8412526040113757855876) (lf 3178833) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 109964048269376) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846) (lf 131407411994799)))) (node (node (node (node (lf 873787397950718084) (lf 132507192107217) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 3514795) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356244511) (lf 136352864600136) (lf 35738356244511) (lf 35738356244511)) (lf 66526426767385)) (node (node (lf 1319057) (lf 140754468831420) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 13422862408) (lf 4094009387) (lf 4094009387)) (lf 5033730115) (lf 53332690051105)) (node (node (lf 101715094446217) (lf 141303419248833) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 11275477032) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 53330676293663) (lf 3309867) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 138549740404776) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192781) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 9445818464106941382832) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 3342701) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691372719) (lf 126458199326806) (lf 106115691372719) (lf 106115691372719)) (lf 123709622395033)) (node (node (lf 117108257235091) (lf 17249067199) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 16107217008) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 1153045214564843680)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 1786001) (lf 34638307581975) (lf 34638307581975)) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 8264866511433774596240) (lf 3359035) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414164371814563866) (lf 139650057355316) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906966672) (lf 9298240007368015970476))) (node (node (node (lf 368645) (lf 2089191) (lf 368645) (lf 368645)) (node (lf 128104984289417) (lf 3539321) (lf 128104984289417) (lf 128104984289417)) (node (lf 1581121) (lf 128657893703776) (lf 1581121) (lf 1581121)) (lf 68725987057749)) (node (node (lf 47830836387863) (lf 70927023743073) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 12214255623) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 61029942616135)) (node (node (lf 6241394717) (lf 3293455) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813337) (lf 17046839422) (lf 31339772813337) (lf 31339772813337)) (lf 13758980293) (lf 59930564976683)) (node (node (lf 99517145063587) (lf 3375433) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860085) (lf 109963645616186) (lf 68723570860085) (lf 68723570860085)) (lf 48934106488855) (lf 69826438291535))) (node (node (node (lf 1302673) (lf 16712016057) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 1187845) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691323553) (lf 131957099724906) (lf 106115691323553) (lf 106115691323553)) (lf 140202833862875)) (node (node (lf 48930482233367) (lf 141304359002305) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494582086001678942224) (lf 15301927012) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 48933703852103) (lf 1908841)) (node (node (lf 6375596055) (lf 3178785) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023577) (lf 138548666662936) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 68727060930667)) (node (node (lf 30239724216359) (lf 3391829) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021021) (lf 123158187999296) (lf 139100906021021) (lf 139100906021021)) (lf 66526426882133) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 548869) (lf 1974385) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 3473751) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472861) (lf 136352327729216) (lf 139101174472861) (lf 139101174472861)) (lf 66526426882121)) (node (node (lf 1695879) (lf 136904835801273) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 11274616837) (lf 129204361715875) (lf 129204361715875)) (node (lf 141300197728417) (lf 138554572243056) (lf 141300197728417) (lf 141300197728417)) (lf 140202833862815)) (node (node (lf 84628054252196339615170568) (lf 141304358904001) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849709) (lf 16107044871) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 66528037642343)) (node (node (lf 14966595743) (lf 3162407) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297269) (lf 105564391079976) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443) (lf 68726792478797))) (node (node (node (lf 565253) (lf 141303419347177) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 3424615) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956079) (lf 123159530176596) (lf 69823350956079) (lf 69823350956079)) (lf 123709622509769)) (node (node (lf 1812127763) (lf 2089087) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 1785861) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 106390194929469984315408416)) (node (node (lf 7969822190145161576596) (lf 9482770504547611443392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 12482723857) (lf 103916265447589) (lf 103916265447589)) (lf 8560262142083443769480) (lf 132506789404901)) (node (node (lf 87046200935750735069642768) (lf 3244337) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405433594024) (lf 109963242962996) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 114912858317001) (lf 139104127639725))) (node (node (node (lf 79790579942186610048679940) (lf 991285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 3457393) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015911309487) (lf 139652339056726) (lf 105015911309487) (lf 105015911309487)) (lf 9150593986187843240088)) (node (node (lf 117108525703317) (lf 17114587327) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 17046683653) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 13134568226422339960868)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973036613654) (lf 15435874321) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5436448843) (lf 136905372803273)) (node (node (lf 2886000675) (lf 3309885) (lf 2886000675) (lf 2886000675)) (node (lf 104466222637226) (lf 117659958689846) (lf 104466222637226) (lf 104466222637226)) (lf 12544200349672429617172) (lf 69826572574827))) (node (node (node (lf 1417361) (lf 1761463) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 3359103) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96718788228421268288241712) (lf 126459138850916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1826911)) (node (node (lf 87421443301523) (lf 70926889590849) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 13422362631) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 1612349146718330918)) (node (node (lf 10537361557) (lf 3375385) (lf 10537361557) (lf 10537361557)) (node (lf 31339772715033) (lf 105563317338136) (lf 31339772715033) (lf 31339772715033)) (lf 1062963875027697860) (lf 1630363545428901930)) (node (node (lf 99517413531813) (lf 3539273) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570810909) (lf 125356808634426) (lf 68723570810909) (lf 68723570810909)) (lf 12617996333166656798742) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 111225898279995991999184976) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 3277149) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298023808194401697964) (lf 117661166649416) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66526963769429)) (node (node (lf 927837191354318982) (lf 8389501021) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 12214255621) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9445602264933595545776) (lf 139654889193596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140202699612367)) (node (node (lf 84122774184073) (lf 141304224751809) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 16912449543) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 66527500754985)) (node (node (lf 12819095703) (lf 3375401) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 14631108648) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 68727060930637))) (node (node (node (lf 1613957) (lf 141303419314353) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 3359083) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 131955623329876) (lf 69823216705567) (lf 69823216705567)) (lf 123709622493385)) (node (node (lf 84672462880915) (lf 1720445434923434046) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 15301640197) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 141302345490641)) (node (node (lf 1269787) (lf 3195139) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 13422362641) (lf 103366442524836) (lf 103366442524836)) (lf 1486246156249423938) (lf 136905372803303)) (node (node (lf 123705863954585) (lf 3424565) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405299277976) (lf 123157382692916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132506252353743) (lf 139104396091597))) (node (node (node (lf 6198790635083801870468) (lf 827477) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 3252619) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866527) (lf 15705260138) (lf 140200551866527) (lf 140200551866527)) (lf 14899962058)) (node (node (lf 7822122132367603810436) (lf 70927023841401) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3260685) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416639127) (lf 16107044881) (lf 12416639127) (lf 12416639127)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 93469629776035) (lf 3440961) (lf 93469629776035) (lf 93469629776035)) (node (lf 104466155389082) (lf 126456051843126) (lf 104466155389082) (lf 104466155389082)) (lf 14497259668) (lf 69826572574799))) (node (node (node (lf 1679533) (lf 8121032793) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 3473791) (lf 58827831877675) (lf 58827831877675)) (node (lf 96718788228420168508112928) (lf 138553766936676) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 69825498701903)) (node (node (lf 118209782161559) (lf 70926621089889) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 14362001415) (lf 62125695688745) (lf 62125695688745)) (lf 7896134315035445444742) (lf 16040927463)) (node (node (lf 12684861589) (lf 3490073) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542169) (lf 14630977560) (lf 35737953542169) (lf 35737953542169)) (lf 6376005711) (lf 130857723322570)) (node (node (lf 6641602578041397330052) (lf 3342667) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187757) (lf 136351925076026) (lf 106115557187757) (lf 106115557187757)) (lf 122610110881943) (lf 140203907735759)))) (node (node (node (node (lf 1335443) (lf 111225898279994892218925104) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 3440993) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808193998979228) (lf 126457259802696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526963769417)) (node (node (lf 401425) (lf 14020102025498287898684) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 12885426181) (lf 1417261) (lf 1417261)) (lf 9445602263833815416992) (lf 9371954918370892693662)) (node (node (lf 119309428007063) (lf 141303956250849) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 10200743953) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 62129454227497)) (node (node (lf 1318945) (lf 3522857) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 128654135607336) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192783) (lf 132507057873125))) (node (node (node (lf 319495) (lf 9445818464107210014896) (lf 319495) (lf 319495)) (node (lf 89464347790445215167578120) (lf 3539307) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691405487) (lf 14631485526) (lf 106115691405487) (lf 106115691405487)) (lf 119311307448473)) (node (node (lf 46731190542357) (lf 1720444884026638398) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 15704342533) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 1153045214564909264)) (node (node (lf 1270031589472165906) (lf 3350935) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 846777897163456660) (lf 14362001425) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 123708011454621) (lf 3473719) (lf 123708011454621) (lf 123708011454621)) (node (lf 1414164371881812010) (lf 131953475846196) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353737) (lf 9298240007368016167116))) (node (node (node (lf 368657) (lf 2040039) (lf 368657) (lf 368657)) (node (lf 101716168319113) (lf 3449251) (lf 101716168319113) (lf 101716168319113)) (node (lf 9371810785588751483038) (lf 17047437438) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 14698496154)) (node (node (lf 30238247673875) (lf 70927023808625) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 11275395112) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3211535) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 16912449553) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 9150666052579047833768)) (node (node (lf 88253503491431971867082756) (lf 3547567) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026781) (lf 138550679928886) (lf 35738222026781) (lf 35738222026781)) (lf 1761367) (lf 61030076833839))) (node (node (node (lf 647185) (lf 17249018073) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 1105925) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691389105) (lf 136354877866086) (lf 106115691389105) (lf 106115691389105)) (lf 12913153249393488019486)) (node (node (lf 7896026205551422750854) (lf 141304359002361) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446957) (lf 15033171975) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489704943750) (lf 16040911047)) (node (node (lf 4228128799) (lf 3244315) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119897) (lf 128653061865496) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 130857655943338)) (node (node (lf 1368103) (lf 3211601) (lf 1368103) (lf 1368103)) (node (lf 103916399665309) (lf 116561118134336) (lf 103916399665309) (lf 103916399665309)) (lf 1777753) (lf 140203773485263)))) (node (node (node (node (lf 1089541) (lf 141303419363561) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 3391845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 138551887888456) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509781)) (node (node (lf 1450129) (lf 17181941948) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 14227767301) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 53332689952801)) (node (node (lf 119309428007061) (lf 9482770506747171700960) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827363070096) (lf 12080021521) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769540) (lf 66528037642313)) (node (node (lf 35736342732825) (lf 3326251) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 139649252048936) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192777) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 9445818463007429755056) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 3285391) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691372703) (lf 128657222615126) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930329)) (node (node (lf 99516339626131) (lf 141304358887615) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 16643981317) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103861798) (lf 15033171985) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 8265006124671624773776) (lf 3391803) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105016045559979) (lf 102266795671606) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906933904) (lf 9298226494919463764140))) (node (node (node (lf 630789) (lf 2089175) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 3187075) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356162593) (lf 131956428636256) (lf 35738356162593) (lf 35738356162593)) (lf 53332555767837)) (node (node (lf 47832447000599) (lf 70927023743041) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 12214919222) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 61029942616103)) (node (node (lf 4093878293) (lf 3326223) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 92369177608216) (lf 66524279136309) (lf 66524279136309)) (lf 15906480331) (lf 61030076604459)) (node (node (lf 125905424130211) (lf 3408201) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977645) (lf 116560715481146) (lf 35738221977645) (lf 35738221977645)) (lf 52232641372183) (lf 69826438291503))) (node (node (node (lf 1433745) (lf 16711884985) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 1089553) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197744817) (lf 136355146301546) (lf 141300197744817) (lf 141300197744817)) (lf 123710025195679)) (node (node (lf 31337759301641) (lf 141304358969585) (lf 31337759301641) (lf 31337759301641)) (node (lf 91882494649641645491191824) (lf 15435874311) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 57729259986953) (lf 62129454243941)) (node (node (lf 6375858207) (lf 3211553) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 139648178307096) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 62129722712141)) (node (node (lf 56628003282983) (lf 3424597) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557138605) (lf 125357211287616) (lf 106115557138605) (lf 106115557138605)) (lf 48934106603545) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129856913457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 3490135) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100905971885) (lf 138551351017536) (lf 139100905971885) (lf 139100905971885)) (lf 48934106505241)) (node (node (lf 1433759) (lf 1153058409375531192) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 11275378728) (lf 129205167055019) (lf 129205167055019)) (node (lf 141300197695649) (lf 139654083887216) (lf 141300197695649) (lf 141300197695649)) (lf 122610245099727)) (node (node (lf 84628054252200188107210760) (lf 141304358772929) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783081) (lf 16107233392) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 62129454243913)) (node (node (lf 10671579287) (lf 3211559) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719529) (lf 109962437656616) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 141303419347153) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 3457383) (lf 1384489) (lf 1384489)) (node (lf 69823350956063) (lf 125358553464916) (lf 69823350956063) (lf 69823350956063)) (lf 136904298930391)) (node (node (lf 10134659219) (lf 70927023595583) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 1785989) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 123710025179345)) (node (node (lf 7969822186296669536392) (lf 9482761497348356702400) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 12483436602) (lf 103916265447573) (lf 103916265447573)) (lf 8560262142083443753096) (lf 136904835916005)) (node (node (lf 87046201075363972919820304) (lf 3309873) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9150449853405433594008) (lf 116560312827956) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132505178595533) (lf 139104396091621))) (node (node (node (lf 79791760533807327459983364) (lf 1024101) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289447) (lf 3482023) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911309471) (lf 15034171488) (lf 105015911309471) (lf 105015911309471)) (lf 9150562459341049888920)) (node (node (lf 117110136316053) (lf 140203773386943) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 17046741118) (lf 4228259887) (lf 4228259887)) (lf 8412670170696942895236) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 15436226662) (lf 105015777091751) (lf 105015777091751)) (lf 5167996997) (lf 136905372803241)) (node (node (lf 11208532131) (lf 3350935) (lf 11208532131) (lf 11208532131)) (node (lf 104466222637210) (lf 14631223350) (lf 104466222637210) (lf 104466222637210)) (lf 119311307415701) (lf 69826572574823))) (node (node (node (lf 1679505) (lf 1144050660230742198) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 3383707) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96718788228421268288241696) (lf 128658162139236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 53332690001999)) (node (node (lf 100615582834835) (lf 70926889525345) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 13422878792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 1612345848116068390)) (node (node (lf 12684861595) (lf 3408153) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136297) (lf 109961363914776) (lf 66524279136297) (lf 66524279136297)) (lf 1695823) (lf 131407546245323)) (node (node (lf 125905692598437) (lf 3162443) (lf 125905692598437) (lf 125905692598437)) (node (lf 95509714816837451367415836) (lf 126456320278586) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1540282755446259734) (lf 140203907735783)))) (node (node (node (node (lf 1204359) (lf 111225898279995991999184944) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 3277151) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298023808194401697948) (lf 14631370824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287332377)) (node (node (lf 1187857) (lf 8389500989) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 12214902838) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545760) (lf 140202699612319)) (node (node (lf 101715094462613) (lf 141304224686305) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 16912539772) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 14966579351) (lf 3408169) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 123156577386536) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 68727060930605))) (node (node (node (lf 1105927) (lf 132506789224625) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 3391851) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 136353669906516) (lf 69823216672815) (lf 69823216672815)) (lf 136904298930389)) (node (node (lf 1220629) (lf 1720445434923302974) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 15301910628) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 123710025113761)) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524820) (lf 13422960712) (lf 103366442524820) (lf 103366442524820)) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 123708011454623) (lf 3359031) (lf 123708011454623) (lf 123708011454623)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 139104396091565))) (node (node (node (lf 7379382255801213173892) (lf 827445) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 3375481) (lf 101716705222821) (lf 101716705222821)) (node (lf 7084410014100092207262) (lf 16107913328) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 122060489179290)) (node (node (lf 7822230218758660702340) (lf 70927023841393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 10200743943) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 129757943210180)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 16107315312) (lf 105015642742935) (lf 105015642742935)) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 1351717) (lf 3473729) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 128655075131446) (lf 1548349) (lf 1548349)) (lf 118761551593620) (lf 69826572574767))) (node (node (node (lf 918828892453732484) (lf 8121032761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 3506559) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691421881) (lf 139653278580836) (lf 106115691421881) (lf 106115691421881)) (lf 69825498701855)) (node (node (lf 6715326495144419672198) (lf 70926621089857) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 14362402902) (lf 62126769446959) (lf 62126769446959)) (lf 8486430125394151096454) (lf 15638257863)) (node (node (lf 846764701413228692) (lf 3522841) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 66524816023605) (lf 123155503644696) (lf 66524816023605) (lf 66524816023605)) (lf 7449747535) (lf 130857723322538)) (node (node (lf 8412490009117514285188) (lf 3359055) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187741) (lf 138550948364346) (lf 106115557187741) (lf 106115557187741)) (lf 14564384967) (lf 140203907735727)))) (node (node (node (node (lf 1597587) (lf 132507192107241) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 3473761) (lf 100617059360931) (lf 100617059360931)) (node (lf 1564735) (lf 128656283091016) (lf 1564735) (lf 1564735)) (lf 53332287234073)) (node (node (lf 663569) (lf 141304224653501) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 12885991488) (lf 3288703019) (lf 3288703019)) (lf 1597507) (lf 9371950412022486253726)) (node (node (lf 101715631349909) (lf 141303956250817) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 10201735192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 66527500738633)) (node (node (lf 35736342749209) (lf 3195179) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280873) (lf 131952670539816) (lf 136901614280873) (lf 136901614280873)) (lf 53331750395977) (lf 139104396091627))) (node (node (node (lf 581639) (lf 8892402629997261095088) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 3178861) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691405471) (lf 123159664394326) (lf 106115691405471) (lf 106115691405471)) (lf 136903762026649)) (node (node (lf 83418980840616371454885892) (lf 17249067247) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906250925) (lf 15704563818) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 1013431976446263456)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 14362484822) (lf 1499191) (lf 1499191)) (lf 129207314784459) (lf 128108608430249)) (node (node (lf 123708011454617) (lf 3506487) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414164371881811994) (lf 136351522422836) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8265082710607389065360) (lf 9298240007368016167084))) (node (node (node (lf 630801) (lf 2040023) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 3473785) (lf 101716705222793) (lf 101716705222793)) (node (lf 9371810785588483047582) (lf 125359358771296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 122060489179290)) (node (node (lf 47830433718291) (lf 70927023808609) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 12080021511) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558581) (lf 16912621692) (lf 35737953558581) (lf 35737953558581)) (lf 7315628109) (lf 9150666052578913616040)) (node (node (lf 88255274378863047984037892) (lf 3178821) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311931) (lf 139650191573046) (lf 68723839311931) (lf 68723839311931)) (lf 52232775721031) (lf 69826438324303))) (node (node (node (lf 647215) (lf 17249018041) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 1089543) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115691389089) (lf 138553901154406) (lf 106115691389089) (lf 106115691389089)) (lf 123710025195735)) (node (node (lf 1253401) (lf 141304359002353) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 15033491552) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 15503777959)) (node (node (lf 6375612447) (lf 3277083) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 131951596797976) (lf 35737953443865) (lf 35737953443865)) (lf 100949364644900102929465414) (lf 1941613)) (node (node (lf 30239321546787) (lf 3342673) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021045) (lf 117660629778496) (lf 139100906021045) (lf 139100906021045)) (lf 53332287348821) (lf 140203773485231)))) (node (node (node (node (lf 73733) (lf 132507192074449) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 3424613) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356211759) (lf 139651399532616) (lf 35738356211759) (lf 35738356211759)) (lf 119311441764553)) (node (node (lf 1712273) (lf 140754468831420) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 14228168788) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 106390194929471084095537232)) (node (node (lf 101715631349897) (lf 9482770506747171700928) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 12080783412) (lf 1482805) (lf 1482805)) (lf 7969930299079227113608) (lf 66528037642281)) (node (node (lf 53330676293661) (lf 3457325) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184537) (lf 100067638165556) (lf 136902151184537) (lf 136902151184537)) (lf 101553310987325458780586000) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 1024121) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 3375473) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117047) (lf 131955757547606) (lf 140200686117047) (lf 140200686117047)) (lf 136903761928345)) (node (node (lf 117108525670547) (lf 141304358756543) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 16644087928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 1153045214162190496)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973103861782) (lf 15033573472) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 8265006124671624741008) (lf 3440955) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105016045559963) (lf 105565330604086) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609772716176) (lf 9298240007367613317292))) (node (node (node (lf 368669) (lf 2089143) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 3219847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738222010417) (lf 136354475212896) (lf 35738222010417) (lf 35738222010417)) (lf 68725987057741)) (node (node (lf 47832446984211) (lf 70927023611969) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 12483354682) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 57731273252903)) (node (node (lf 6241624093) (lf 3178773) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558569) (lf 98966247473176) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 1630363545496281162)) (node (node (lf 99517413499043) (lf 3424585) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977629) (lf 117660227125306) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755513507910) (lf 132507192090855))) (node (node (node (lf 1695889) (lf 141303956185305) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 1187973) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115557171361) (lf 138554169589866) (lf 106115557171361) (lf 106115557171361)) (lf 123710025162959)) (node (node (lf 48932092846103) (lf 141304358969569) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645356941328) (lf 15436144742) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 99135754527527676485877828) (lf 66527500755045)) (node (node (lf 10805829787) (lf 3277089) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719541) (lf 98967321215016) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 62129722712109)) (node (node (lf 56628540153895) (lf 3359063) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557138589) (lf 126456722931776) (lf 106115557138589) (lf 106115557138589)) (lf 53332287348809) (lf 9372026984762365821102))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c5424d6791b2349e45786650ca22a9244fcd27113d35964228a889a4f29ec00e884510822a24556838103d20cc442f832d158a05b46a88ab90e7a344a370c6e11542001469381929ac70e7418982649a4f2a144308ab10df607d407b86ff0e162ab454c8d591a4e2a52201c40300dd35863128d5f8b6a246c35f46e182f201640008a731a722a8400280fb01f205e419d86e10325357653189fa93d335344ed46e1954203dc012801f13d20684554886110ba2ac4562884111b22ab44388a4f14ae250449d8a6513c222b437085051aae2a626adc4b90b9135660d08aa91aaf18944218a9d1aab12fc2e44d53871e07a412f4d5191aa1f1c43888ad1a9f293c6a6ca6714c927a654a8a8503ea27a46934d4b83d20cb2693ca7b14ea00744208843108a348c5568a9d151232cc0274d23908221145568a8903d20e3c13149e9950a016453c800114e6348c4f48ab1040634ca691c9e91562349c4208a99155a1354691873d13b62ae44a087c919a535263718d1d149d351e5298a55148534de4208843155a32cc54e4d2b897e1b4a693c743131132de52b887093df135437149e98e5626264208aac92e327841d9ca4714ad001600283b301ba2a346908a8d0e1a227e4318ab0841329e40018a7300f208244ab87d3949a26221d9c0051542016c0c9c8571579016e3868d24800b349c06e8a8d1a42349c06e8a8d044e03ec07c819514f6008c00f80050476264c49d8a57108a21c454488cb108220fc5568ac11a822a541bf8401091e0cb424a843b03d6226c3d38316800b349c06e8a8d01f603e40ca8179025a034c53d8a7500b229e4001800114e60b1402d8a91026625c44b9892b125e34ac4aa8963130e21c403c8209149e159c4a08a21000a1f4c0d08aa5156a2aa41d983cd050e023433e8192876729ec53a8447088a023202dc2c51a4e03741d980fb01f205e402c8a79000229cc6998a8d02f234dc02d8a95000a250442f8a4f158a211443888d5119a2a2446588410a5b2ae45608aad08c7100402ec7a7113d016e22e846108c621c4527894113760ed2002c2c502f2017402d805914f2001400089ef144204d44b8897312ee24ac497893312f626844b1898713d2069c17e87d30f9214b465b4d37858a0164001800114e634da6a2c8fb1131349e0bc8059000229cc6938d389a8712fc2934d3380f234cc4aa4d3b8a0a278e49e89e29a5f24ac4b8813493331e7444d43b383ea0b2c4cc8d2f03fe2a341d9870d1a43216455e43b3951a05e469083b301f603e4069805914f2008c010801f14e608ec4c6898f1326250449b893b13fe28844d58a5706462a2442c8abd10e2210441f8aad158234ec69e807912a624ac4bd8d41152a069c1bf88d706a610fc5624d41919623bc55c8d3f8f4e226269ec4dd0bbe15d43714d3b82f201640008a731a73038c69989629a5f05e41658059000600045398d2f1a6f082469ac9871a6724bc4b981349a63280c52a8a6a9a5f2ac406e8861154126660bc80590002266409a4d2d86fe34a2691c025003e348a694c4010929266611682cb01f603e402d8a79000629cc4b8897312ee24ac497893312aa258c4c3899900f209d46948a8d0fa628844a08a4f10b22af44388d2b934225ec02d805914f2118c0d388ed05f934a606e8d2783fe2a84692c8611561348e282856b0a111f4e001800114e6038c10484dd0fa61b8a690c05b00b2000c000813304e6347e4bb8a3d133134765338a209a3713042e3833307fe34661fe806e9a2f0b0c1394d1593ce29744eb4d138da61b442b187ab00dd344636986d10ac6130a687c2890ee934363bc87609a1723344564a2d94ce28b2684c55d056201ba683c55d0ca934165108a671319340e2ae88989a031134225808c99ff038406f8cf699fb0cf43728cfb936a33e65238a2699ef08041018cc39986001a67ac3c719e706443284cf1828e1942677c437078d33b606e833e99d707fc19e49f993fe25044fc4ce98daa1b3c3a081ec99cf0fec6684ce58ede1dd415e855d00dd338e17081cc929301840d2894914be25f2670c95519bf018466ec92f1291336e3e186e4925324a40034cd98a7a1dca66bca4f19ab299c4d74cd394421b8a668c7a50f4601ba667c53b199b1a343264ccb87d60f1a664c4291159331e26f8cc58a721292661c079125a297c4aa4cc192aa01e265fc4a10ed932f60f4804b04c532e606385ce992f325c6018bbf1972326c1b3836906aa2e145b2884110862ff465e8bf4992f32fc5e88c7306c621c437d8c970e16210c3678c19097e329a65fccb906aa0d8c1bc837b06de2e7c5c08b611082210c5e58bc3197b07a465dc0c7066132e643886fb192e1c1438e88430d9e30a425f8c14996f137433385950aed32d637d87050e161c3460c8b97196712fc658c1e90da532be5d88705176932966528c9c995b0dbc5df4ca5993e32940f48cab977e32a61bc8b80994f30a43828c2c994b327c1b3836303d22e12651c5f51926172425f8ca1994230dc30a8c0c994318043028c10993f0d541968c9d99362efc1b78b9e99370d741b18ba29933325c6358c750dfa320a64bcc9718ca1c146344c978dfe1c446394c959872180462b4c939926325461086011849325630685fb186d324e6178c410bee317a648c8411086309a647c029015205940a4807b00dd) (ReplayFast.packedGroup 6 0x8400f810912ca2504532892f107e2b1456088af122634ca000c021003e0dec084896512d225b44a08939127a29944e68a59000210fc6d24d8d9b1a21c2000c8cb0002369642f8ac49b47016c4b1c0dd100f216454643b1882e04b41b68963079e0ec44034d3b9a7628a26b0c4d71aaf1f1c3714d3989ae1b9a4f4c9e9115934ce3348aa894f31f1c37e86e494e7135c2ef4001800211aa02cc669115d000602c8a79000229cc45788ad0ce20b246994d2181ba2a343048d2080b705e402c800114e6016c19b8d38887f10fc6c449ab9a9a284a4b1c0230042007c084832301fe259a07dc2e10119016e550812d151a03ec54a805b10ae2af44b1892f1589258e20b8429152221146658a88925f20fc6ab490191ae19b4351856f8ade22aa07fca631355016e001817901ee008400f890101fe0ce4497810912ca25b44a0893d14ca296402d89629aaf2b044228a8912ab10046b04463804a007c37d89550a12167455c405b90ae2af40fa8a7b14ea00746ab804f00b6233446a8ac1157221044228aad08c62a22691c4011145016e43886fb00b6348c5424d579b46235c6ab4da39b4a355e0c98aa8943b214454441939082355c55640ff800603fc0c9486b94c6287207fc90101fe215c55e86190c362aa454c89630bea215c55e886b1b45369e3d7806e9b4721845588d91115e22b433287c7157236862da86b49b2f33544c64901800605e4010801f1196368c19c8d97021225944a08a651b422aa44808da580b229e40008a73115e22b433682cf1a65368648989191b41368e0018d970325240656288fb120236865608d9f907e2af26cec1091b3729646ccca1b12d9064e69a8369032534d6010801f021234d44b24d9790ae2af430c8aa9122636226cac6fb0dfe1c345568cb31509364e3e886ea9b2329ac49c89b30679361e25d85c89a0326bc53389c881f72a8449780fa94a724e4529497b925e2a824b9ca5314aa27324aac72d0e8e2ac40ff8a84925f064c2fa86130c362a7454c85c9097e262207dca8d06c2000c010801f021225944a089af12f6105c07d833c8267064422b40fb882e25a449c89cd12ca2504532817901f62b046c3841714f629d402c8a79000229cc233846b07ae0b14548813312e624bc4aa80790ace34045628d8f915e15d44564d8d91e235bc554497b92ca25044d7897b10ba2b1469bc42306790ece46588f511ee2af455c887107661bec38e8845150a2a6469b8a8892f705e419d80fb158225ec6c3c8e5032525ee4b48939139a04b423383cf07ae201e1e38a9081f725b449e8a5912d224e44e689651282299407d885d158a064c21fc8d908d622b443882e90f821bec403884115722ab43d3883481f7232c23582c501f62b1447a80f91aca2af207dc8cb00b229e40008a73115e22b42ba8d3281f3232c47a88f7157a2ae443882f70df61c745428d371531000e0bc80d301f6000c06e80f9087d14be1f883c6887f2a54546819514f629d44bd8aa91b0e105c21f843b087a2b14046852f1a41362e3a38ab88a5f19a453d8a75003a235c4578a6b1272280c4208843108a20fc2ef8aad153a2a2456084cd08020dfc197832d018203240f581e3003601bc25c852f0949361e5468d21152a2a346c38d89907e2b026c3ca7b108a2a24200837f1afe122c196835312220b54159823d062d25ee02c8a7900021a640d38d2f12f536166a788ae9b071f344554d81928229944574d7f88020dfc24740f983422aa400180dd151a04b407c8d21082e211441f8d6f15122b04562841d152235f61fb83c69af713046bcc5d11aef0cac36a4d7599f21b9a6b3ccf90dc903e600180dd151a03ec07c812d1a420684554885f158a21044218845107e23645568a9d15122b044318d67156229944a08a4f10e232d46b9c90f1a7d0ece011801f05ee1c7c11883b310e135c649d89929adf29ec00e8841108a20fc5568a89158223e4002c89d1132101c20480049adb19dc32840039542000c0c940e3896a1722001c003082e2a840968845107e2a2456080e3152a10046b08ac519962a442148d6990ca2a326b0c8fb113935663d9806e81c72a84071896390ba2b12071c17900b20004539841d084604cc071897314be258a530ca6314c1000e55080030325349e6a689a880072a8400180fb01f205e402c800114e634e4011801f1a4e2a144308ab10e1a08dc4c68d35928226bc19e43b38766264a693c12d10c221745588ac5032a0cf44d789b3128224e45278a6b1a6a1c1437f870b15722ab454c8d59152a358455488d71a4d350646c8ac49a6b21144388a89108220fc5568ac103d2350454a889f88021b861c7832c800b1ec4037400382f2034c00286e101ba227c5468a8503ea0164001800114e60b341028987125e25cc099841710be0d4c5628387083a2a5244fc6e101ba2a3469080d302f203e407d80050dc2037444f86fb151a2a140fa819510c6217c5588ac50dba1b7c38286ff0e162ae45568a991ad22a541c3831306a6354c2198a89152234d41e783db092a24445604d698342236455488ad0b6a29ac49c8a03108620fc2ef8a9d15821994316890f0d69227e546889f1a4134d602c80230042000c0008a73064626a44a089bb076a0b2c69a8204913f35a444f4d6b87ee2b026b4ca8d150a07d420b884515120e041a9489f951a)) (q (ReplayFast.packedGroup 6 0x27a633f86b493c3031c318812493770c4c24649a985c609924c9c83d13130b6441949638416098a21fca4713c10e36214805880bb108c4564005957a0004540805d06aa0e3442c8a8d087e221c0028a89109e0d6455687411509001644386fb10a62b1442a8ab110ae2a84012801f127a001454e884d155a1ce439f8ab915321f1c26b84639a761b8a21fc853158a215455888571542009401085f50c6e18fc31e8a9d15322aa4428899309ae19a45448a950bbe362c5008d5d0b890ec64a089ff0bbd0e3602e8abd10b22a341c68a8910960d5c560890d15290e361c68859151a21d41aa8001150224f454e8849109a2b04556890d152a0d7c5428d4b03d2225c368438d871a2a24427884b155a2b043a0890d150a0dac54a438d90fe232c4c48a9d109221345608aad121223d4485890d0e7e1c9c55c8ac515522a5454c8ab1087e182c4f4405d957a000454083b1151226ec428884f10962a745568ac10c6e0174443885910aa214c37d87390e7e1d045468ab1158a2ae454c8a8503fe1f1c2318d050dc901760008a81004600841c6839f07422a3454a8a8510aa214c5588ac503fe108c19e89af128226344d4896306462ae41e7805c93f3250451086e693772af41d88a8900022a04428884f10962a745568ac10c6e242c4868aa9152a215c55085c9097e2a642ff8992926f19a4480c423115d118e011801f03fe1c3c11b43b180022a041d88901000a24dc31f863d08c62a645548a951327216442a8853151a2ac4562842309ae237c4c7c66900b225ee69885de92db295450149378732008c00f888710b2215449e86fb151a2ac454e884d155a1d0439f8a85153207fc26b86e71a0a08da002c3990bea221c49e8a9d0bf20012480c87500022a044808aa912162b04424896c92030ec449b88cb00022a044bd8989153a21244268ac1155a242447a890d0e7e1c9c55c8ac512022a524c4c001127a2a024bdc8cb0732216442a8853127a2a345588ac5153a19a4424884d15822ab4484890d15722a543e38423115627a45328a6b1532250449c898d1366258c19e8a8503ea32f249bc001150217d449b896d927a2a7249bc5f71b45118e0008a81073224dc31b863f0c7a2a7454c8aa908c6263a49bc88710aa214c31b863f0c7a2ac45628a9d15322aa426b898f0cd227e42ef480794ce27fa231c9fb126e118c40349638046007c38480f8927b031c2e6490195322ac44f4843f8846201a07cc2f7047500164268a990e7e2ab2000c963157a10fc4b18abd1aca00044bd896301f2037406d8005152a2a3455e8a7b003a0dfc4208843107e2ab454e8ac108020cbc19686db819207ac03787b11141001655e8d65151a218c558885f158a2af44208843107e2ab454e8ac11312001450e8a85149e0e040f48941065a26ec1e783f7152210741db456f8b1e1aea104c1e90e7a1b42002ca7b003a08245548005121e15bc38f8ab884132364010801f034219a4084896512d225ac4b68941127224ec49e89ff14ca28544c98a590bbe0164455890110e210946b586db04111b7620484070db935a63828d4189ae1b8a07cc963157a211455080f91ad134d60f4873d0f2a1b4250ec8711b1a35022b7c37b0046008400f88cb10e2295c52c893b127a264c4b6823b02120bdc0d08ab9121e2aa20c9c56d0add03e65448963157a25ec07c8193152a20fc50e46dd8f5a01ba0c9caa114f621745628841108620fc5568a9d15821b740ca81a11552064c30e86b90d7e172444c867f09821e9c2dc46dd91b20da4010801f02121b741d9c96f10e224fc52d40f992c62af41b48a89154225ec46580f9152a0ecc56088fb12222b1455c886115621f1c38288711aa2293c19d894114421b92692c3eb06590ece4b18d9e81f3258c55e8369154225ec6cf8ac101f206845548d6f121e064c5628ab91532108c38e8d511a4903e64658963157a0da44bd8021003e04244b4896d127224f44e68a5910e21b7456283b301f20cec23546dd803e00840848965128229942118d35115a1b74692495d80f224d44ae4dad92b224cc5078674901322cc23588090d45258e4b183b09b570f6c1db4da98b3a1a8a6d3ca2114ce276a6c5c65b143b34cc56049e9804a007c2ce87070f8e27a4284498f804a00842e2865b158222742008a1c88c727744c780250046007c37d8463046e1424542859d1b1536963ed88aa9b472aa448588491581348633288ae92f734844bd4d898f5201ba699c4011139265652d8237132324fc4ca43b190ae2a8202dc7c70dd5000e52a89908003000c0bc80d300b603745468d211b462af400083b1087f0df41ba837b150a2a2454a83551a650ec620b8021003e04244b5893b13260ec454a8da5150a3594011801f06fe0d4c43181f515621c3411b43b1803e0084084896d127a29641d88a89087e2a14431885f15622b1438688d910e135ae011801f046e1bec391871f0e322a6455c8aad107e210c5608a9d0f4e24be25f86ce887f0e0442f8ac5083a24bc548883f1ad500060008a951b1210fa296c7a9107910fe0008a95087e008400f810912da24f452c8da5150a3594431885f15622b1438688711aa22104466852c9b4b35941c38d329b2b1eb46d3443f887e36261aa837d06ea2a145448d33925e10046c449898e16365454c492f865a07a44c4443f9196) (ReplayFast.packedGroup 6 0x12f436b4f278f3e1db42ad86ce9e4b062c1e34f238b661aea790c7990f3601ba78fc2810789254e4a980789e3b0ac41464f1b907e30c224cc5070a12126425642d185a20b3c19e4f198cde22ba6d6cdad00f13c5e0e483c4929f0184508894e9e2b129c27f4f13919e16747138dd69e230ba41334f0f81ba0d6c1a08dfb0bc9277e52a89df0a0d3c360da8490925b24b40034cdd85f2018466e89a29e170a1c1e249d994be2762784c74b1e0f18fc4434f0580960482781c58f099a1492780c1cb07893bfe6eb8efd94ca203a77dc04b0c7e04a277cc0dd16d13bde69889fe9deb212c6184ef3855a0f12778c2010dc93bbe3e888aa9ddb0a241e24eeb89661b3a774c3eb091d3b9e0bf816303753b964228ba69407295450185e094cf2034510ca6714413b8e48d85b510753b860f48d249dbf12f43674edd879a0f140b38ce4928701e44a989429b131ddc40a47b78f5636223dac7b500da1eda76dc7151bd53b6621483b69daf33244568ed5883a2efa769c06b00d21ee2768c89d1c8f194432682bd02ce340c037445381ba391c765445188a6021c2284ecf8ce622ba766ce2719913b2e06e86070bc539e673c88ac9d9329ac4564ec785ee10742324ec589da15ec2c488369d870b7c1464ec18cce1a8c2b585de9d7f01ac036840a9d7b064422a4ebb8b3a1f0c383877b10193ae6198832d02da0332688cd11005a1b4a75bc5610b6d3ad61af8eb388320cf2758c1dd0da13abe0ff8cfc9d5b07fc49d86e281f700f407d4eab805200b42e74ea995e60232753c7390dad3a9615a840a9d472144750c84f184d3a7e31085cc9d3b2c2c0464e9b90a621746204e9982ce19524a9ca5d12a53a5e25085409d2b00a40b68d948dbb2abc36e8bae9d2700a401685d09d232d4c747c84116853a364868d29163d3a2e3a28e6c9d130bdc40a4e87968e1bec3838e6d165d38e604f8099099a135c71c4e858f8e3a0e4298b5a9cc318cc73049fd94aa27f250fca55143d3a0642b8b3692d329544b44e799cf229b273fc849166539f66fa8b329cf729544ef49b993aa26e273cccf90dc539de0f486d49ceb07a412e497192e213fa739c7c3169539c62ef86e31cdf33e45024e6d813e0264566807f0a4a149c25884f49cd7353c4554e69813e02743e087d110721e5c5a54e078bfe381a733ce31163d399652988709cc7186c4384e618e7e350a72fc7c51c4e379a6a1c09f0132350a72eca6d1cb7204c522ca471489396626b859d09fd395e3d3809f013a242472ac7391079394e25f8b2e9ca307a439586d29c9f10744564e4d8f8e135c725c97b1155392606e836113fe108c723cdfb067d34a604e809b072634a2722c72b0d9d390e19f8cff0679255e4ab80789c831c943674d2d86f60da41ba8b2b164634b458f4e3f963e0e445954e3d8f4e378271dc72310e136361be8d8d1635286650d8a189c73147c5974e3790862cca71ac845163d38ce47f8e1e9c37386c718c09b01320e6431b8e209c5f06844ff8e2b0d4137de4298b529bdb0d8c1bd8df716462c5c07380c71bd938b6460876c9c57201c5094e298726386a713c80d14cb2994533ca67147d3896400876c9c4720fc5ab4e21818e04aa70fc83f16a538764238b429c37212c58f4e198f861b8a70bc8ed0b3a185434f4e1581820cca076c09b01320d541b1837b16462c5c07686230251289e1d280c7075524ee513893b136a0cf2709c09f013a2424396883a944b21945914939944a24e453588aa9c231c9c4004e0f90ae2d4a706c1a10d41382e0ff86e49c13182c703c59d0d3d381646e84231b222402701ca6b136729544d94e0194d637fe52a8a249bfb026c04c80ed071204a2696c09d013634b26fdca07143626da6fcc11d022a02b26fbc09b01320d541bd8129162d37d64248b569be70bdc11c4df1909a2d0a6f7c851166537b604d809900f62b3407880f5070604aa4ffc0dd0bc1250606e894113fe17826f5c2f7101d37a633d86ba9bcf1f14455493791be24da6f2c3cf1141363604e809906aa0da46c64de3921228326f0c8f71135377e47b889893a729c4233893f927e274a6eec8591645376e26b8dd98fa21b8a6ebc669115537564238b569ba716744064dd191e6167440a4dcf813a026410a825c9b9b1f443724dcb86fa21c26e4c7c10dc928364208b52926701844a68933141a198a6e3c0dd1b8b106419f4dc383fe1b9a6e0ccd7067d36fe4268b329b7b21545a34dbb820e26be4d78a6712c924b652f892c99c3067c4cecce100f124d64ce852b126a27b26dcc4d70b3a1b946dbcda709fd334e5338cd29b6b1d943b0854b0a5536ce3e8805c9b63066c210846a9b5f0e5c1334da387a2119a4a3c94700c1367e33288b49b1b099410a8b229257105c1e24929925624a2458c8dd083a22c24f3ca5d13cd103e250855b099110362078069081932f64888cbc8a5b16cc2964403880a100a6c5c5610abe1b3a6b5cd6b1adf1ec444c4d6b9ab2226254aca951ad62e1c38a8c129ad71c843898b909acb30e437e8c3a952b2a546344ab991321ec43d98ab89abb2d3c46d8b5a9a771bec015802d15361c6c682c6d3155d32f644c87af0f5a2ae6037840511392a66622862118652a5660c871b172d2a365468c150e362e4a546c7010e062e1a542c5850af220ea50ec39b036e04a24fdc401065d))) (q (q (ReplayFast.packedGroup 6 0x3eee26b8e709f731ce43684fb7885233aa7dac2f706d611927d9c7270e7e30527d8c39f110d3ebe214833e9f5b135c60742f193fe2f42154c4b9094907460e883d305e209b41544fab8b3a141a754c09701261a8a59dcb3b1d513ea617b8ac28f0726e419e42a98f060aa27d3c899113a10146684fa59a0612947d1c56311313e860d1893112fd3e7e52b8d6783fe359a7cecf9d06f20dbc5bf4f9d970a0dcc5d14f9b9f360d9c1b98b9e9f372dfc1ae8b809f3331546238f978cd230d27cac57d0b0e14927c9cb850e2a300a7c8c2891db93e3e2cd859513393e3620c83b69f17144c28b88369f1303241ff832e9f0f03742f24f859f0a2e041be8b609f0b0da41b38b5c9f072f3c3c08bca9f0306140dd4f7f8f6e01bc7bec4c10da93dee16f82e303993de61448f210edd3dde790876c9eeb022c2c1877515a20a2a7b9c5870b0612927b8c18f01e53dbe2be85bc9edb161c27a4f5f9daa3d7a7b5c41d08522efa76ac8af1eba3b527b4cc810f0231ba7b3cf5d17a2379c5e74f658f861d7a7b1c18b02913d8603f807b0d293d7e5ec890117791e263c48c7b0f0231a27aec429115d3d6e2c588011eb3021c34a4f57805600a41984f55810a020434a4f4d903a20943b64b0396063c2678486150c362dba784cc110c322d9a581cc5f16f2185c60d4af796062bda6b5c18f01e9355e38a871f18d5014604c80509aa335445c0836116b935461bb835f16c11e263bd878918cd2c4e62b861916e12c3e00a82db051601940074b03960630dc3048b6e96170c5c15b8b0785561dba581c6010c322daa57fca5d0c0229f257dc4a1096a2baa571c01515c52bde62f8c410c062de2579cbad175218045db4aef80d60522575c76d15a21efa573c6d5159707245654ae381820cc419782b903dd2b7e29e8537098a172256ec41906be119256cc4b915ab14f42524ad18eda0ac43ba4acd83420ddc2364acb855a07b2561c41906be07fc19e8d0108c92ade65f84c10a7e1db2023c35f03fe08e4023860313fd2a9e4898d6a95471c146a84a9b91a2375a549c6fd1aad006e55d801a94fb2a8c5684a77953e2b3253aca971595298e5478a7494bf2b0c5314a5d9556297a526cabf14b9291e5638a4c947b2adc5234a1b953628f2508ca8b1435281e5418a1093e32acc50349eb955e27c24eaca8713d5271e54989d493832a9c4e3452f886614ba4deca7f1381267e53e89bc8073009c01c402f94ee00ba00ec01d133d02361698f4c80a3009c028404d804e0132027c027009d011e0488046808b0244022404981220122023c031008d01160188044809300c4024401380260232008c0110119003e007808c80372c1c00d4ad195de006a566caeb00352b2e571801a94eb2b7400d4a63961e006a52fcaf700352976585801a949b2c4c00d4a479606006a51ecae70035286e56c801a94232b4400d4a0795fe006a4f8cafb003527ae56a801a93ab2b7c00d49c795e6006a4e0cacd003526f6565801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a4cfca7500350216042801a807700ec00d4061938e018203cca1100f1265e50889ea929b28f44a64931947a24c2003ca4d000d260e526898292c329344b04945949a25124c2ca5f132d25e652e898492df298c4de416193aa05824adc9d5138125664ea896e8aef286c2bb49519436281a154ca47055115de4f885768553267c154416192f2058203cc95b00f125364ac807880c32544030494b92960182498c94d00c1001e49880069dff234477f4d1b805a346a67fc03319fd33de01a8cf69d8b00fc7624ca390d2328a75dc8e71d7537b60768dec8dbb1e9c36e4e8b8c663a2a77dc8d91b6535a63e18d6889570e8478442ff87423bea17ec09505f90bee04a82fa85f3025417f41a38126068a0d3c093034d069604981a4816f008405b41d5812a0be2011c02303a9075e01181d6840f00d41034205806a0812012c025095512b601284ac8b3f025c2cf4047803e011a022c01f0089168e04b85a28b43025c2d04049803e01227a9c3931a493d3604e8f4c9dc30e3c7704d29921a34a275bc09f1d6d16f604f85bc89eb00fc27a44ed807e13b2278c03f09e113ce01f84f289df00fc27744c7805a131a028c03900a116fe04f85be8b6f027c2db45bb813e16ea2dcc09f0b71032e01480ca819f00a406740cd80520332068c02901a10c5e04e8316862b027418a431b813a0c6a18ec09d063906e604d81b8837f026c0df404d80720132027c039009d345e14b8d168377026c0dd40ef807603ba078c03b01e103ce01d80f2844700f4111421d807a087207ac03b01e9130e01684c28633027418c41f3805607ca0dec09b0379088601e8220844b00f4112421f807a087a264c02d0991131601684c4899700b426541ef805607ba0f8c02b03e107b601581ec9dcf026c7734e978ab63a5a207c02d081d3d460ed81e505193d3e30489fe9e9b0aac18c4f4b83420db42334f49809604a27a3c7c51d913d1629d864c9e870fc444e4f41984e21046174f3f94ca22b279ec58b0afa20ea79dc8350afe20f279cc53b0fe21db279bc53b0b193cd61ad8cec9467291c5194f33809604aa798ca4f1a9a379a52ac7690ca926b652a89ac945f298c5174f2f82c6123a796c6691e1d3cae13c82e69e53) (ReplayFast.packedGroup 6 0x1f5c4a95161805a00ac37d86d2a2a710c419f817b115d454621880d9067d452e016802b0e7a1b5a749ce9314ed44b649889c2937724444dd511b801a002c004914b14be446c8a94d3ba2722932013c02d004e1bec8968d3aa2370024005800d2296297c8a88a11121a29fc4e08e99223511be198846f0665457e24d852aa2bb26e41a05153949a002c004800d22a5456e07085e09a0b1bec016802b0e2234128acc68f0c99455e26b8ecaa2ab00340058009107e297c8a9d13922a300a4015914f88020cca8a6cf571515452e014802b107e2afc4258a8b07260cc28a4c84714bd3fee1f583c48837106c7fd5147885a3c620acc46b02b211928a2c7771bc9450e4208aaea28344d45264e4b8ce2392a89fc1b70d721aec31d90b2a27b244c44e513b842210ec1a95139908a284289bc841149944d641f8a5ea267210c52642d1885e0b444565131850e1dba897cd8f1b5944b62da8526a2570bdc56e512990922a7a893c84b14bd449626b8e18a24717f472451218256049c0c081bca23f29cc7158e089c0f26ac703511d9092297a88dc851153d44662c18654a22f21445085115830a06f2889c8df0cd23d7a888c61d0b99443e3d0879f00dd44361cc910b818e0cba884c06b00d21ef2883c5e31cde1b9a882c4d70e1e010c37391039b4e141a22ec1ff01ba135c38780431d9628145048d7112b226e411c810708ba0d0a880c7450a4d43fe26d84dd198543f6203840900dd43be43b90ef21da43f44288c32a1fb2d6c5638c5521f73a6444e90f991320fe41fd856300dd43de09f8654a1eb16d429250f3893e13d2878c5b50d7d43be43e88510b9230ca876c84b191943ae1e383cd055e1052874c3c7055e0f32873c3d71f5143960bf86b6a1c70b2c0e28272a1c30f1c1e582dd1e39437e0f486d0a1bb0bdc38f881287c70f8c0ce846ca1b717348238adf0ca911fe44c889d057a435c03785610d6a1afc23f90d9830a06e286bc16d0b9900962a38024a1ab07a43d0879f065a0cc40b6806ea1a72cfc008800f14b9433601b8cdf21994346510880ea19f0e4469240ef830e03ba866c57302fa3302267c4cf0bc534667c48d18a1971d0c0258522a1931b243658564a18f12ec83a50c58022004c01d49e98b5a27a2861c61b0c0e3102860c4c11c8142fe04b80910a122cb285ec311092142ee1888838a173243c44e4e4b8f9a134c72550b78e222e4285ac1b70d7142ce2bc85b8a1630af420550af9bfe3502856c8ab1bce1f1c63850ab812e0254409442b885642a63e788ac9ab31ec46ac50a782d21afa4ccc999214b1e74015802d0da9428e014802d0ba62a7a850c09b013e1afa17ec23b046e0b1417e509f8b3e01844fb4aa78b1e1afa4ccc999080a2a9a84ec3cf091d426e7de88aea13315cc283509786e60dac60250958c4a3552849c62d1aa940ee1bb903a853f08e411b829f05f9397672e88aca1230ddc0d0846aa11f10a4551508d83f21b92845c5c921131284843c55b0989421682385d0a067107481950838e5224ba840c4d709fd41fe4a2894aa0fb41b427f507b8b3615544065079899e177a83bc4bf20eb187c2e450738c461732824d049034941c62ad8654a0df1b4436a873f09853e3e04b8f8ea0db201c4ed506b90aa21645e65069883a3ed61e88fb4a0cf107445750658c663552826d04d0c99418e3ca86cea0c31b5482fcacb0ee5417639287a70da1416e20e905987a23d2a82bc5ff20ab1674703815b0d45414e3ce8c7c8b3316643be880ca0a3010c282504fa08e1952826c18b0ca9412e0d19049929a25fa2a7c6a30a9e1a82823c1650152032a822c96f13953eae01b80311f562b92821c79d114141067f08cc0a07f1e7436a503d885a10ac660503b883a40d281cc6351aa940de2ac85b6a06b0f5c819c1a108cd40c658f800f00260044508502f82f2029409a502d80222752812c01114993f4e8128bd28cbf197c7e9502b8fa231d2814c97d1982068c813c5910d454096334902390ca3102010c021003e000408250218a6e16da80fc4bf0dad40766aa8b2ca03702942f050198ce225ec6d24ed1913222747688e46a02f2ed43e38bb0a02b2ecc3e28bb4a02719a42f0501198b21f4462d500f8e7620d2806cc5d0f8a316a805cd91115940260e5828aa00f302420c8bd6a00b024404a823aa0071f1c5ff4d1f826a347c13a500198d21f146334fff98021f146014ffd84fe1dba7fdc3d11ff3066c2334ff7830a12427fac013001e00f22a5c7610a961d927f9c7951fd13fc63d086d49fdf010c2844fe98e4a1b423c5c78b0b362032768c4050806340c2b186551fd21742723c89d1c8e226274cc89d11320af47498ed11d321e743d8806f02ce05b432a85d11fdb160c74b4feb9fc60eda74cc89d11320af47498ed11d3205b40378d030caa3fa60548f629d330af474985cd0ba218cc2b184c500de128474c4fe783fe38127f2c7c519913f8e4ad8a709fc3197432c8cde9fbf1f1c6644e5f8ef2167472f4fdd8b3a1f144064fdb968a2bf44ce4fd98e46304a7ebc1fd03f2330a7eac6230b913f4e2cb869e9fa31b4c36782bb03d93f3e3e28c4e9f9b362c2db4fcb85ee1192566c2f715993f263ce88989f8f07fc6e64fc598f6167460b4fc394321a7a7e0cfc1184a17e46084fc18bee17fc6054fbf80b23d2c7dec93f14e1)) (q (ReplayFast.packedGroup 6 0x302288cd1190ca1281e58b80110026003c503519786ae0cf2563c59b0cb22b1a32ec19f0cba1a828cac16d0195464e5bf8bb1173e2ed45d18ba1175a2b0e17b88f3158533ae6758c3a9bd323e46f450fb85ea2672004c00921f543e600490f89a33002468c50fd801243f2862c009218935660048d58a21f002488750d58012435223fc00908fd391e0048e469feb00247fa4ed180123b427bfc0091efd3e9e0048fa69ef300247bc4f9180123e42041c00901053d560048f549eef00247bb40818012020201dc009007502160048084807f002401f47b780121eda76ec0091db93c860048f209d73002475c4d958012365255cc0091571100e0048402997b002465e4d0980123422689c0091a2533a60048ce880df00240374ce580123392668c00919a1339e0048ce6a3232cec6f4c09f013637a28c5c563098945f63e18fbaa2c318d406551558ab614fa8a6c2b50631452e0b381489e3b243c44c46db801226f42008d33121a293478e832d065e210c4208a770db627aa8a1c2ad0515446e4218a769e3b0024699891314ba23ec523890d149a232c88d801b0802020c1aa838f07220dfc23c89d5140e298c38f861910e2293c6a69143138e0f14450803d1e39450e214838d154629f443089f09d273a4c5265133a26629da893c1690921446e00489bd197939d61c78e749d570d5419a403d807a29343ce8e92807b00244de8cd1081200f44e7c8f5113900f6004803d10b2298c4de8cd108121e5c00d87a30f4a1e743bb8081010600e45238eab08ae29d418c88dd0846273c197832d02ca07bc44e8d7d04ca242c4e386fb0e6a1d2c52e89f114361f1c852c59d1d99273e0048409003627ac01f8039010a0e641cb8a0713aa07bc17b871506660324264889d1216220c52e85bb0a3e424450d89cf148a37427abc6690bee3922755c4091d262934486889c9d2721044f54da588f235f2545c009151534161c081ee958f19a434f4abf91f22262545c9131f4d2a1e1c383528053037408140278e8e221a006c7f32261002e0c380f0801300340058009150e009c7498a8b070a00a21f2c3e501660c8a55dc6711b492abe557821e95670a2c3b74aaf85c645f2555c48f091620b448e4a9f85d2119254bc5ad10652a3e0c985a2805329340149142950f00a4557800b001200347ab884f142105de326802d8b161db2015c17502ee22ba014c00d001600245438a4d005200ac52f8027119a2a3a015c00d001600245438a4d005200b40158a9715562aea54bc02711aa2a3e42f8ac68adf042428381950add00a60148abf150f21640134a83a24e2842014c0291566218c0134029805a00ac01487770da900a6006800b00122a0c4ea9161150e00a452b8a4522aa2a5c547801b05ee203c3e18a3d214a44d2014c02d00520034005800910e217d442185cf14ed2a3e006800b001200b401586d50f4e44d2543c35506e64532541c00d0016002489c8027005200ac53fc38106611b7616682c508c9009e53f8029001a002c004802b1d262a2c8c88a4d15062aec54f8aaf0666009c543914b0dba44d2013c00d0012002c88d89f1153e2abc7558a8f2322293401385f5231645846828871149e44de66a8ceaa2372a7c5578a83157600b401587250da53416006800b001246445268a9f155e2a0c55d911b152e00b401588e514be2aae3d386d4953f00340058009232244da4d2c7d313492a0e01385f52316003400580092322293488d8a9711de34144388a8315562a3c7498a8b1d56293c66a833f005200ac1988333079e296c49f846505ee2a1c1ca8a0701ba29f430e8a9f001a002c004919122652a0e006800b00124644526911b152e23bc75580270bea462c7498a8b005200ac6828331066621c41e78a5b127e119423382f703422a1c1ca8a829d57003400580092322293488d8a97151e3a4c5458419138e3aac89a5191804e3a4c5458029005644a643e8330a14729ac06e89b306853aae014802b1d4f0fdc19940279d262a2c88d8a97151e00a4006800b001200ac0138419138e0ccc1fb8a5f1d5644a2013d18b22362a5c006800b00123a9c8518abf004e297c4699190804f462c75390a3157e446c54b80271556237c8c84027a3163a9c00680090016428c55f911b152e009c00d88dd2323214c5634027a1462afc7498a8b005200ac8c58ea7001a00240058331072e27544658a8f10aa009c4f881ff067a26d467c8853158e373451e918f8f2e22628c6c5fd13fd462e7498a8b06aa3d5a753ce931516446c54b8029001a002c004802b231626cc4e690a3157e0cc41998397079e275423282f715760034004800b151600a4015833314fe00b47558a9f1092213452f8aaf0dba3a9a8c5c00d001600248c590a31499462e547833d1d26462c54550a39086428a8c5c029001a002c004802b06620e5c4ea81ff10aa2aca8c4c2f7230f1674409518588960f128c1c6230b9d460614383cca0ff41fc022517f9306075a8bec2db0edd45ee1728456a2f30a1c22583cca2ef0a341e5517586ae1084070833ea2e725cc23351718ce2134c2ef4da386ae10646d1516f8f8a22b28b6c18101e944be89788aea2d7199c813511ba2360024005800d22aa2afc0158f5314223a4e006800b001221447495169820a26bc1a0516783fe459626b8f0ea2c7245c3a288868faf) (ReplayFast.packedGroup 6 0x3a2c6df50fb90aa2d1c42b8b371bfe027c04e80991a821b8c3728b2f099a07d487d4e1d9646108c04d8b3f11be027c04e80991c3a21045a9885710aa2cdc5a386690dfa22cc5358dff1a822a4c53c8b2f099a07d43a590fb8a4a21f41324e1d8f8e34b65a388551419202621188df141225b449f8a1514d62022313c6690c0633b46fd8f86813734b4599809b165e47dc5a9862716ae398470e50a1a15e29aa719ccd519d9026e850862716ae026c7194e878c62388204dc09b013e34b459991f716a618bc35b8665214224545a791f521f647ec59b88ab14d621545a38e87215d47ee8fb8e0ea3f32c5c71891d0a3eb47d4850891516a647de3138e22a3eb47d422d90a10c4e2d5c8fb8e339c662d6a8fbcb4f2142189c45287c71b7a247a57dc4b915f547d68508b2b0c4e2d5c48c8e1ea3b720043b75191802a0522850cd2d1666189c5ab90a10c5e387a87dcd2d1666189c5ab807d00f601fc46590a10c5e2d4c466919116b5425638f8b1a9d230d8c1a14e8f85de43ea6fac4d70762276a6f8c0db0ce617826f4c1e30665373e39080f980860ddc07c4d2d8c4e37d2314c0cd066515b62b685751019189e313890b16a6232c47c890f00fa01ec03f8b3b0c523a3a4fac53d0c99189e850862716a627d46968b170c6238da4facdcf0c4e2d4c4fa8b5b1132027c04d86bb0cca42842fa87a70f3a2d3c5a588d51bce29ac52991f69b9f3a44313c853214218bc59986270c7a2c5c31c8899013e026c35d86651be22d6c5978b371cae1e745a78b4b0f8a46c46de49f580fa01ec03f8de88c53026c04f86290cca1adc2fa891316562d6c5a78843166618c4328861d162e04b48fc8a51149e25bc6a68cd513ea1e7482183cf1b9e1f04454876f04d20f041dc8b269b9f2c5c1bd8b3716b601f403f8e4f164e0f043b7880110c62c8c647c42319d927d6326865100fa019403f806716963a5c2a087c50ba2006445691db191e0a3420b8897078918a64898b2b16b62d3c03e807b00fe21045a18629082e108c20e8b23164e27d46f38dcf169527d603e807b00fe27d46e7d04307ee394a4faca6d148a2d6c5a7807d00ca2d2c3e28845163e0fdc8e4828d03c60cb41c088a116361ddc38f8dea8c532d6c4208b4312262cac5a7809d013201f4032807f13ea2c5c4578a6b1bfe294c314835506c60de41b78b2316362c7c0f482671b9e0cb412e86fb168e200444b83f703ea40246e6876f169518a63148b371b1a17d431d88710e3a2cba314c629165e425471b46298c521c744388611108a2ccc49e8b1e93eb027c04d807d00f601fc8fd8b3723ea27d435b51fb92262cac6c686091b0a47e61bd91f7908621c4599871d0c5a2cba8fac61d1c6d47ce1518464a3e323e444e51ef828e0f2a8f6c5d1015219424fac677167516864fa85a0a3d718147dd51d98cca47628f4ccf914da2a6a8f3c3cf064547963838dd2a3bb051c32a51b18e0e46c271fc84f206137a66f48b3a9bdb3c0410e4d8d9bda2d1c6c685fb0c0a2ccc5978e3f1d1d474642590309c7f1ca46a14d8d9bda363471f4e53908a40c271fcb4710c62c8a6c6cded168e394c7478725169e1cac58d86fb1b1a034c7368b2f23a22b2404d8099011e29ec06e80e101be0d9c58b88710252293c6a68cd5100e38fc8ee907923c647946614e3f86ce07dc69b88451c7d479621787cf1165478e40391709ca739b459791d11bda2d1c6c680d31ca6478c5278d4d108621044228b3316862c7c8f286cf0da212e40f189bd018217328f2c841168620fc5ab91d10f3a1e9c5a58b4f23ba379a8f1c83f10e221044228b570e3a1c8c5a18b1f169e2c6c3d390de9ca7026c04c8e529b1b363471b51df825604a405380f49b1b477c8ee85e11cda2cbc8e8809f013a25b44a88a6b14b2363438b871d16862d3c45587c1106e1e9c7114d8d9bda2d1c8e8809b013221c442283551b1a2c7c7108b16a3bf477c42185c91665477e71b8e8f0d9637b45a3872b16361bec8e891dd0bc2254452c8871108a0d541be8b1f19762c5a736ce8f1bda2d1c3948d431c6d394e1aa81291b1a2c5a6f6c5d523be47746f68a4f1ca63a3c8f08b2f1cda38da8f0c80714e539b636c85d51cda1cec25f8b4f1c721f1c6694ded9bda394e2fd860516662cbc4208d55168537b68ee85d523be474404e809b108221c44218b43107e21141aa8b3316ae2c7c6f68b2b080212544888b4f0f8e39c426b8e531c71477e36c809f013201fc37d870b23ae2cba8eec669167e026c332809f0d6d476e03280671142194464783f7208d47663268b3aa3af14948798526a3ab13d4251876ca3a701e44c58204a3a3232c46b90a1167d473e21991cd02ca332a8e6c37f065d472e1898834a3930fdc1e251c78ef21d7a8e2c8d51155421e65f9086a3872ef45f88fc717d12b7620c8add238341141da51bf85121dca8dbc331065a05b48db51bd865a46ee1f983f500dd46e6198832d0da21b4c0b68563236f0af40374ce38ece0aec6718edc858f0b1c85451b5872e0e6402651b385ca116404487fea363181c7dd51af908e2f2a8d6c6210b9146ae44e889907f636528d4ccd1081222728d3c5d10d9a0cca8d2c26f0ec9468e2da862d0d6946865918011001e004c531519f92220c4c41e519d915a363c01582c91981466e8cc8c0711b232328ccc8cd11ca)))) (q (q (q (ReplayFast.packedGroup 6 0x23c3678fef169e167465d8b4b0eee03f45a38b5311da1c7442d8b5b0aab1f147138dc8846f38dc5a9417595960f1207ec08f141a2d0c04d8b3f0d9e1ddc7f78cbb169e2d2c2ce87070f8644946ff8a43101a23b46fb8d5c811f28345a186fb046e2cdc07e8b530e721d043938b4f16362d1c74184d701362cfc2ce85ff1592023c53d88db0cd21f1c6698a13147e276c82a86a31026203428384ff05da0bdc1798555008608ac66f86e9205233e40ba8a6d116503f604d8237166e13dc03e807b00fe21a407e885b16b6363432086492416394a6e4c6691bcd35d6438884306aa0de41be8b3316562c5c200910a9a5b026c59f8fdd1a5903f611b8b3710d21bec27b8a0d16862d1c6ba8b4f0eaa372407e8d1d224a2d2c36a8cbb941a2d0c3bb879d242d03f604d8b3f11da167459b84d70bfe027404c8a4f13b621c4421850706aa2ccc422825d163e07d465d910701fa2c5a6e4cd7510d213dc3aa8a0d168601f403d807f03d2394a6bac237166e2d1c26b809b167e17fc37d8a0d16861cf47f78b1b1b922c8c1b38e0f16b638d46ba887111c623c45ab8b2b080237826bac1ff1aea295a6e4c6fb046e2cdc5a384f7141a2d0c39e8dc91c1e3a3642f8b5a9c1f026c59f85ff11ae19a443891e1149d372658d8869166e026c1aa837306f20df458f8b2b162e217c5ad8d8d0c82442c41f8e8c931b19a42f28d3100b108de5068b431c1e2d3c39c873d16a62c6c11b8367144908de7078b4f141a2d0c39c8b530e4a2d1c39e8b1b0df6487458f8237131a174471b498d818e38da11bca0d16863fbc36a81cf01362cfc5a98615162e010c11b81ff144908de7f7809f013a08dc4c68d711a3a295c43888cb1b9220e290ece0f169e28345a187391b5d486e00a80ca9fdf28345a187770f4e485a707ce0f0df601f403d807f1fde48665298e53242b026c59f88ed0c2a4854595887106aa28345a18843166617243118b1706fa2c6c0f486d5065a1ddc200921784762d5a90ac87101db03b471b4fef813621a44028fef0eee485442e89251132388a90acfef14d61ddc711809b167e23b45068b4300fa01ec03f80632086100472940639a8a2d6c03e807b00c601fc0338b4b1bce199459d86510c9a22842a083f1219b005c0a44fef9486026c59f88ed0b3a1bec11d880d102a2d5c3e090cd24262d2c3e28feea42728345a1807d00ca1e743b790430daa07241f8828aa19b28345a18b2b05ee2c6c3958b470f8e3fbe42e8b5a847708ec73f4fdd8e423f72742c09b167e214c42c885716b62c8c49b8b369c730f5c8954e298972174211dc83f16a608ec03f807d00f647444efca0d16861d0404e809913bd386e0638dbd872a0cc26d7c84516a5277e0f48dae854b07a4370423b9c3e2c6c11d82a51b79154e2119196854b28345a1870d0e1e2d4c7308b2e8477387c58d823b054a36f2166cef715350a963108b3701362cfc5068b431cc22cbc70d8b170c2e010c26b82cd169e16744ef82a4859b1b6416643e3a2ba28aa166ca0d16861ce404f809d00fa01fc4298875242908ee04d8b3f141a2d0c7308b2f1636386c58b8617047621545a382cd169e1ce44298857110e2d6c59b88cb122e216433484d716562c8c4808d311f0d0b3604d8b3f141a2d0c7308b2f1c362c5c30b80430b3a0a9473d8fef0a0e129c71c91ad166d0a9604d8b3f0b3a239c5218e85101908ee43d835501362cfc5068b431cc22cbc58d8e1b162e185c021808f14f6484c5a788e70b3a38a459581a105ee3a245218a491496000c73d8a19127e08e411d8fef0a0e1a94351846d08d60f8c16682a50aa64332909ca0d1686027c04e807d00fe214c9098b2b122e215490ac83d10761e54401521396b6026c59f8355163628345a18e61165e2c5c02181a110962c7c1c28b231d3e25946a689371d013a7e04d8b3f141a2d0c7308b2f0c2e042408380af01ba3a7c59b5211922e3ec2907c1c903dd44b61fb88a087cf44b41f3404592860112906c6350b99482e06385d0a413026c59f85f50c1a24f4599520781561942902c3950c6a031c799520386f221c2506c84116a628347415201899a01f403d807f166e13d42ef84a323b147fe06c8106a3ef26f43284e8d88022d5a696c85b16b528366968a0c9cd31db43b78e6923ee22bc7ae841719962c9a734c07d00f601fc7348b3a9a5b34b45958847109e3a345ab4d978682365c11b51fd802e032a8fdce01116547de03e807b00fe199459d8e690ca147d615182a708d9409e2ab85510d49404e33690269cd314f44de4e6783e60732696cd2d108221645a94dd58bee404a6dfc1c703dd34b65918dbf163637546968e1386be1c0c0ff86e51bc728ac4dc8d369407280c5354dd59baa2c8c6df8b1b0846026c59f88df0f82378c538893f10822d4c7348b471c262d3c17b9091162e21344278e67166539a63e38b4f121239a26f1cde3168e2c8c04d8b3f126e218459b4de39baa1f1c5a78de31cd143ee4d98d369e7f1f1479f8eda9c3b21e42e44dbf813e027404c807d1c3a2d3c6df87c110822d4c3a3883b12122d5c4258b1f072e099487d8855044943ee04e809904ce071c13249bd80f6018c4de8015051205224dec07d00ca26f40a3828a9d17128c2774dbf941a2c8c211809b167e237c4568e1d169e29ac3a3885710aa2d1c87d8701165e) (ReplayFast.packedGroup 6 0x351c55b8b4a80cb2d4c0318b2f141a2d0c0328b5b164e026c59f8809166e19a446b89bd141a2d0c36785ef1fde32ec4388b4f1e622d2a032cb53013e2cac5068b4300ca019c67086cf1fde32ec4aa87ba847708ec5ab48099c6e0ece0318b2f141a41dc5a140ed88520cf204fc97116a6215c4b88b5310aa26f442c8b23141a2d0c0318b2f1cc22ccc0768a6b14a60ecc4b6809b167e027c04c8b37240208ec2928b570c7e395c58b8b4f10123a0a4b8c9bd01da29ac52983b3141a2d0c0318b2f01362cfc4788871164e17be5068b430d9e1b4c7f781e9212a2d3a1d9c063165e28345a1809b167e1bec39f8b5311e221c2076c9bd141a2d0c0318b2f01362cfc4b88b231d0a2d4c4788a7b16ae0ecc37d87430e761ca44388b1b169e2d1c52b8a5b05ee291449f80ed163d0ece1d98b3700c62cbc04f80991a86149c2f785209a873a145a98ce180c62cbc5068b2716850ece7428b531c6e338404d8b3f1d0a2d4c4788971164626f45068b4300c62cbc25f8d430ba21b3c3698635015e3fbc0f48b17169e2c6c0d080dd0e3e0ecc0814ce181362cfc7428b5311e225c459189bd141a2d0c0318b2f0df61d0c39d872910e22c6c5a78b4714ae0bdc0ff8a451ae208cc07681cf0daa2c9e25f8e36963f22841e783f722562c9a53dce851c3d08ee11d877700c62cbc5068b430d9e212425f8b32901303740d0866910123752512ce611cf926f60318b2f141a2d0c04d8b3f137a2d4c7308b330bee3a024dec09b167e18649048b1692e321645a989bd141a2d0c0318b2f097e026c59f88f110be21945ad8b37107e2d5c4b88fef19762d3c6e48b4a92e3218c5a38a0d1686018c59786cf0e7625c24dec859046d25c65a7809b167e217c4328b5b11422cdc33487c707ee22c459340ed8eee32ec739880e811f00540f18eb880c725c45a98ddd011e2d5c03e807b00fe47440478b571cfe018c595897116a6277c58d835f01da29ac4b4809b167e38c458b81a100863a7a076c08f16ae25c45a980ed1fde378447e8b5b013a027c5068b430e7220dc3e0809b167e018c59588eb153622b459b8423144925c6711808f81da3fbc0478ddf16b5023e04d8b3f00c62cac5068b4301da395c5a988f11fde023c03e807b00fe29ec4b88a4f1a9a2c7c45083f7164e419c72786650f822cec32686511d2e12844de876e963f28345a180ed1cae383a564c42303fe465a53dca0d168603b472b8b531fde01f403d807f0df61c8c53d8b1a92e3026c59f8063165623c430a80ed1fde28345a18871108a0de458f8209163503b64b880ed00c6026c5648899124a21545a7897116b62d1c3e38707011e026c03180ed159222644928b3f0b3a129c6708e811aeb135c6b4c4ff19a6276a670c09b167e17fc7404ac99592026c59f807d00f601fc5ab8ce10c2a185c8fc8b5299c32d3c5ab897116b633843e38b4710aa387a670c97116b62d3c5ab823b00c6026c59f8b2b11e6167441f8b5319c222ac537888d1f8533865ad809b167e19a47404ac9811e019c27b84c30942026c4b8807d00f601fc59d8ac91696338442b8f610c9933865a78ab716ae25c4076809b00c6249444c4ac980fa01fc047897116b603b403384f7098632fc400809b10aa21845a98b370c8236324b8cdf701da216c5a38b4f0e3a026c59f861500c62cac479859d011e129c42e8b3710be135c4b88c9694f7437c729455583363382076cb4f19762d2c53d8b5301da2174047871d01362cfc30a859d094e2cdc42d8b471ad2135c6db40ed969e29ec5a9871d19762d2c3bb809b167e16740318b2b16b615543e28b3701da2b2253dc85319762d2c3bb809b167e29ec5a7406381362cfc6ba8daf1c6a35d45068b43013e02740318e698e72245c41e40639aea2d3c0318b4b156e39545ab4ab78ef608ea031c08f1aea36bc031806709ee130c03f807d1cd220045068b43013601fc42b876f156e3d848fb4e6990aa35d272ac90d1131018e0318daf1aea026c59f8e358eee3fbc65d8b4f169629ee2ce8855168e1c1c53d4063811e36bc6ba807d00fe018c48b890d169e2d5c11d877b1c6a2d2a031cdaf1aea023c03e807f1bc2018c71accbf1abb2154400406381362cfc6ba8de1169e16745068b43011e12e4599860b094e21545a380630e0e13fc26b8e8080c736bc5a5809b167e35745a789db1cf6353452180631d762d5a6f0ca0d1686027c04e8e549b5f214c6bacb531c4635d46d78955163d35d65068b431b5e2c7c5a9808f00ca019c5ad8d750d9a3fbc65d8b4f16961eec38e87c508022b241aa832c9aeb2d4c5ad809b167e235c5068b431b5e2c7c30a883f16ae10044518911169e1c746968a6b14a635d44388b1b06aa352a6a3ce69144934b65068b430802410c0314ac981362cfc30a87771fde2d3c2ce88ed101a03f66a38870811f03f459b808f141a2d0c04d8b3f0d9e1ddc7f78cbb169e2d2c5648b5311da1c746f08b471c6a394490a8b1b14ae29146964e359592383e71a8b529bc328345a1808f0d9e3fbc5a78ac916a61c7404d8b3f11da167465d8b4b0eee03f459b807d00f601fc3e1880d2432290a564c0fd1d0129ee5a787c301362cfc03e807b00fe2d6c6ae880d148228fc5178d4d0ebe379c29491d881fb03f45a3885514f515565a7809b167e2d6c6ae855494f7026c59f8a0d1686)) (q (ReplayFast.packedGroup 6 0x78c198525983d646dc36a525789ca17ca92ac97310e13dd633e8f7485331f94184883683af070c165829903ad1f6615883c48faf1f643eb52538fa22caa928c0c3065d493e4168825057d49361ff83fd00dd492e2b1806e93031944326813f0a6e01ba0ebc2071302075a78fc3f91e3d49261c091b6a48f491c5b2836316c1491e1bd8369177d436635f90d90d694916157828ea12323cc848524383ba1b4a49cc7d112723732920c3b5247f09a43b7509185ee424291ec1db065948ee44e889924731eb487e4285850a004291bc21b041a1d5291ac82b0d7148ce1e58189029548c60dc86b687df0fbc1f6806ea45f2284916c3fb24570fe40375229913a22641fd8d589efb35647be522791ee46aa912c32d144e0cca911c90f235547ce15391f294230d7c0fb8d36829b18d42e484bb0b9a1fec90684b1142235545d780c5029a05247b18e470112021c3268e9719a209fc3b78841176e242447a8d5ca44329a44b78ed8a43f09f41e2521d90822eba90cc84710962eba90bc7e30fca003a906c0bb241946d68da8b910e1a31928dac6ff0e322e4a031c063236946de03191b6a37b018c8de51ab80c646aa8dcc06323712a2e0318a8a8013018c00450f980c643e268cc0631a3143f603190fc9ab3018c6ac510f80c6443a4ccc0631331435603190d488ff018c23f4e4780c6391a74cc0631d313b460318ed09eff018c7bf4fa780c63e9a7bcc0631ef13e460318f909eef018c7bb401180c60042007c063001d004e03180128f6f018c3db4edd80c63b72790c0631e413a560318e949b2b018c6ca4ab980c62ae2201c063080532f60318cbc9a37018c68d4d0980c63422689c0631a250136031804c809f018c027406f80c601ba672c06319c933460318cd099cf018c673521582d6442a909c37b0c1221c2097c94b025e255a904c2bb06654096031801320493a76031868d0d1e3a72900c06303d2437c3698563236d47ee6438423180547e65e481ff18b147de211833e9cf31f1c3838e78a377018c8dd51eb80c633443b751e180c601bc299864ca3b3018c1fd83f9077e01bc29b8652a05b018c009902ca363018c87e87a71dbd46a68d488e111c631728d4cc5f11ce320a8cdc8e111ca300a8b5c84317a53c960c88f24a287108c2148c071ea62fba89dd07d0bc544962e685d10c5a1312889c84d186144162ff8a72a1ff22cc70086e4a1df1f1c8fd8a78a1bb2374862c42311654306031800f002600f284ac7730eda0b7c145505b80c600440078013138d4156461876ca09710641b18e42a0770b74145503780c646a444c5035a3363222819c063121a3e9a814c849174d402651489510bfe19a45394ff58cd239327f7c1ff0e1e1b9a013c39d122e009a7edc4d70c0e17bc7ebce6f0bc93dd6031853700de04e43284f61802e03c26f7c1871bdd209e35c88270d6d3cc60b481b89d3f0644746c1890ca13a2e09f83ca9d0b1f445d94e838e922d2a740cbaf108e2ee273fc369173d26064bc89809cfb1d2441e4e7383221aea736c06304ae0132730c3a11e65395e2bc90369c7310a41a24e3781ca020271ac19b1f1d38c613487609c47083c1314ce380c614f429b813f028e01bc67180829c3f16d431c86b49c1f0d5c6e24dfd86ae0dac5c04df797462e841eb91929bdf02ac0a44de186c2106458b4ddd8e021bf460c4dc980c6003c8624db7985236be4288bb09b1b1b8c38186fd172d351e0fa82e904bd350e14183c49a5b15e42ac85ba9a53103c3264ce1832a0bfa65dc1bd037e05a40258126991f05b420a44a98bee1bf426b84a90b3a41f45394b5b80c60044009800f14bd2d5e27a8b538a4614942af84c8969f012c1334b4b809609925a3c2e300fb018c03e445d8c0e11725a1c45b22252cfe1b08c8e966f236c6e447fb80c6059403747f98ff2022c3fd445d86be1172599c03721fd2cbe01a8fd696571c2c8f54b278f8646c2591c60722092c7e46f903a9637237c8194b1791d640d255bc093209529ee5588fda944b23a471c4a0d8bfe45aa4efc7a9218126f647790dc92e3237c82d48098b163dd22f7c7072249126e3e888ac87670e1c89d40258936009211dc85321dd08de16d900881f7160474540ef8392450a04fc0ab01dd02760318011001e004c4f8409b80c60044007801314e9002e055800a81331934628407f80c603ea03ec0111fe901ee6188c8d1baa310a032c1ed0da9018e03f807d00f601948188a0d1686018c597809916a639846f7409980fe01f403d80651ca5019e25f85d080cb01940338b5301322c6c04d83791655026e0338b5300ca026458d836716463a340338b5300c62cbc04c8b1b01362cdc032837d162e363431a8e36813301941aa8063165e28345a1809d013207a43a182668137019c5a9806500c62cbc1b3837d16462c5c3158dfc80cf28345a18063165e1cfc0338b2b1a5208ea033c9df1636019442c835f164501965068b4300c62cbc032809f165634a45124065813e2cac0328b530df626f404d8b3f141a2d0c0318b2f0e762d3c4768871149e353403389551c45019e5a98a0d1686018c5978729168e026c59f873b169e23b403e807f16b620043e38067046e0ecc59b8dc915362d2c9098b5680cf28345a18063165e1ca439d8b4f16b601fc03e880101362cfc47685170d8e39b459b8d2d16ae) (ReplayFast.packedGroup 6 0x1c9439e86cb0116005420b86fb25f24c6c32986f307860efc3e081cd25d2088c21981f526ea4dac67c934926754dd66459373907e32329b8c73b0d1a1fb498d86f2a6cb34a400c84c9081e131c036855f0e5e1d249b2536f98fa24e463a536d8dca4cea9b5ca6d2632466445653658caa19341df86870cf21a342c59364a6d34a1c6455365811622849a5843310cd4d564688c5ea6970c54490883886a307341a88866a67731d499cc84318514cd66459329908a2eea974c08b01120cb419980cd219e0e0c22b4d2981164ba488c83c310aa34a489fc6cb215b1d0499c4d29a5d24cec42a9119077e228409f83c31a52005420b84a70df644fc33286870b0619e48df93650a2e14643a584bb0b9a01bc9a581cf03be21649ae93550f124cd499490ad14d6287c3628c6718ca2e445e5936783fe24e29b2c751268648649b1c39724794d0e60e934319094d8661c8c650bde304a9afc39706594d664238c6ea6a3211c634513fa5d24cec42a9119077e228409f83c31a52022c0448019002a105c25386fb0c9a14a4298853b098a01bc42b85170a321d2c2e6934b039e077c065885910e6115c9ae913f26a24d649aa535d98da4d6e4278bb8a6b31e249949335215a29ac5348a1f145e1b1463393578f8a1d7a9aacc8718e631ec6428b9718ba2f443e881ff11a243fa9a8d35126a73234621866918c14d4699a884726234c4461c534f98b219a461d534d990e30fc3348c5ca697022c04482bf063611d423d84331ea6477c065533ba5d2022c00c93310e7e1b2c39387410986156c99d53499b9a1ba460b934789ae30f2593cb2718894d1663c8bff18b230ec5c98c7116e62cdc7de9090a68732346218c7f18c231dc80485eea68330fc6438c7318f64cf43e88e70a23f318c60f8c3318f2196c88f533f990e31cc49c8c7aa67b31cc26b8c18964f307c6438c8118f22c9c5be533b8caa0f0c99cc85904460732998c40f26614cde633893918c94cd66379333909e2eea998c655077e4cbe4509112a65b4ca464388d118b94ca64679328a65707341a88222a653239c6315325990e234c60152e99a52022497486cb264a446425f84c107860efc09f81cd00de1bc491b92c7057e0c343aa53259a524c9433c931526454c9e425885118614c9697c9323a5e64c8641f931f909230ba98ecc2d1086320a98dc6cb01160064432864d0ca2218429883c3098607343a18222a63332244228bb8a62731043348c5ea5d721145da52e9a62644641df88a1027e0f0c97484bb00de4bac98c874f03b20afc12c91bd24314c6690c81df26154ba63a68757041e07340ed92e8a62734a498993178cf24c0c98ac8a111320fc44925313a5f24c0a988c66918ad4c3e1968333072a0332981d30325d54c36634884119054c2e37881cca6133104983c841187134a634692f910a634a2889d303222631b2982c8e911ce2fea981c8471092309a980d30126062da43018c24a60717dc2fe8b6ea60330dc610860f16d54bfe63492fd909a30b297dc84918414be69778531245d4bbe32983bf114134a669486cb25de446425f84c107860efc09f885b0eaa07340378247057d4bbe69486cb0d1a1124045885b25de1d0c11181cd07861942977c6cb0032130c3aa855b0ca60f0c1df81cd04960cb497752f790862e9a97acbc117a22f3c5e68ebb17914bbe977884b25e73224978c84318614bbe5dc92ed907e2eda379c6cb0032130c2ad855f0ca616341e184f10de60732694cd29077e4462694c68d10b61d3c3a68d29223212ec1e1813f00de076415f8247039946a68d48c85191223b4630521d9d464872975d2e51911487690e8bb6a5d34b8c973c84524394b964208c6ca5c731ac970c84719114b7e1fd806ea5bb20fc81252db827e05b41e552d999ee0cf296ac13f10ae194434585eb001e409496a88a125af20fc5ad52d5801e46ec0b690310b9a4b4e4288a76a5a3004c967cb5b259b211c4f552cb80de14dc7bb52c98ede1e647908e8ba3763a2a963c2e108ad4b160c380ab01e94b0e2a0864ca58301ac0368412a57f212c5dd52bd8e7624ba95dc1e9071e0cd295cca2f144549e60089278a56f157c35f52b58876124a959d1191d2e1952958c84519154abe44e88990f3a35640b3816d255b446432a8e970ba14aae46588ef11c2302455c8c8ca55320e441982d305561cf418a52a79eee3c848435199a33230144698c8aa54b12bc290855909494a8e037924d24a1388e0ed8e22a5431cf4900529f8c4624f294ec1e5066941fe0cf81a120fd460e06391829c6b38d423540fd91de185407e8dd0a53723bc1bc8fcaa53323dc91d529783160f3479282af05194a5642789eaa527013c12e52918ba204442e4528f8d521722946c30704b94a2e29e876c89d713ac01f528987c2119a93dd27724f54a1e4208c6ea50b10cc1e352838806228a940c8e1190d49fe0b481baa4fb21346195239913248e485c527b8322162c1729279801e004c52352778b1606441728010a4eb30244778c86a4e720ec41982b70629260e4c1894a9c6338c41e2527182d606e2937c013001e004453e52558c321c7c92a9090a4db3cc435d526b84ca098c1598318a4d301bc933c4c10b9149961be804310e2366c082499586fa010c4ca8870a4c7462c2e8526185660c5a92fc57b09d9497631885cca4b7))) (q (q (ReplayFast.packedGroup 6 0x318c4768c8a95df004c0078aef09914f0e8898ddb081e193488993c308a221649e853d5a29622829e9c1671bdd4f467a093cd909a210c63553c3917e2262940d2811916233c6414d29815234a29bfcc85180e23cc630532da65a323464288db18c1132e28a855f09950d46035806d0821086e10d8e9f00224f0c9bf93af06a14dfe36593c086a34f0c10d83511d3e004495983bf114204fc16b82dd05ca4dfc9e6935ca79f323464288dd180d4f3642a801910e64f2c9b18751097601bc0ef82bea7971d1441c855f09894dfe9e1937f25654f0e10d8e9f00220b7403f93c30d9607329e4cc1d18fe31dc6218c8516f63f6c5ea516798e62e5c60c8bd116ee459c61f5281919a4a027edc0dd1fb54f1e4258bb68bd317a42764b1f9f7a2c7a9dec789277a31b29e2c84719194f0e9d7808706a2006400a92b3029234a40358e67a72e13121a8c21b00320d4473386cb25de4f0400881450322193c74b85370512130c3b787290e7620029e0c2e127770a0c0e652ef889611340084e6786a2086c00c84c9081e131c03692ef0322004403f828327761d2c889912d1ccd4efe4679324a77b31fc3bc8c84a777444c896921ca5df4bbc88953b9972231946338bcb093638047e353ad98562f0c5fa8c27185a30a45c487c51c250d4610d93ad0d960d4474b93af002206449d78e8d00214ede7cd8870a023404461753b5915e22b49a687c7269d464e1e79193108a4ece4288c2ea76321445ee53af85ca0b743b7435186a24ec40c893aea763193c09c93af802201fc16e81cca75b0064264840f00d60d429d5c90b22254ea648d8838a74f2e048488b6086a30d44379c1910312193a1a8c0150292195210dc6f304360d4428b8089002a446469485cca7374e3c06481df00dd34a60b2814886a30224379808b1a52116422a821b27361b2c260938f2722218c1a886870b0619e42c5876d26324e9639c93a486a33d14044808b08b2218c00a9119029221644328069051e0d429d2d3432747212c9d0cbb117522eb45dd8bb5174a40249c6539f9942306c62085ff18bd4c6698c92ed90964bb29c0d35519164e04646539d9a9a126a9cdc0890de6006400a84c500d6052488c5399991a31fc49c8c769a53086c379808b011200543468ccf0c9a4464298814900d205940b38163051e34a49cbc5170b994c7e4278c689a53006426286cb1a52216c429931f0ea94e562f78a211d754e365d88ba9176617bc5d2531f839a217c45d824b048e12542274d298e7a1c941a3c1cd10be088a10dc6f30116022400c86fb1a521b2c10d85310a7641bc26185170a321ca43a1873b068e4e4c22a434790ba0d1c55f9322a23f2e4c5f38bff1f6a2ec2808c84919110d1e00a841719264c8c450889921fa3514465844f248a07340fa834f068e4c748088c2d185e447c9bb531d824e04a40b480d0a023404488f937723f321445db511f94ae296c67c893f223e336c6008bb3172a3ed45f4511f98b22f9c5ff8bb120b22dca808c851176939568fc8b8e843734a436586f30116022400c8015199a116422a821b263a41bc1c5806b00da052432986650d0e19e42c5876d051e07340fa834f1caa01ac39f874100a21ce400a86fb26864cb499f9011065a034498f81270bea447a98fd301223d40469a1932d202217d499f911fa23e212461589391851447e88f8c44a63b1bcc69480890116333422c84550d96105c9c6931d0b161db498f84bd27274c8c9c8c40311414e3e926933b86fe0cb298fc019098648dc9c7531d8436022c0448019002a2194329814900d601a40b381630986145c28a87430d6e0c5c4508c93123a4c6c24a933b06aa4c746448aa319094c76649931d15464c7a10dc6cb0116006479c87290436130c9c7c1cd00da0a3a9c6c0890de6022c66684551a521b2c00c8015082e1bec39d8725197a130c035806d0292194c33286870cf2162c64992cb26360a3c9aa88af039a29ac0fa896d267624e460b8a7318794e064718c62a657210c6155011a58211c4094808e9a531bcc045808900320054264840f00d60524694845910b21bcc0458089081e005400c84c900d6052469484552646376e4508473113134a634686528de7022c694911907861bcc365873d0e4a4caa379c6f322320efc4508d290032105c37d93810e8a1d1c39684c500da156c2af91bf199a193433286870cf2376c0f9910d10b24e1c8088c1d18862e6c5ea8b7b18ee135c1b28452a02340449c5cdff2713211c9c25387a6b232326edc64d0d0e162c33291bf22320efc4508ddb27073d4c9ae501194d622bc45a88d12021376e39687470e8a022c20b86fb062a20e44658881065a4e0c4578a6b1bfe486460e8c4318fe376c63b538598ce30e46328ddb18254e0e90c8c8ca70344649bfc3bf11424df697192e5907e4b929aad37b26aa32229bdc8cd11ae31829bcc39122154dc66c28870a06b466481a535da4324d72815d02b18f94dae63387d118c94d9648186b48de734a400c86f30e8a1ce426346f39a52006420b86fb26ca1cec365873d0e4a130c2ad91bf26e21bcc33286870cf2324c9b5912d197a228444c83bd119607340fa931b1b0a4cec9bb893918f94dde7ce8870a6d74c6c99d932119124d2660e8c4324a631fa98dcc8b25f3210c61946f39a524d949b880190e76130c2ad91bf00d6) (ReplayFast.packedGroup 6 0x17cc53e941d0bf6410c44c9391079e43f44658a7526ee25cc94d50879e8a003a591d4371646130a237c1f1043611bc74f9447210e228444c944b08e64b3e45f8454a10f511c10d81f108de3a7ca2592cf001e44642c58d29272e421a967d447043607c42378e9f259e1164a2684b1010a2164a08544da11219540a4806921294b3ea23821b03e23a7c66792cea10f421c3b6544b8c9a19448448d29272d511e9d781f0a8034b9c9eecc6b20e3213c5db4aef97960da45b8446f881e1bcc2378aef10121932577c40f15de1952591c06d212911be172876c83e311bc0f8844991420efc1fc83fb20e201ba0f8c21b03e211bc20b86fb089212e495993f3028e23148a087390e4e1d0442c92e88893086c0f886cb08de511ca0a86fb16461ce439387410e7e50dc224885908ae3d4c81452e994c6297c5238a3d003627544f888cf21a34f0c808ce01093511268ee84490872333404d91a100262d6c04e902d147a006c9e18d8585ee23a43e1877b21a12c8e10d81f10d9611bca239415082e1bec59194010866512c9f9866527ba50f49fa9133002612dc32a867907860efc09f8c9325d201bc15f830d20224dd46c293b6a8974fcc34394498026003c899540196465054a008456a88f022c16e82d71d2e477432a8083077e04fc25b9430a803500498c543d801e160c8ee54018d962c8c9f98665288e500425e943ca8032194a1b91dd149a218ca005447896e50f61a491bca803291c53e8a3d1436494c4f853f399e2376e9fa864c964750542258b230d1a3a74009800f22352c8e225941519e24fd466692dc88df2c8c6ed8b23282a07c4365821b27e611bc25c84bf098250f442c84590116020c74b8e15288e215ca008694a88f1c9c9ff93a590ae18bc9d2543d83e211bc26084b927e62c8ca0a86cb043650f422c8083263238569268e14a87b07c423784c116461b2c98c8d1986fe3464196446398fa306c63a8b9918822de43e884d70086118aa12cc17172a31c461e942516e911be9f98b23282a07c4365943d08b2022c74b846f0ca951169969331115e29ac5368dff148a510c97a8849185630a47e38b88a88731fc5ea8c771f8e2e6a998d331191911be694846f2051510695f8c8ca87f233463f8c4318ee494c60e4113822609728e1cbe723862e0aa1ec85926454f769c0867924f2004c00793dd16b550ee4258b5aa22f445c53b543998161814610542da85a30ca940d281191a322446a8c84a02b40545dd54378ab61284261543597ce1f1c5f553f3964650540f886cb27e613049598d2910a64c6c98c53f390a64c8a675cbc519d62e2a9dfcc5d18b2316c5e493c3171d4c6e92683329647505420b8b2308a211540458e9727e619949df88991142195446583cf025a34a443288730d2a1aa42e6931b115e29a44b7943310860edc5ee5433876e2fb2a18c2bf00dd4efea0a8b2308aa022c74b845103e21b2c42c83490caa34a41989318a64b4c949df88e9181150be4258ba8a85b307c2fc8c44a85730cc6058c2d184230a4a14c4d71cf145f66408c1f190e31148be8c789e37210c78d5427817a02b2a12c4d720a14fcea0a8b2327e61152540cc8b18fa306c6208c750936135c7008dd880430084540542399021dec6434b23918a2c8aa10cbd917be2ef45ed8be7170611745b1541f985630845e18c0b18522da47ed8c2ca83b297ca0dc84914ed50665ad883f1d39505e5fb8bf317fe17bc601541581123a5c37953fb87a20eda814d029186221445dc5029909640a29c5c84917b94cc64248c329ccf300424d8bfe9647217c328864d03123a5c045844e83e3086c9988e9f1cce4acc0a383bf027e22849fa864d03e210d421c8b2326fa505434a8f550b1615f425884b500de215443990bb26861d4490c92d183ca4d7a591c68725a107c69988e6704364acc0a393f50c9a19941df88a1027e0f0c74f841727fa505c22b917b01160b5c04184b1096a01bc15f941926fa215443981f10ea207949ae41f18df61d1c41c81f10b1e44349c3941b2716310c5ea8c1d18ee2e6c5bd81ff16454e2e9c588d314d64feaa0dc8af14d626cc9c58c0718862f5459f8b7aa83319dc43093e310ae248441c874ca82f112c66692d0a82b19e49685411a5ca40929face9709420212733d3311d3e399c45092b3113234a423985cd0a2e422432688bf0d5211549fa8450a08b0edc8228b1a9ccf4cc474f8e6727fa11649f9941126fa50063179400a82734a495954119d3e4ff422c808b0d2a215c9be540f865a4d72a06d0890c994ffe9ff864ea8174f1c6444e859d0a2ec2a04cc7f17aa2ee46218c7716f61f4479a8e031169501e5eb835d1775501600792dda5ba2d6a9fac08b27e9500e4258bb4a8034acc9ffcd290b994ff642c937ca7f722d49fccc010fa22ffa9fbc6a70d5220e29fac8650d292c7e58f9066a7e7022c9f8ce970c99127e24f84eca7df31fc3e88c769ccf231473352cf8026003c96753eda7da4f22982d305180623ac62e53eda6a2211c9f5cc131796319c6328c391fb62dc29f4c84f18d94f9e5f2884117d94f961ca832ea7c714542af85b69ccf4cc495981891a5219342ad84a11ccd4f86007801aa7bf182c61b53dd919a29329e1c1ff19b54cc699893c2995b32b45e98357180932b664d8caca7b72fd41b18bc2a7b3235c62e53d7990e)) (q (ReplayFast.packedGroup 6 0x1b43b9904d050a4252a62c6530d6e05fc0a454b983ca0cb2a55c91f0d7605fc0dc548790962eb2a3bd4b1290d14662c28e96815707c428c937d1bbe52e4a3b874900d6156ca068655297641344508cbd0cca04b47b180ab231e0f3c75f92172956232c3b8826926d24f9c7b58ed51fc60ee2a5cc5192972145c9be918f197a228440e94c50976173487e816d08160abc8f554c797b2108c5de54c5881e1db2a61c1af1abd53067f183b4a97f0a143b754b58272050ca5a806e9baf30245fb8dd717f552f6037828b017e020aa5dc64d295e1952a5cd0890ea61f7c3b654b78ca2512c3fd80a9296b3ff4040548d9a520ccaa42cc4318ee29cc60e4519a6fa3c7428c4ae388522f0a28cd37d29362b8c28b94b1099201b4207865500d63d8c00a82910e5e52343a4851903e252d4110886703161a1ca448899103a5212a5ad4b1081e1954264806b1ec602a400a818b1bde19949b488650d2a022c10f835306aa226465e88a1119644541e78c9102462fb462f8c0516f2419ca59cfbd163552c695985cd295f062c6944ae3a6fa526c332948d03e21bec84484c5098e195403588a1197a04b47b18def11320f3c75f80a9119617342fa94ab15c61cc42f5886695c72b8c1aa93691ebe29ac5348a5312de21c45f694ad9db22f4aa55c8630ea60e0453f824106a552a65b5860516cd529e62f8b790c1e30ba64dcc9b195a2e7aa52c42917a5528e5f7842917a945b60958ae322da049aa50cbef183a31dc6448bd518862dec2148d4106d233ec676549f8a2e145435a549d97de31dc63f8bd50fa23322a4dc64d290e103aa4cc64f0d6e05fc9ff549797ca10745fe54959686310aa49cbef083a301aa48c7d11c9d523e5f4841d180152366ef937ca9170c2c41c5489801e0522a43c64d2896022474b5485905a0b9aa41c41917f95206a4087c70f8a31c2a40cc730fa231eaa3fd1bb26b951f639c8745098945de25c93229d1b11148bb43c389421dcc9d78cbf0786195c0c88e8ca8f732144778c06a8f32f2c1ae8baea8ef1cf43a484c4a8eb1f143bd8f12a8e730f43348c5aa8e3020c22b546f813e17caa36d46918c232244788c06a8d7310c5dc8bd51e6a2dea79bc68d0fea3cdaa34d469180a23ac62f546991c623945fd5467a75e0a04a32c76f0ee614ec4005463a5ae2932868cc8b18fa2e6463a8c8321a22f4aa30cbbb176a2ec45d29429175145965f18bbd17062fc45d08bdb17ce2f7c5b181ff0cd217fc8b2545f95362f7a6fbcdf7177151764868ab8a8b7516ca2e8c5d11ba2feaa2ec8db11be300aa2dcc63190e23cc6045459986621445dd54579906236c62f53cf91b223546015325a64a4f3aa2acc2b1866126c61448bd811222f2a29ca7f26314aee95d9318a71b4e345da545198fe30746218c770bde321295dd24d257513c642e84f0a89f4bdca26d1f9185d4bde42292f6a893210c5ee5447839a020aa0ec6130bf62daaa08d1d116b54b3e47d8ab8a4ab317c64188f3180948666168c2511e62fd28a4c37b24a9421e84388e9a336320c4748c04a10f301c64488ef190940ee1c183309d1b162c0094e11831a062470843bd87a20ef21edc3db07ae2e8a708c0ad01012b0e90c9342918b231463088df180d231646988d117f522f604584588893004c0078b5b00224b321decbef18c22f546038c77190a2b0c5cd429598c21804621421b90a64df20f8c21b03e20a5422486cb275e0ef445e84b91d3e12fc26088c3118a50f404287c90e721c9c2dc88010ede0a04037887325aa21e434a8d69a14e1732462c8c3275e33c44c08651010a0a041df876f057e20843768800918723144c0828111861dba1ded04307f20fec1de806f12e7156c3b948bd83e211249d78295043625cc0c8943d117a1cfc2599132917b25cc0c881f108924ebc45e821b286e1db42c580131ad21f224b9c1f108924ebc3658295043627d4678864d1d1a29dc042853720de210c81248bd918a0a540f8821b13ea33c4a0e446fa3760cca224c295089211bc74f8295117a511ca1e81f1043625cc2588daba29227aa4b9d0890caa0f0c3b948bf87f24d7245ece9f052a07c410d89f519e2194404189eb010a0efc450884716b511be14a81f10436103c37991dd0c9a11bc3b688c70b16004c263808522661cce3a28733100111be1728cbf01050a560f8821b094e11bc36593af12e612e474f84bf098222f4967846f12e612e410d84bf1d3e07c49d784a70d96130445e8809001e297c14a845508b234648e847c9801e450214ac9731d3e07c423793af0436129c36584b9097e130445e880920b6003c50d802f133e007433284170df622fc46386890cf6216c3b78a7d27c6434c04e82690516135c2ff8295055620e400d88e70b3a13fc4ee89db087e25bc4038cd3142e0eec2f287c90f96197c82b8179133922f69d784170df619443269087025a34a40a4853b138e1734034816702c617d481d88a10ede297c3e088bd08aa11645238d19206236ac4b78a691a1629346b4c7391c2122f63e090871436193429d885d117a216c3f08a7d013a16e400d84d70d76434c2ce8d6892e707c423793af043625cc0c8880900262c8c39f9410a59f22649c892cea8230644a24497383e211bc9d7821b082e1bec4fa8b230a2e14343a184bd0e7e1cec746908714ee00ec4ea8a4d0036) (q (ReplayFast.packedGroup 6 0x538c3aa84c329ee10341a883cf2502219c94994d1018236f42e68b030bd61944096816708220abc3b787c1192e2fb46458bd324423b5a64bcc97149e353441f94d6a9a3452c88c94d0a9ef10341a894db2a0a53daa83c08325b953dea688867018244429e9c65127a617ca949c08929aa1a2c32851db90c6476c08980ab0d9607c4a8391930eaa0e1ca7b92c12a122194949853b0eda542e7ad864caa13022404394d5100219443b7818f055e08dc1a95507a3b6044c05586cb29c61d54a7b92c129b65414949d4d1070e003c10883b3060e039c9495505a9b619f4a6a8650a9ef493453f855b2975538e8c980aaa9b714ec33c864ca9a3511c14282af29ed511e3b78b47288e20028edc863081a0d4408980ab0d96464c261875514fe52ec0b680c10a76104415794e323b5464e25f9322822702ac08992cf113222846ef8abf1196536c42f94fb10ba22e4326855b21fa216c09683cf094e1bec8c9939f29a2325ca7fca5719f221149c6534798e2305c7e2934709fd464e25f8743232553ee32886550d1a3a5aa6dc113113222e4a6d507da0fa4412a6dc11311422264328864d02ce156c03782af116e47aaa68d39f17da306c62f8c751882320c6028bd30b3a135c20c84ff13ba25bca19541d98b2350460853f1809e0e9c12e5159987627fc5b94f8d908a2eb2716c4bd21fa513a151c813054620326dccdb9188230bc2fe8b789b735074610860916d1091e09c806e822707c4089868f01562c3c716885b010e022436584a70df64564328855b02fe050ca5a80810f821dac42f885d116e07341a381f50496091c3a184930b721aec9cf91a91b72325c41f8a57190a318463b8c43183a10fc72c4db9a73e306c62f8c75188236e46414e2d8d1e02249f84b0f8d1e02248ac86510ab63a5c3f094b4822702ac36581f12646130425f81130cf6194469485cd222218c45878ccf29b637e6007813d29a201ba587c67b0c9a34a44c1885b10be241c587931887c30f845ec4b0f86620d545878bef18ee310c60e8c0717aa0c145bd4b0f907e2fb460d8c75188230145e98b79060b135c20c8452852719ec48189830fc22322089c0ab264612fc26086cb03e20a4c6678f8d10b6217471687551bf20c1400787f729a252f4183876f00de1734587813d02250c160f880ab0d964c8c25f82931f1a217c42e8e2d10b61d546fc8ccf01ea0c1432888c1297e4502182cd29029217340b38163060a19226fccccf124e536c00787f729a252f43b788c9046e1734046864b022719246fc81130159536ea6d92dca1032f045e48bc50b3a42026a4c4d71a913e369918293199e4f8c05586cb0fc252fc3b78f8d0ca222e441c92a906220c2c1454f8d8fc21dbca5f94f929f63dfa149c0ab264612fc36592b31a521734149885b10ba1d543248dbd26313cbe0b38f2e860b0e6c090825b09150a4e0f88293119651b44c1864d0d1a4f8c4608839061653fc74e429381564c8c25f873d00a24acc69485cd0d9607c414986890d1a19249f1885f117223049628839060a059c7c693792631493e26b8a5721cb33e47f743059efe0c14a444f8d82ce058c19983a5874a0482149c4bf0e7a014439292b31a5217342fa812d0d961bec3268e971306217c42e808b120a4b14111864921ca3dfc0a481bd002a04841498355249e0f3ca828871107e29445f78c0717aa25bc7c6550597da306c5cc8c75188230145e984d708323fbc1db895b1455540e5ef8bc517ee10646755501978229cc5e65081978242045e654ffa1a653f64718b5aa24f05b489354fba9a25222a7cc069027a53de041828aa9eb3aa459e54e197da2e6463a8c83180a439c5e94e2d9c5a1932a6fd437164653ac00850e59d2e022c034813d051e07349fa49839d2e146434688c889074ec45d040239306008a0a6d4f5178502ae9be80ab090602248268e970a6e422445084030a2e145444c814d124a19f48728650829b4df4241904d081e422428b85cd01123a5c29b88a121fa1a3c3289047029a21144278c6aa993080c06f8b3289074df424194c929be228444c944b0d521734a5d853729ed537e24184c9081e01ac036865529be0522a64c48326fa02aca64874d29c2228425d94f7a1fa5002053c0a70075538620794e10c9953d620c8bf4a993120c79c94c9289653ce430885b0d29120e9be949b09064f449b6d4b10d522262241d37d2936199405581f10df653cc3a6874f0a2e52c4264840f00d601b432a81491bde005414894f509062264465892510ce4da45439481115607d45358dff26d9120e3fc812d0cca1a1c4329489113222844658925079e120c173936903ea5204a7888ab14d629a46ff896f0dca3b645f354f591722262a79d37d29361994055885b11424acc44c83cf025a232c431936929e24f9c9108f66a9e32f2c4208bd2a9df196c62c54ed871e0cc2329c149050a162c32954bda9d614dca5f876f04f652f2a75c76d05be1dcaa74c35d06ea2d82a73cbe519922f2aa72d4e50f8e2f447ae8beaa9cb2f9c7ae8bcca9c709eca6e8082a9c31324207806b00da19547b194df802a4252a6ec20b0399536e3fb94bf010553660ec81cca9af2fbc76b8c8ca9ab021c40094b4a96f193429d85cd289652dca69c087100153463fb827b0edd533ea4494cd82860202a65cffd00dd532679c84c9081e) (ReplayFast.packedGroup 6 0x121c44c88a1154e232c7a6873d0ca613040bb840309de24948ed950917da306c63a8c8b19063014620841d2851542644c88a1080624940bb84ef23b643f446594a9a65252844228ba3083a5182a50c84517414dde833900311553d3644c88a1154e0f3c46586cb0df61d5465e881d1e9a1dbc2ad943704d20abc87e8f7f02ce05b432885cd0cca4ddc5f68c8b180a1074a609066a6ef17d43329377149e35344229475977638b65d0906717452a9e25f8e2c8f93393c5d14487822602ac25386fb0f925434243873b0e4a1cf4a3a9323154e4bd49c093752a0e129c55392f527024dd441f949da8863804a4e4aa7a6ea2a9c9aa94a9242d2a9e9ba94a117da31f460d8b9918ea2f4c620921709ae1f4421488cb206a3ab4553835906ca17d45db893d16f152869ba9319107e4b0c63b8c7f0fa25282a83cbed18fa2e6463a8bd30fa2538e7e38e01199151d64329474a92331645f1949117f551d608980ab090e1c9439d87c90d961bec99184c128ea54249c094e32a36322aa71d375295320fc6308c771886307463f92538cd2494a553cc7d18ea310460d84d71bb228a44f1846309fe18c40db8aa6a8eb1bec365873b0e4a130498c938f206a4dd4a8d92c3107e301c63b8c43183a31fc5bd92130fa23522a29d4a921861824606541397b610745f952c38c6224f27b3c8af1ece523a8c9c07d1b920d4a7b3c7d12a31121ea8687c9022602aca299193090e4c8c98c8f6709821b2c37092c2a5eb504c8884f67a5021bec48f92c30e564dd498c948125ea3d9c9b98bed18fa306c6448c8317a6317c2ce877b1d994dce94f9247160621c27b3d4811ecd4bd688880c729c54b0e4308754a167212c5d84f6794ae293c5228d4d293a3b5c456946325e9121e8c992810df64c8ca8f84868dc349343704487a3261bec2438f6718fa306c644947519153d9e9ba939f2502541a243d19309824dcc36586fb1ece32244258bb7090e19e474b94bb26353d9e9409375263220fc2438c43183a19943028c971a9e4f4a243c4c11a3649349ff90b3258615e435b84870659325e7b38c9717d14dce8c992810df64dcca8fc72b26ea485ca8ec83f294b321463b8c43183a528ca1450b38d6a42cc9ff5373a6e64a045f68c7d173232246458c83180a2f4c3e28e4f1f7a28929b9d28126e620fc5f78c85180e310c5cd8c1d18fe1f1472783790c0a39967328a6aa1a32fb4a5290d0a9c7444433b861d1e633cc435c545381561b2c3e4950d29c64acc6949452a9c7538c43187549493278c5245007a00e2fc2a8dcbed15021074602551997ce10745ff550d8f92022474b904caa0f20fc9e98c611886528c52786691b0151d662f8c8328ea3102a31c42317b150c69898c8aa7a720fc4388b9b06ce2f5290bcbed294a2a026ebd4e51155325e6f38bea8f9302ac3658c97264613040bb8dd70f92541c3f2921725770044a3147c99bae02ac99181770226325c36587c927c654326ebcdd701564c8c0bb84c10226325c39286cb03e250c49f19519257652d4a8d52bba09a208440e92bb0ca206149e98490a5774f4c95d55198e7a1c9404382232862413449094f70ed65464a8dc6510d16219aa8cc143039a02026ebc0ab264605dc2608113192e1b2c6eb951927c65424a86d50d124253daa8cd5090f9305dca86876f297e5464328951b0b9a52f43e4551b8d521a9ca7b5519a9f23dfc13d9488aa1b1f9490b92dc9baf02ac99181770982044c64b86cb10ca50c49f18dd72a134e3c98c4dd7a8621c9439d86fb1242375ca7bd2a90edd375e81a939f209a1f043b594f70ca219949ba8dd714d625b46ff9485107e306c63a8d41188153de81a8143010207340fa93751bae29ac6ff86e518ea517e41f8c769baf375c7278bef28be2f8aa18c67d0ca252d40bf881d2527207c35d4c9781561b2c64b950d25261cac99184c129ee3ce4a1886ed2a0f52fc98c8e15228153de05586cb0226325ca8692930e5607c499184c1286253dc48e86ed010e52d45858ff70ca153de33e86510dda52d2a18d22526314aeea5a81390ed650c2949c1132a1a325c05586cb03e2538c3aa8653098205dca7b929325762474a8388672a1219442f585cd02d201bc7c0830d07361232a84cd2920e63b9aa83caab04b2124295dc17729ee4a4c95d95150ca14aee69492baa9ef4a4ca7b95092a0e1a52a8bc0c50b99541ea8385eb001e1734a7580bf297a01bc3b582d9057d542694986512a0e003c09e9508aa0f511ca8354f7a9b616e4a7b95158cee219aa89c0c524b953de48f94f70c621ad2949d29310cd05de29d817686070c0c15f5447850a511aa86c8632a1900b629d802caa232f8ca87c66917bd400e8018c02a9ab5354694550da9c6325c05586cb0eaa535c98c550980de09ec18082bea0b7026c82d906724f153de48f86510d76058ca5554d787020cb264bc0ab192e535c9914413856a104aa6bc4c127a552567f18cc8a7a7493498c51db8cee18749e94653a86e130c591876d0ee653ac03580150ca602244004c978226476c1e7928101561b2c37d8351081a325c394872b0986535c43086ed273e1dbc13482af00de03241988355292a2fb45cc8c83180a2f4c17b8adca92b21c45278d4d107e318460394951919535e376876f055e01bc064833129a349741d54c9786a2476c08980ab0d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x529405593d3077a07c4a4a935d211213140358751072e53bca5485c710fe18dca76825309263e04773864eaa0b211c62b54ef86a20cbc2e394a8a92b0ef4a4a935ca9ab31dc6368c851736301c5ea94b78f8e384aa4ac51727a61734a8693d3097602ac28b85cd019201bc06094a5077a5254a5b88571eaa3d6c7fe54c5a9de3232a5ec62f295352ec2e654a581564f4c31785cd077a529484494baa7d33a049f488cf263d52961de935d27a612ec055862f0b9a07c4064806f294a0e4c9268919091a0acc19654a581564f4c31785cd019224f428a887321b14f4e1de9112a68f2f445c08fb5177d0ef61de80ab267b21cc44c50819cf637fc9df93471bb23734840933d187d42066ff8e7b21024f4c0ff84d7171536465f78c77190a2e6c5dc8bd5294607fc3e38cc906b236429bfc84b176a2ec45bf8b5f173e07fc3e3836522cb10a46c88cc8a15f4cb4a2094a5285e212c8578ba50bfe2eb26fbc84b17dd0ef6a5484c101561cfc3a087270e72525437d94c5077a37dc8b2950d0b9937de6fb85f50c4218bc9969441215e318463b8c1d190a3fd462150afa85e212c5d28bb517623fd45d64df790b205dc2dc85cd015e53543288665215e232c99686bf0cee06dc9bf9167119e31dc60e8b9b18862ee45ea8df716f5459e60c8c3f176a2ddc3039166a6ff4dfc62250af90ae42ba9edcb7f1c162e7a857c17729aa194433280af00a242bc34a8185031e4f6c1cf8128a7b74f6ca828c6118ee307462194bd191954169ed942f10964dfc5d28bb1175a52f62ff8e4ca15f05dca6a86510cca02bc2dc89192a0a1afc0da81b70196003ca5e87c1215e31dc60e8b9b188632345dc8bd529462dec26b835908a542bea17937f115629ac4258ba5215e2ec29bfcc79173a307c5dd8bd716fa37de0ff804306b203741edc60722d10ef6a6294a9098202ac39f87410e4e1ce436594950df64c941de8df707b6527464643dba6fe212c1ed8bb517622dfc5d18fa9173d5436a5d92b31d2e4e960448d28a2cb1cfc39393a49bef216405543bd90ae2164a8686370c5e45941de8df6aa3f2dfc5d18aa7173d54360bb85cd29aa194442c85b900a221cc43d950d1bee1a540c2818f025245941dec84b077954360bb95050d7e05a40dc80bb288e2a0aa62d4a9098202ac36594c52a130e4c926832ca9bf10a4313c3650c4d5316a5480ab0e4e1ce4a4a94c51c4a537a9ffc5b9011215f49ff54dfa09a537a712d4eb02ee3892a62c0ab292a1b2c39c87270e7e52a426094c51d2e0224a6f54ef97e231e46438b9d1812439c5eb54dfa56634a443c85cca98b14ec2dc887910ae21cc43d85cd127a0cb406494d50822436432882af1eb61dbaa54c0ab0d9641bc39f94370d9652a4814873f286e1b2c1c994bb066152a61a8902929760ccaa4ac853015551ee632884f17614f7e4238be4a7b7306462e8c3f176a17fc8b353d3982e4f0c5c353b797de4dfe4258ba0a6db2f944268bdca60b4c149bf4fc19f8230349ef8c20877b0ef460352f5a9de31da95dc333065a0e64066524f90be2f4a8edcb89154e2f0a8cdc93f1f69439600792ba9d6b317c60d8c8b273e3104a1880591a6229ca72cc7c71c9d35d655390e513692a9e0ff8eb48ca720fc42f8c7718862e6c5ea8c1d249e4f4a277c43f196d130e63b8c43190a318472c8c1c87c30f6c1f08ba0890f466ca3d411390862e22055c0ab0226121c44c88a109861c94277892527221004260944e89df02ac261872b0e4a044c2778487113222841e788cb0df6244c55384c125664db443190fd025a193499a8e97011234a42e685f50ca62fb463e8c8317a63dac1db87c52929194e9db8845202a194a553c72b0e4a0f3c5538bed18fa322c6418b99180a1f147278a71127e44ac4318bd2954f512497c884318562fd46168b89083a1f1494d8fbd1c9d130e08984ef0156121c44c88a1154e0f3c46586fb09862fb463e8c7519161f448ed8c5f1aea13049598403025a4f6c6024d75991631f463a87d118362fb425386fb286e30bc3058d750e7a32f45cc8c052a36393c5358dff1f8e48864328bd29aeb31d43e88c1b17da0f3c37d8c830b3a35d462086550c9a04b433288651bce48845e951db9916232c489951b16463a5ca1b808925e9130e08984ef0156121c44c88a1079e232c26191db09824acc87e8403025a4ca44228ba117463a149edc41d1fd6393a8edcaa711961bec8ed873d197a4be44218bdd18162e246128bf5083a0de430a8e6528a9494e5fb8bff24a62fca8edc92508024bda261c11309de02ac243889911422a9c465890f12261d5426184c126da43f43268e970b02476ca5444c38d9650dc2618ebf16464f6c4218bdd029a50aa9edd4bb14fd2c8e33b864c89df02ac0898487114213bc392872b16462e6464193db27221004260944ca7b7322c5f688a1079e22644658c0505ee218c9ed8bd2a85309a456e4b2389de02ac39587250226121c44c88a1154e1bec59189252722100426092f6964722841e788991196244c59184c121fa4cd44318845176a2e845d18b7f173e0bdc9edd12b15ba27241348d4d0ede1f0476b4f4d883a4a6a591cf39286e130c591886329be1db4035855f002a19f43e094c50bea4be4329884327b621c2329ca4f14b6353449f8ed717062fac5ec8bbd08464a6a277c0ab0226) (ReplayFast.packedGroup 6 0xef47798d43222e193432893f31a763a5c1e0885507f20ae404590ad26b9445e0f9933d222d511e4278c6ea7c730e46098c6f270a402462b531798e2320460b8c3d18b6520490fd0091a81445e0f98853015607cc6a18ef31fda19541de911707824d7433286fb0d961c9c0e681f523a6212c9cc51d397762ec449c8bb29a873bcc0f980ab077a07c44508d4327e6487c69d4d439fda477482691d30d1a2a0c6a18010a3a73fb432a813f209a477433290d7222e0f1413e828300221a1c33c885526ba21cc03784a70df61d0439f84c110b20c5c028933101a23f0407a887910f65204093848d115654dc9a251179fda477454150d78e724d72779c1f301563bcc86b8cf10c9a19444c0814507820ae4429855b28fa14ec05587332776511a399c55b28fa14ec04187330edd435e0f9933d0ddb3bcc0f880ab222e1bb498b86ed03e202ac1de855b0c96103c84483ef0a2e435a376c1f1015607cc1de873f0dda50dc2ad864b07de21e486bd0d721d53bce05583bd03e23bb44508ef319e22a0a399c8010e661c9c8444ef383e6214c77949f993f2276a779c1f101563bb477991d3262f47746d54ef39de607c405581f30e4e38948e9c64b078d3bce45081f30e7254ba264d2810cf646a20f9cef3015607cc1de84c8a22f46fc3258ee89de70ef4587c8a126311326376855b09911bb632a83c10ee51326916931884a71a3c0a39179287907ce0f988cb11324c5a0f9d11703e61bb412981c1161e02ac1de81f10df613243328fed0caa413498b8ef3044e1d244508cbd21f20f0440e882d26de00442b3868726d24b9c5848b5118fa301463a8a81084a109c21191d312714dbe10582e69de74c5c05584c91fda195409f81f3161e0ef43a98ef311414c5e587952e899302ac1298b0f077a07c42645117961e0ef49ae88a1015607c41de81f3161e094c2648fed0caa04fc88b874ca617520445552d38fde2414a455117a6ba3bce1fc806f09764872264c4c91a752c3e0f980ab077a1bec3658253222e1cf439d8b0f1de6226445088cb07f20fec7bf8d3b286e19541e081cd03ea1994a2c92f726dd2c3e0558b0f25a61a3433d88b927c654a2969c64d1a763a5c13e808b068d445e05582530d9607cc1de86ed26324c5445083f91a7619e433b867d2a4e219a69dc64d0ca2156c09f806e917f2f3c2118c008ddb02ac12983bd03e21bb432688b911324c62376d4fb027e156c037827d078a0fe498c425381560ef49f98fed23ba34ea0f9c1f3015607c412986ed11423c7c3b683fb0ab601ba129d52f03e602ac0f882530dda3e42129c1f30156003442d87251e720ef47799043262a0fe41fd898100de19f4260943d25a640c20f9c0ab077a445c129872f0e62422426292b323ba01b40f98d3b117e22841e0930a917f445c9be44c791ee4df2129d11701560ef40f884c7256605140a3885b1d2622fc39b940d04a64c549ae4efd9bce1f1477e4253841e19e400893bb0506094c37682e6917f4acc09f8757097601bc264c27d117e0f12263d11701560ef426484c7081e01b439b91dd209a19340f9885b1d264c5c9ddd3bb0432004288bc0ab077a445c95984c1027e01bc98c953b87f22282a9cc27d0399445e39480ab0d960ef4a1b91dd0caa1bc498c88a10782073488b5345a68a31e2a9bd08114d54d1663993ed268954d663c8b9d183e31145eb8c0908ba2df2a99cc73119e31e27facc1718f63fd462d4da78986369ca28553184820b9aa97c3bd26b954b664287c5191947ee8fd8bd0a7db2ffc2118bcca7974bec6215141aa022f127c0c06f07da487a779c3bd26313ba614483cc8c8346ec779846e877b190443c864110aa0ef42e680c12a5e02ac3209141225a07c4a96940d10a6215c7aa864101560ef489691412a5e24f40f885cd2a5a5034332908910a646fc9f680c91f021314036904d0d2a022c2c58ee8a7732f2c5fe842327713ba63a3887310f64f2c7748314a7db216442b93eca7d74fac634552d818203248a0952caa5f190442a83bd0c8218bc2e680c1019207c496180ab228244b4a969089098a50348268b230abe199433c88591b5644b48df801105060f141f590d9122a4fb2a96c4bb237601bc90f8daaa2831b2c260887b237941be1f593789d732ff43c08c008c830ef405586410b8e3ae4896937c9d731b2c260846e8c8307c405583bd225a17349be80c1019213048dd806f078a09f48a043bd815607c41de906f0a2e548475c88790c8154862f5864c9d7341bc28b84c70d9602ac0f883bd23ba5484442863d1d7154ae199811d065941be055912d20de444aa94c01127763dec16a8838aa4f004410b93baa697200c9a55143828a19f4327506f815607c41de91dd0d96548439c87270e821cfc8378f5300a201ac8a188590c9a413442b887b222a477c75c5525909230a28a1cf5323ba44b44298b23294a4c9442c93312a4a548c211914310922fd2a92d331290250ac456884914d637fca285523978621245ea5521815644b499153bba7760042a77cbd3180a108c540462987d6433c31453658cf64d92a76c7e1259552968df8085292b1db4a758800877b156c20791bb0d960f141e3846f028e1fec140827d27e902ae055933d07794f4e93e8c6e877b02ac42a80ab27a60ef4a5294949eb3022c7ac54a58e8a422443c94a8a92b)) (q (ReplayFast.packedGroup 6 0x460c581934b18ea2e6463e893903fe48829a5d1830cca05ec5278d4d11564d2c3e8945ea69720fc63f417b90e220fc5cd837d16f503c69ba80f126461cec055817b15574c644cac5c90ba2031c324417ba64602ac98c8cf1132a194432685d102f62a3a4cac6510c9a174436a81eb03c61fec29989f08adf07ac36a417b81e24e0439d932301564c648c18b030df6219439e8f8510e205ec60b8b95179e2dd40ff8995039e1b520bdca4f1a9a4c6407893810936105c67893230156460c078873d0daa194432685d1027e3b9c9a5832906562aaa078d32301561944678864d0b9217440a285290bea18c430e80f1208e2a3c9ba80af0e761cf437d817b1196233463b8c7f173630746218b7b0fa2135c1be80431a8228a46cc89e30add2a3e36a81eb03c61fec2998a4c82f71a6439d873d100a1bec433883f18ee2e6c60e8b7b02f60df4731417b94b236645278d4d14ae33e421f80af2aba2d245808c17187a2e54a128b751576135c02183b10a0e153454789f306fa04140bd89530fba1b8aaaeca4f1a9a295c67c8a51145e1f446e6849b0eca07d420b826906a60c9c1e2555b8a720212a93c5390025445ea93860d222d556676192a8a69707ac0f1806f0a6214cc2ac80832695555e1e383cb05ba0a32aaac8cd2885554e85d806eaaa30ae420a554f98ea376463e554d8026051432b554b8fde2322aa4c87910e61ae2aa3cf6b200d55165f48bf117ce2f6477d8bbc874b01441d25543a1fa54aa85ed0bd00dd55065c58c3b1c162f12a9fcc250b3a302aa9ed1bb257554de5c481ff178532fe3f08cbeaa63305c30a8c5aaa5f301c63b8c7f1df62f52a94c78117f9542601f803b0be554164288ba2a97b21445d6544598f22e746408c0917ae2fc49e18cfb154d4cfe5cb8c7317a207fc99f5417a6a23212a01d40319094f6661c884f17514f564268c689faf350426b8fd6a77f3a8c5d3884d175d4cf642393e318c93d8ea828c609c132f6c5c38c1517822a9c5f94d43908630b2561c8d527b122164768c0283e3185460e40ab815612846a1933d03e21932265c63712790c06317917c83e3350c42983010996199405584a103e6350c0f88e090116021c56188850d2a444c37d86cb09661c9c3a084b7205254244329331265a325c5358dff23863daca2248859586444c70484a10032005c25984b7011616e43a08727110a1fe432a8f6300d20a4418e82e710b20882442c8850ca94c161c9832c910b24647b193d502c6221435f4e098cca0c0c56193051c12444a982c6870d16004a704c741265a3822561c4b915854b462c587fe958721e4a3b43038cf219f40094301899602ac2508d4303e21954826813f06022b0c465932d260a1a34009830328fe4d72561cd4310a62b0a840d41718012b0e18080ab0942413426581f31a862b0c04588570d292b0e2508655027e413433280130d0e2b0c88987411c112b0e25c84b1096a01bc42a8ac30ea246ec9684fb3908e304a704c85910aa4cc49858a6b14de286488986fb1bfe4efc25384b31f8242046398fb318524bd4704547f87d60e4ca464301815612848268679002607cc0f88d4310a6195409f84cb060251fc3a09112a8ff128482686790026214c32a813f2226006439384b710b21fe4110806f04f20b9c86bc2b507890c0625c84b1096a01bca5e873506021fe4a3f90d6a97b21543a8548d878a0b4c24643038d9612dc1f7830300dd132e6a188c5099550fe18584908997350c39c91131a8621e46a180ab094207cc265873928ed4f567978f628997350c26588c592122262265cd430e72132c889472d918a323463188eb1811132e05584a10caa04fc25a806f1a86413442984cb0e7207c442b869526ba46ec43983c505561cca265cd43122a22640558d4309961cb291ac84717f91cb62508739297a444a265c0ab0cfa19e40098d430942195409f81f10e72132c88984b500de09e439681b925864d72396c3ef0789132e2508655027e19f433c8013122a1ce439684cb10f21afa795c8ab0fa20ef2396c9150e5a1d1c00c862f096a216435f806f044220bc40f8f2aa297452ca46517da46a1ada6a1c0ab0942005c8be8d430caa41349ea522ba87e31f463a8c1b185e31043e8922aaa4f302c30a8c24a907520c5f24f679ece22aaa45d27519164f3e64188dd180949d69e79274a8fb51f46458c0511be317aa3ed47d11b2235c5fd547d98c623c4604542d985e3104915c4d70bf239c290ec8a1096a48aa8bec0ab0942195409f8d43285a44b48be84b5243945f605584a10caa04fc8be8d42a85b12dc8bed22b114145de45783bd1bce47ea181c279060544fe5e984231809445e3088c10a1af09e4a9882be9de7074c5cc4d43815645dc9be4cab99562a0e1b1836717091cce2be858b10710ef66008901179d07ce826817729d6004a055c0ab03e6350c4658899077a33c43268d3b0ab651f4429932d0e66527c9f98e972112215413e808b227d1cce05582810ab651f40f893250e660fb477643bd83e6214c1de46ed976a214461643bd815607cc6a188cb11321bb47f68655027e41348ee8665077a07c454188551de64c9499686790cee004414183c507de4d7437d87410e7e130442c805110f221ec06892c5024e459c9e488cf215b50b48be4ef383e60ef46a188cb1132435a6a1c1f30156) (ReplayFast.packedGroup 6 0x4c8c33992c308c527ce60d89d918ea31f43e88c411a8228a44a8917093b3310486185f916f24b0c6174463983631d463e87d11882350451489e3144628bc26b8b9916a22c245bc84630086141c2a685a313e6279c4a9915f234912b64668c1b18ea31f43e88c411a8228a44a88a23145e2fb45a88b09114e40f491589d90b82174496185c9297617d4294846320f21d7c3c284ac93c32fb45cc8c7d18ea2f4c7e381ff085228ac4dc833d068a0d541b280d316f206dc4f09322951f4dd498c86290e761cf437d8a8f18ee322463f8c1d293a1f444328c431a82181467c934914ae3c6c9a992c302f52a3e98c86290e761cf493686fb25d220fc63a8c7d18361f44432951b18820dfc6a08cf914da22ac33293231f1219442e8864d0f6e0304547543d94ae33e45ed8be717d21f446a0886517bd4ba641f9506a4db1b1c055462981e218a43cf910f263204fc8dd8a55079547ee45788ab23f61f1c9f64629a87a03c436486c70eee1bec98c862910ca49b43a192e900d615742b0956318fa2e64a52837f1a4952966458c832502301417b8efd0cca52949895563a6464a0484985d1018e193457b817b0cca293c6a6930b26e95296a52864ea5d31eec8dd91bd05620d241e2526d90ca4a043aa93752492157493695630c9949b63268665261629ac6ff883f28a118a698c943d01e21b2436386fb24da1d0cab792e90f7601ac2ae91dd2ad618a2974c3eb05620fb48f78417086e10d4111953925d2331c009556faade0fcc9129322a4db4c64a1e80f10d921b1c37d875524da55be3dd855d264655ae2e4952110cd49b6770891f250201b4034925907e60ac42378355072a47bc1e283cb019a105c0a284570116219c2dc956d24da55ac62f8c751906322c6448c7d1836126c5328ebaaadb17ac2e4556b923e4a049368b0310e2293c6a693752ad3520445643ed87da1f62ab1c6652502320c6458c7d1bce29ac5368dff148a558aaadc5292ab328bc3af54ab94d637fca28884b2719529648f86b50c7652aaa1ec0f10d921ea43db931908de0324991513fa27e322a96ec0f101561b5498c81e3294a112c22692dd287a33c296ecccd25b9529605586d52632078c0f5873b01e252948dd83eb2ab220ac2b2955b11721942aadd1bb0a62078c0a381450782556aaacc0f12ad20f34aac85590ca955a60a3814507823334aadc85f0e7a088496e87ef01060b9c299882f21915296aab83c5028e04fc1468ccd00de020c29984a510ba13ca666d55b199950b64d99196a5ab307426b8c429a2f1fb441c40f1815603c468b86d5225a226440e908d25aa410c1fd806f0a6e4774a5252d58572410a40ec73d103a44e6565876e9a2f4b5468b948101e202ac37d86d5227231d4ab5874303ba079c60d8899262a22841fd806f2ad22934678928f0cca19dca16556ba27231f463a80f101561b5468b87f90df61d5498a8b99225a2b2c5db88991142244c1fd83f9063a301484b806f03da378c2d781c717a6159429891332acb111c2228010a27303c405586d5225a345cab281dd03ce226498a88a107f601bcab4913919e24a3c97b5569aac214cc35690c8aacb03c48968d170eaa4c54a39d09325ed345e68b92d581e2322c89693289a2f03c48969223197a51f439d873d0df6345c63a8c7d1732306c6028bb70fa2425c6f18bd310ca4c4c62090a1a14222aa6f1c1ff1bc63f1a68bc73d015603c436a912d1596488c68b81e1038e2264450882b103a20b41fd806f0aca14c489983bf0ca2064434a85eb0b924bda6c0cd4d1b024d3c24d9472a2670f3417381450021345e39e80f101561b5489681ed0572228249ac1ed057205d2078c0ab01e224d468b913325aa00b4a4a85370c96559498c9567a3760f1aab2d3af0322409268bd1bf0512345c29b853b0ede07840378801027e4ebc77452d5a11a33c45265133926a03c405593190daa07a40f581e30eaa2abc8469565005a525429b91bb00de3c2c79292d5287a3d548499132aacb20fc8468cf114be0a240e681e11301423629e84a50eda1624a4a4d17a37e0a240e6853b0ede0b8c4004935a6ea4c64078948125020ebc05586fb0daa07a4ab28665261629ac5348a6d1bfe294c5178a452ace31d45cc8c83191231f4aa7908d0ef63bf43af8761101a345c2b48545093a24d2ab3c0f101561b540f4875525021bec78d90930ba241d40638ca302f5559698c80ab0daa078c0f5956519e25584526556583c607ac6788f1b107e174452f86510c9a14cc3fd556398ea306c6418c8918fa17bc75d8c410cee317aab0c6510c9a04fc299806ea2c317448b085c8998f331c042555f87da3c04a9c555d8d76146c35c40f181e244c49a5873d0156557caae9025028a06440c7868b1dd2087c98c83c72ac21b52aaed55f01e244c439e80ab26321b540f1821f2aba06440c7868b1e4a5586192835310cd4a8e1c892a2a04b003c812555f81e202ac98c86d503d62602aaed13126964b5aa1fc0110026003c9378605143544c63f291309e174ebc7855425882e0f229a5c53b0fc61db2078d37501e2199439d80ab0df64d2c98c942518ea306c63e8c410fa2350467c8a6d115622d44659381206a48ac20b86790cfa0fac66585c9028e1aaca1f9024a84b1994a2f9349907e4d229a5c0f10cca1cec39e80ab0df619dc9c093192646))) (q (q (ReplayFast.packedGroup 6 0x80c5f68b5116122af45db8179180a2ae44898c5f0b3a204c15181d51342268c4a9892919be04c41ec943282f34fec7078179014a33da4f0c629146e118c93686fb19ae27843a181e91cee1ddc6ac87b1114e35e41c791b69af352047468a6b1bfe210c6148c2d17ba302c5e18bf5029a1b8c766836309f62a8a541c5f510e1278666b8629290228dc231926d0df61d544f08d59114e210c5ee8bc3171230a45418e011c152a0ea408cc922d62f0a4f0d481113222841e78401124a278474690931ed629ac53889b3127e3b1c541833d108654dc6bc4ec797a22e0494d8bbe99af18a4a408a3708c649b437d8cd70e8642343bb8ec71572244c4228ba1176a2e7c5d690a51749423e5f58cc917a142362318629146e335c3a1948124da1bec44c8ec712264bdc42285c917422ed45d88b9f274217d4214862315460da45af4ec799363a345358a5310e24bdc2fa85c89d1b3b5caa24cd78eaa3e6c97b88451aaa2e845da8bb1173e17d48474a378c52118c93680f10eee1e746ac87b10d92520409f83fb113a335c45391bd1afa43841e5841708f24f0413489251ada004433c864f0a5228dc63a8c7d093634643b14d6d8cfa194266bc46301e235641fd813f0c521e743d987770df6335c3a18d6d07960f1c16e84471d1a44640084a37a90228dc5348a2f0ec64caa6b6c89d29023b1c6418c1b18fa35b489e8c5f0b3a20345208a3f145e35343b088ad04d250926b6c9251ada53ba763d481108a28dc5d98a692ab6195251bca372615335e23180f11ab20fec09f86290f3a52043bb86fb0eaa335c63a8c7d07960f1c13484170ec2126c68cca3314d9335e44e8cd70a5e51cc4924cd7908a19445d88b7f173e19940ff91d2946f1994328462988c649b43d380f10c5228dc36a81eb03c64254821853721f928de31484631ae61e9c0788cbd0e761cf493686fb211a210c6bc8cd71d8e28dc3e88c2b10ca265251bc6fb0e7a1cec65e91a5066e35cc3d38805111249b43608d1910e2219436a8899114220ac87e8543219214a451b8b9506f2300251bd20314d629a46ff8a2f0dca1d7c3b2829d04de09c43c98a3712f208141bc925317f5480e7b38e4f292219a45fb51a597062f64a1e920299af335c4f04d79985235e44504cd7a34a1f445ca8bcf180254c45418aa719ae21c28d2ced714d626cc6ff8a531c123504372954126e654da846c4630f4e03c465e873b0e7a1bec63a8bed1732301463e951b083a126c53589b3154e4882763c865273d34665278d4d1c9e3d9c5fd866910ca2fda4f0d1c31c025512314c4631ae61e9c0788cbd0e761cf493686fb0c52207463a8bed180a2edc63e8c5f2a36107442887d1115a30bc53885c90c4624fc4b88b78903b3e7497b88450b922e845d18e850bea399472746298f4e1b5440e889888c7118c9ba45a38cee18942f94463a4da27848d2846326320e04a32446393c218a468c8bed1912118c64192811732212c5db85a314e224fc846835506fe30141eb8ec6a11b168c538893f13c234642319281191218a45f6884b176e2e648d28c8324da2abc84686d503d6078c84a8a4d0a6e01bc05e813d065e02b41e783ff01ce30145bc82f7083a0ddc23245a393c2469468c8463250232243148bed10962edc63a8c830f8e49b44568e4f1156105c602866506fe2abc84686d50b46078c1a99207149946964f08d1918ea118c64187c7191218a463e877b234a1d0c60d940b03d229fc90b8a23145e1d7c29494baa42f17bc81151a588c634646418c8918fa1dec63a89e10f8e2d4455e928124da1bec3aa8b9910962edc99190932a0e317c5bc8865188250c49748a9b1dfe24e47388a6b05da07e44b68df11d77178406b8b3293c334642318c830c524a0493686fb234a1d0c98c81e91d761b544f0910e9d77306c5f68c750f8e2f4c6648a6d148a29a45178c8918fa485c75d877b18be1d7c2948b22a34b34645e98c7508c6320c3e386fb0c522fb49408cc914d637fc7058b989a3318a4231928124da1bec98c922b1e3620fca4e874303d229fc60e80c716f64694731837b180e3464a5d855d0da9469643291a4a93b20fc63b8463190a1f1c78d922b26324a0493686fb0eaa424c6309507294a293c6a6949d1155541e31a8cb8a94b2dec30c817aa93b21949a9546583d2435436a534981ce00ea974c5f5192632e457b522ba632118c940862924da1bec78d883f18ee2fbc6428bd50f8e33245358dff14a61b940ff8b9b0e86547460e918316f60da47314aaf8d921e7c8db457381860cd22b6c56d0ae6290c6ff8dd88b472abc2d1821728c9469663b8c1d190a310c6a4c7c71a9142768428650965f2e941ae8bc0951f2e9c1ae8bc293e7229c97c4463a4da4c6423187950daa07ac31481e3212a14dc03789e1a646229e06485d08f0717d42fc85c9185d12b64ae89f7095902c60588b2e8b47072c557454d86e60df45af44638c524c645479381206a118c9ba44ad8a0a141c2a685a288c7232c39d873d24da1bec2318c7719122fbc63f8c1d0fa212b41bf8865188618146a08a23145225bc4a88f1b290a199445386510ba204b469483b7031205fc84e44ad973631dcaaa8bd5294628ac1b381ff0f05118e34c873b0e7a201493686c10df6233463a8c7d18362fb43e889e110ca31046a08cf914da27644f984ad116a) (ReplayFast.packedGroup 6 0x44b497352078f0603c49038c6b20e21e5c0558ff9206e20ac73b53cf997a3012903c7830f2e02ac0788899105639dc9035397a3ba29da90bcf91242e2934790853d21ed4dce04b8091166a135c28352df87de3ed2955c06d07e6079437094d7227d4a2e2b187bca4b306b4694525387e652e291cc1d904fe0afa8b5c39b036e125284bc537237d3a2e4f985370ee527ce745806e83a703c44f98c6b03a620943c187ad109e2edc4f0d0fd1139074e4f98b9918ea03c43a980ab0f0645ac63e87d103a62fb44f088ab14e224fc9e88cbd114217246028dcd079e18d462f8b7906ee2c6a4f0d3d11b9a41d4a1841d393e631d48b58c7d0fa21e0c0558b9901e231ac3a9919b197a44b46e69075176e4c4c0e990971156349c4f0516b8f0602ac4f980f118d61d4c8b58ff920e148ae8129221828a194290bcf9125162932907c7db09ba1b8a8f3c447088a40924f9c0f113e6479c3cb937ca3cf03c43a989f32336479c3c192079ff24b9a901c8a701924e5a8f6d1bb1f69479e3cc853723a716c425d8564a34b024c04a846aa33703c49e8502d801e40b28b5c7970a6e43462d88564a11b3ed478f92de9ff343f44504fb5878e0f1409f8eba9e9b3c7c4c04ebb850201ba746c037006a1b9a73bc5370ac9373631685c8950f337c1f38ff919812a0e156920e93e727cc078875325ca4f444208cbd146e48ec9b58b9117fa315c4128379015622848969507079e2f945b894b31c9d28de487923893e703c497349e787e2228a4f0c5d1114202bc8f34979921e228a40ec17f02c606e23e4c5d10c6a411a3c1c0f126f9118e270803e86a301b492c42cba4920d44a6b424186f20dec5ae412f97ce1f445f440f188c604bc64580f111964aac55c8c871ae651f2078c12f1916118c93680f108c609041658401054a04bc231824105961f245eb8c79190232f464387c319161bec3aa8b9d1c160d9c4218cf91866295c239ca831aa903c63ce80f10daa04c49944241825e322c231926d04820b2c0f484730da918a606085d0848304bc645846324da0b2c239812f04821d5464584631132249484992f888e727cc6ac42cb825e4cd2120c12f1916090423141318262410a120d3290f4e49b445086d50656174497c412f88c604bc4658ab928fa35cc93a93ce825f118c9368629146e04bc3ce86d5048231d46418bed0f8e0b2c3a181dd03ce306c84a8537208622649c8806f124a30140b38e4f0ca229ac332867712da31043c18a7285971e745cc84730fa60b2a239cbed19061e7460288a11c9e10740988a7123362eda120d26d08c604bc3ce86d5146e09040f481dd03ce4254821853700de05b42e892f6848349b4231812f0f3a1b543148a370eaa090423987d38802410a239c79d05972b2c3b98537272109063ce88a11132249484992f702630ae43ce81e321fa14dc84a412f946e18a423186fb290204c419b824118ea320c5f68c7d025e116c55c891318be0b2c1138743183616742398a6b14d229b46ff8a2f148a553c6e6859910260a8c26884d5058a07544d0897913ce081429582710ec911ce55c891326162194a1842cb8482118c098812f0f922edc55c891318fa31d45a88abd0c52520493686fb0eaa2e644288c2f1aaa41d42e885f50c6a4c4c620904716f24c2c49c8e710ca2446453581f903fa1a544b681711d7504be1208c7d146e2fb43148c8318ea04c419b94810df6301420e8e4f14d629a45368a711bfe25bc522893f2a9e37340978bb705961d0c4328a8085973014641846324da1bec3aa8b9905ee203c40987770b1e22841e790fd08ca11a42b2835506ee065444c85330daa2de449281e3065618ec09280e7149904be5a88b09157a1bec9fd83d11f6a0ed45cc82cb038a09b43a1820518361f4c2cc84d5025d0906098846324da09043e4847303d2535c2048d590da91f261bf8401065a1b24450447382620904231926d0df611cc5358a7114a624fc3e48d590f621b2443288a7236e0d541c18db910e11f263148755146e118c45083cf113224948498843171230b45ee8f4d17e911ce09882410c52520451b846324da1bec7b395690cca523c23987771ab21ec436488650812229c8db833306aa0e0c0b28db90c9e21c4294955914a111ce51b86290eaa52042318899124a424c4218bdd1c9e2fd2120c1310c52520451b846324da20743e489e114d228bc97b85d1297614a44228bb30ebe1ddc40e87430c52118c3e48ab9122628dc09886fb25ee49b42e488452742228423982410cca474c0fa85ed150d278693695692616105c332824113c235626bcca5114ae28bc522875f19af31ec62d8fc51019090693688a1080a335c12086d499af2a1c6f786508f9320743a1862908c649b466b8a6b0f91335e6ff92f7108a4abc9c685c90c3a24923e4c629290228dc42287c9174120763149481146e118c93686fb0eaa20743bb8d5919ae29a451792f70ba252ec29488450ebe2eca66bd30b0cca278697b85d102ca194240ec81d14d6294c97b8d550bea18d4438854d908a15345bf481d903a4c2c33288a1080a4bdc8f69160826318a4a408a3708c649b437d89e118ea320c5f690d118fa2f4c21482270e86332460d8a8114d629a453689b31bfe25bc5178a452a9e1b94778859909a213540988e770eee3b343af859d0a520f665918c5e8263)) (q (ReplayFast.packedGroup 6 0x1cf45cc885f17a656b47f755b78dce56b6514895114e54b763298bed098e1cec60d873d173231d407895ad259e4b72ad6d5ad2645568ead18c74ab5b03c4ad695b391ee4f3aad6c65318ea03c4263926d17da1cec60d873d17323224adb885f17a656cc42e8c4109ae35d460295bd204a1e0c40f95ad2b6956f63f78441119156ee26b8d74ab73217407855b7898e49b404490c0ab6b26549e355b381e2194c63a84c717da1cec60d873d1732241496ecc0510ba310426b885f1aea2f4a329c4c701e2194cad495b315cf4c8c078867b0d1256a439d873d24da2b9c96e87b70b9217440628648ab67131c49d8652a9ef33c4040493b81e253dc6ef80f129ee24ec96e54f78f6e415609f865092771f843ca876f05022602329c4c701e256a4078893b098e1cec39e86fb0ca540863f0879520aa40843b794bf29ee42ec969828a8ca719ec3448ca10ca532de67c8cb695cf19ec34487e10f2a1dbc4ca8ae69277131c078893b2b531e9c6ef493b898e1cec93680f112762174ad488c9103e56bc99155b18ca21aeca44c17f02c65222ad7caab2b5b19442e886bb2b5705fc69455a9a646131c93680f11206217439d8aaaab4f54dc19e8bc2927703c442e8417098e1cec39e883f18ee2e6c60e8c4309ae217c5ea81ff06ce24ec7f755a58ca217440c48d28aae71dbc07786d4a42f046408e849284a73a743f7844b04a6485a70ac53b2ae520863cb8dde8b1b40943a985ab01e22414ad287ed1d3a163441095270a6220e43de8d0905760d1c70a8084ab4b3c849a555a3954e2f4aad0c7832181567e5a2937316595676008801313d5563e5fe8c5718722f2cac78b70ab37301c6308bd51886563c5bd44c7898e4df49e793d0ab332f9c5ef8a7317b5565e6148c211a82302aacac08901161fb422788c8ab27549c2a044c7898e03c2ac8cb9117fa2a9c5e5558f834200a2aa7c04305f553b60da86baa93703c442e91270ba2173428b86490ea606c41cd8492a897112c7c88082a557194409c9203a89643063288d290ba14086810868d0b6d4156035806d29d940863f088c920aa4d2c81041f38a7a07ca4d2ccd50685265e06193e48f07110c34788c881e303c40e99368840b33e452287cb0dca0b1440741d383a603c4102878318d223546354783840a232c3c181d31082320c46e8c051a6641c22d1cf431da108163c180f103a61d3c113874d0df64f444cb8c6918ca31ac3e392e72a3a55f45b885a31626480c4928c6708b6100445087771da643045358a6914da37fc5298a2f148a336c4388761101e0da416181c5052e07544d28204a183319c777849b0cca526c98845a3932e03c49e881d30e9a1e0c63592e72a3a2dc4abe8c6518d21d3c31685cd1b9a43044899477018202ac2b184b125662ff474987b90b460dec13e8c392392182420b8aa2932f1e0c07893d103a61d3c113874d0df621044278c7519062edc3e392ab18be480c63e87792afa249422d840111423b4cac78a6b14d229b46ff8a2f148a553c8e38d0d0f16203c4068569093a0b0c14b81d50a57265c295558f98fa3bbc24d86652862526e20b864d20ea34248e4949aaafb227444c83f721fa158c2ae957ba9761742901d037124a1004450920319a14aae42080f127a2074c3a68783109e2edca8e8b7918ea1d3c31685cd1b9a032405585632af643f43dc8c7d256651dc89e81e52556168c6029249093631045e9956394d626cc59f50c1aaf62a2cabe90c117fa480c5b8949706f6558c6134997932e269a4e9c9d30935339e673889cab1b17342e4958ba08e4aca309c6190c2630922bfcd2d0b7615fc3b6558997420dd45b15587850247ba16dc2db03960892ac2c2691a19560e31a85c8ab030ae415a825caa1f2ffc1b78bb094ab04fc52a89f2a923543ca48557f8ed20732860c06b1ff201a484689f313020b7414486790cfa4302abdccd1015655ec450557d8c760e5406181b31e6555ee81b90fd112e16bc73b5579882e4722abbc5bb0a3d168e9618dcd0a1a168c432809eaaeb0794037557395a22602946cc610c322dea105c20b251955c61ae833eaadf0a240e64e59990a301c72c8beeaad705a40b5832eaac7184c551555b8b5e1ad2aaac8471885074e07881d326d1551674a8898aa632444451849503623652a8ec6351279546e3cc9096a9df07bc0e48e8aa95b227441288a09fef06447fb549d85ba0f1aa39c5290c9d2086410830b0622409403785310b1950964dc8342a33709e41e241d383a6232c8cd8783279f22748c788991b2a3a540b392aca70b14a4948c2690ec9434e00990d2a40f005406641d38df6074c3a48783240e4e1463a8c1b18fa1f448cd92910cca3bbc5358dff1a8231049e7956d0bd652c29e7d1ab104a02acab652918f06466c65e9207270a31f463a81d30e9203c437d86510c9a391c0969089104a22841e7929117da546c9e78a6912de2194a5652918ca2174405488a10b921934896814507f248b41df90472ac214c43119291023a293481294ef04160d4a9e7cbed0fa2393c9e7538581e2481c3c181d30e921beca128665108231946098c671dde29ac6ff8a53270a324433b8cbd18ae2ff430a887125ce0deca1ed29f16e15096903878301e221049b5942517ca32f43288bfd292e391c0968e4f104a29a4450896f079e0edaa12d1ab104a) (q (ReplayFast.packedGroup 6 0x211c6098be51722315c61c84d726ba21642658bcb29be2dc2979cecb01ba0d94a128a08a55706dc31e812923be0634247498f89ae263a901c6691f0d0c06328862f060256ac2e64ae395c62f727cfce85177537069b58c6e946b31944238c768b9726cc6ff85ca92772fbc60e8b9b180e56ec5ea478385221ce488945cb9a82382222fcbf518162f0cadd8b88852303c4148845f0b96571c41087831906317c47995c118091e0e410858d2b8214322e5c45f0522232c3c191a926463e7c2e5874c902f1104221893b0022003c00988e100351e0e22f8291119603c43f088c910be333c3c193230b96205c93695a48f07232c464946d2b7a1e0c49d8011001e004c52e88e32049117e14888cb1c8e117a442c74327a1163647788f118b914364428bfa88bf143422f858d0e764b922c6d32301e20a4422f858d119621743a9926d25e5205e3269089102e565492787ef103e56c240bd5bd2b42207c3f695b08b1b143422f873d25c91446ad487828a1b03c437d8c7508be21746208a3517324c8ca52875318d6217c5e981ff109e2edc28687c1102e382c0558a2b2a0e26e4901450d81e20a4446587530b9651b4ade92ab0f0640942c6850d0a2216046e085cea94b03c414888cb10ba49b439d92f3a49e207cad7524fab4a232279bc359176d28d639e937c88bf0a448d493230522232c07885cb0e9a49b4ad290c12b522322148c6fb098e0a4422f8a35190631f479b924f0e86306cadc8c890ef631d43e18c411a82288c517875f0a521932927c2911732131c3aa8a351e6e117c93680f10df6217463e8c7519063104991885f17a607fc9e18a2b1372502ca83920396f2478606e836506814106305859d18ea1f0c5a88b09157a31046a084d7145237fc73889e31432290c33586670a0e204c2cc82a320fe0bbc82086a49e6f0a4407884c7146a571c62f8c8308be3cdc3a18c1b0b3a4b3c63a8c7d0f862fb437d94cf2b7231046a08a231bfe25bc521880d0eee1944450812d079e50ca79bc2911732131c22f80f1259e301451a8bed18fa320c37d885f193731d45e995a319f64f0a51ac45f24da0a445f684c7190631d40788a350f3a4b3c36a8c0502622edc1e88c9b17323ea49274c9b8f3a1b5497981dd2b96425251ac29108be49b407889f5199e1944326853719361fdc8128143027228d264dc4c719361d5422f926d1e6d326e22f926d294928d6526806f03c23fc222fc4c7146a117cad49202946b4df422f80f12b8647824adc9f5299a194222fc0f108be57349be445f81e2131c1488bed0df6320c64d8c0526fa571ca678c5f18d631f43bc8c750f862d445848abd0ca2193409685291eca28c451a8a2f136637fc4ad8a41101a203c2ca885d10be31045e98e1909b60edc22f8e42a99f301420c924ea3c30a449ee4a2d945a28fa64dd37d2aba4f42278c44108864092148c4f101e2326c1484dc19a52195a64dc8b71c8d1d3e2c28540852313c407884c70e9e571c6e092cf24da391c328864d19361d54aeb95db1176575444b8167080e43f436a831d23c214c40f1822105220b9ca6755d59142356436495d4abc717444538d592bc335dc45055df98062f445538b96abbb31c46008bcf154e2e52aedc65124da1f2497b55d99ab2228436a82b90815575e42f80f0993703c42788651098e1d3cae38dc12b72328c72392cf24da1bec3a1885f193607a436a8d59112e57560b28332aba72f3cae8cc3d19da2dd2ae7cc5b03422dd264dcc9b29ff53fc4384a7f83d229faae6c8fb1da24f42901d20327a13706263874d09e203c437d93d110824b9ca8e8be516e2255442e885f1626491c5fe8c39179621c406e84191b81527e1bd8b5e8e9f13c4263949f0e9e1e7493686d502622b2c3b995cb8a6e57268218651057257160b3806ea93f13c4ae2926d0f3a527c36a81e925ed571627895c501e1571e47c8e46ab8b4f44973955d2b8722dc81b47c98f92172268fc46508ce0b0c0b98d1eab8323ec7d355bf8a6e1db2ad6c1e529ad5576328920313ea193409c853719a252d2278c4c726fa13c4aae875521264c8aad4c089010e1ff2aaed37d0e86557427884c701e220fc63b8c1d10be21745ea9451188628a426b895126323c6c76592c316f55576278937d098e3e7c99154bf9eea19327cfd26d2126527c3aa44f1a64613c42638f9f2aba1ff404394beaabb4c8c04494bfa6fa49b48604f9fa6fa52fc3a184f101e21f0437d885d107e310c63b8c611736180442f8bd506ce3e7c43854bfa6fa49b42638755294b4c8ca4fd2f30ca2174432685370ff54bce0f38ff089e34df493684c701e21bec42f883f17aa321463b8c6109e231fca4f874325e62e6c9e18cf92632295ca8394a4a93f4c8c9be926d2b722aaaa32c5291ec913c69be926d098e13c43aa8f37a64656a486044f1907e03c4263937d24da1d0c27885bd2b7213cc97886512aba43026fcd4bf1bf2020a2dfc38f28c913c6045853b293e1dd43b6828b0f3e00642df84f11e6d56a66aa86510a361444aaec139221e2b6473b94b4a93f14ec56845cb8ca2527caae817f0b952bae29d8aeaa5bb136c67f4ae799ca0abc208493b8882110c5ad4653861a122a2e5c6510c5a34a42e544c781e2131c32995a915ce131c49d8653898e1cec3298c1b18ea03c496e86891882135c33d939f0cca) (ReplayFast.packedGroup 6 0x2f5c5ce9425162d585eb0b870f0e0e2e5ab0bcc190e122e1ab0ad1b903d2099c13183070449533e5ea8aa717352c7e5e48aa7171d16c68898291163e40a41c985b11232371c4438639299e493432694370aba1b3aa67c32f019a1942979cc29184230cc5b48bc315c6302c5c4953709ae4bca2d8c291222640a458f839310a616c4996961518ee32349a995a5115629ac6ff9611190a4804a678b9aac2b0a448898b1f205216c4424960b8726214c9968c29184a30846198c2d0cd21f1c4558a6b1bfe582c42c9522ac2707a4a6b560ba4022e24a67c7091c1546e60f191b8a8431f1c38394ce8b632c7c81488530b61398631f8e60963f444c1488b1f28422fbc63b8c43180e40a44298c8d2c1656949928e4f14d626ccb07961190b22f52b07c4f5154e2dec5cd960d87324802b05cc07188631dc48a8fb110b2581460e8bd516f6581c22e8b9aac1318f4b01542190b2444c58f902910a650841489325109230a4b038782a8430a4448a8fb110b25814b03942108bf2164b0388491852117c610560783d20e5c8dc56058c7a0e64443505f8f2a1b3c368943720bd580e1d088869c8757941b08b5e963f444c1488b1f17de31dc6188c611886301c2fb902910a61cb464693532926419c4c78a6b183a26cc4b685df09b6137442c8bd522462a9c7218b7b1736248c2554e4396aa2c345609123154e390c5bd8b9b06aa07a4255804b04ce20a41044b1f963e5492b00c72d1f8230946108bf51866302caffc41d131d57f63ca86cf0da250dc0f581e32129292e4c88a4aabf7078c68855f9a86e57dea7580ef0ee52c7e148911310a640a4424872d17ba30946108bf51866107402c8a6b13662c7c1cc885923b748048ed4b1f8e5a30945ee95ed163e57d61c29200abe730946108bf518662e9c5b4841d12e23ef67de8058abe33e3c35255ef89ea2dbaaf6c14d17862fd45b48361184a30845fa8bc316d22c5caf5cd0109e93ec631c8da09b8f246431e8fb089eb0d846e344a3a64a5312207c40f0a3a128c2c084f49b4324546d055e983fe441aaf3c31304ca099c0e3822505c60b8441d86b3092557961ab835b16c9576e3838c128c870ae403745b1922e0a441c98857110e194432685b12bae493429b855d0ab2576a2d8c643019a0cbc92685370aba16c4aedc531106620f416c8802819b02a40b280ccabaf0cbc08c8d290312123a58fcc3118662e246108b69163e2fd27b5c70f17210c069a9948485230a441808f6b1d3221fc2e686510b9205940558cd12a1957564288c28a92331644798bfea62f213c5fe4f6b8522214c14883011ed64c5c485889d113235640b38650a62f0c041488f6b10ae334ea2e873928b61d0439f86fb262e1bb46db94590f8e52445ef8b8317b62f8c5ec84d70b3a0bdc6698a3f102552467e094912ae657365d48851184155ce72684d70cd239e420e8bfaa92355cc605531790e656ea2e5d48128b64c5c2e58a6b22ee3b5ca4855bb913a35bc87e557390a22e92a52c84f17593dae7b593bea5fb30cc61288df17e93dae18082910df656ecab992fd1ed61d2ca5295cb24fb4ffcadc95a924f93dae7b595cb9852570e4268c64ab77242c44e889921fa1574326527da7c6516c93e55b9ab7240dc81988cb12163f0493e8c1318de4c447268c38a4fb49f43e3959717be2f6c90f8be2ab2f1f1cacb8ed6ab734ffc97f55af9216391aad5c6690951565e5358dff109a565aaadce771ff14bf6148830127fe31a4148830127fe4bf27b5c29106024ffc3a8957325fe56a4aad945b10ae3daaaadc90b0c722274aad90fcab5324346994f3f8ef23cfa7b5cf6b17e22f945c18bbd296e2f627b5d5a90df63dacad58b89109a2e42ad5d003109a30cca5b8bc2ab53315c6318b8f179252dc5fd500398de4c445e581ff1c0b0d7c7024f6b98122fdc5df8b8520063dac334949983fe43fa9ffc909247542be9ff9498955f549463b43018522214c1488857052256a439f926d155e0c04ad5942b10b242baad5caaf205105e620c8178ab532abc9ae55a5990a1f1c646559598d21f1c63754d38112534a2e5cdff0b965502557d59524da56945575595ab2a2abc148874b281a569670e8290aaef00fc0429576ab2b565455755a181561722a73d4e718dd5676a4087c31901565618087510522565405584bb0f7e0aec43d91b6ab2b0c0414887510c661722ab9c859052150ae31785c8955f0a444298aaea72b30ac9ca8c0a8f071e0c5ee53e180224f829cacc25272a3082557c29110ae2aba8aed24d2ad6123a881d1030dc52abe557829122261cfc180915d2aba4d0a8aec29122261cfc180885926624574467942aaabb1cfc43988790c9a537e35a85790ab216e2557c29122260c0442b8aae9cdf39bc374542b90922b8ca154aaf852221643a0873f00a249b443d887913ea0d4455786d503c6425429d853729be01bc04380832ad602f409e91df01e602b2a6fc8012ae5533e6ff8d411841529642b8290a6d714dc326515d909230b2873c00f2b391e0e6168b891786439c5fa430185221ce41808a348c4f28ac1b280dd22b90c06148873910a64e1c14887470e721d149b58c1d0f060c0442b8c611886135c9ae8b9b10b2132c5ea94a30c4e2deaa12cd01154d2c7e3348b1ea2db031c1cc863722d94dae14887450f06215c18087470e72))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8ea2e8ea2ab3b0e7c31f91629d43003c009959c99c34ec4750950110a23382ad5c63f00961d2c7ca8695031e061417f5219801e004c0088a1a99c3199418f8bf5185a48644298c33083a4ddcaf98a6b14e224fc42c8ce0ab3b004453b55978f8630aa750c8511d4155deab98ea29d43212c6188ea12ae7242469f55478ac216eaa8fc2b90dad48fe3e0923eaa030bc49d953b5914a4ed223fc90b08fd41fe049907ea29323b48a452658c3649927eec1911fb946c639d91b0902f236c40b506991ba41a2a7cc7011a814f0e38493c2a7f720149fd51cf87ea473a6b7c913227a35bc20152d9867e038406f92d8950f46945434047a20a011aa3bd4770b914086207902094ab29540375177914a45da8cec095233952c61c895d6931f17fc4c7548d807255da23fc62f08fd406626e9018840b1bf41024de386d6378aa3fc43529194a5ea5885c8a0ff007c83f52658e46499207ec71d01f93f76043929699c71da46714e1f91b63f72563c9171c3d205e2fb8ac6890f205c2435453886a51fa320c06d0c812d0e1d78b42a89717e453954458fee512a9fdc6d92b394d3e09f94f8a5bb0ebcaa34e4388b6390a93dc9052b79163633d95c68a1b16342864cad863e32b28afc37f13f5456643494528bd3161c2f445478a8e457a4ccc9131331231e463927aa2ab12848aa4b4f87362d3a77bc093012a11b26fec79d0da11f563ea85cb84061b922d8c6691ddd103e3ca934a85e316c4ad788570b620bc4148840f0906572cb0d85b105e2214c6fe840f0522120c9df88592066516c2e58ef71bba1c1cadc4ddd98263774acb4ef797ba2f8c5ef8bdb2b562f922e5cfc10b9631ca241c79d0d9e57e4368440f85e2586c2d882910906383c20782910b620bc42418e0f1bfa214c819961b10d24c0497f88591d522f9c5f18bdf17b22d8c5de87c70cd23bdc86e4ea9a602516caa38db7276a4d3c5e68a6b12da45626dbc7c726023b5c53589b32c5257bc3e38ed714de2864535896d136636dc5b2963b177d36de4d9951f12da37fc4d987c70cd2375475485df000a137496e84f5109a2f2a241cdfd10a616c4178961b052236dc819945b09064fecaf98851202d4fee81988592be63b5c53596312b9937f642982f10b620a446198dfd2c3e383e3ce81310da137f642994589b6f103c3ce86cf0da212f4ae442f190ae216417845cb98ba2fac61f8c032bfe30622e1c41d1c9e3f8c9fd42f190a60bc42d8962112162434465961b0522170c6db94810b962f9c5588afd168a30a462c8bff187631cca8c934f18e22f3476b85f714d629a4537896d12de28646ea85df158e197407080df0ca204b41db83bb07a609bc1388be9929629ec26c80068b97586c14885b110a65884465890d12160bc42e18db729020e646fe8e0f0b964804a228be317be2ef45f48b830cd207fcb1154459dae29ac53489b3145e51122e5ce0f052216c4429961b2c42243448582f10b8636dca8081e92c2e172aa80c64d286e1b4aa22c3990c9a480429495dd1eca476e3bb8edf1ff1423e4d9839923b62fd2707c2910b62586c42996211196243448582f10b8636dca408dfd2bb6103e31f864d1a5a103a6fec39917d630b48478a6b27aa26cc90095de9b6f321c9e9960d0ddb31e4a2287091739170e241961b10a6588446585b1121a242ca2c948105e2551c76b8a6b14e226cc49f8db70dda37f46708fc12a022fdc5e28ba9154e383c6d185c3171554062fb94bc9bfb5884465961b10a616c4486945929023b5c538893f14d6551c17886ed19c237f47fac851175137f6b1088cb0b62243448582f110a6586ca2c95470dda4efca408ed714d228bc4b78a6b13661944326812d258a14a41db83cf11421ddc6ac8f6502c6577417f8ff499c326cc5fa8ba7178637f4a108e0f1b46302c2e1c0d319c10bc642b88590b625884485961b10a60bc4b168bf085e3214cb1785b12c42242c48688cb2c36551c2e193b514d629c44b6893f05e254045fb8c3716d65734b159091079e2e2c0f4935eaa03214cb0d85b12c42242c465890d2a8e170c9da8a6b12da0bc44d9962914e224fc980962f052258ccab9890b121a2efc5e48b61212219a45c096372a0155ce4b689b312162434465963b16e655ccb1c563b89ea03746ea8bfaac7324345b28b67154e2d74b1bc1e9072e0cb4b1ac8971e5243f2b19d5470b864ed453589b32c5258c64b688512be32eb45af8b9f01ba3752178d301187e2ddc9a682f08b874c046228c33158a2c445be8c0918c6321c5eb80b5834213d41b089b7136636644a88a19139a00a44ff846708d6170c05a866b07a60bbcaf8562f90ae21642d896211216214c48688cb2c364f4ca40962d1dae29ac4d99629109a2ff45e58b7109ea30e2b16d30117c62f7c5f58b63177a2fa43348ef7166d58ae5fb8c37178a2dac1b08b1aac5330845fa8b6909ea2f0ab13c55d0f71576e93e86fd2bb558960f586d0abdf213461c551fabde2f2296ecb7316c22dc437e92dd0dc9447e24195471dae29ac53889b3127e447c6fe88512a3d37f65fa8ba71bfa569ab11c7091271588672385b0ac3f21346375003909a2ff45c8900318d14eb69d68c32ac3b20f479d85b6ac3716c4b0cc9091a7e4ffc9df5059a0b2340479a4ef99df230822d8c8570b6150967018fae962f30246318b7d200e) (ReplayFast.packedGroup 6 0x19ec39c845f110e57f435586a719a60c2c24982e51075334e401845919a543bead49112a083555461c5003a35e2f5275ac63d23bd38169df80471bbb51748144047808e2e845ee936d0f0656e2557d3df17dd117e3a28ea8808f011c6ee878308be2aba3c1c90b2b75117e42c845f05e21994702867b264a4ddc53589b30f062fa4992937714d625b44d9944b1092548c6038c1d0e7e583a3c1cc312c521e0c1cc87412401117e17886790e722164754845f2c0e423a754c9150c7216d4443806323ad3816178867b2661377602382f10cf6199488993ff1216227481b83cf21fa340c9e9948110b24b7445a8a6912de36c61db812d0ca9011e5d182f10cf62eec20e8bb10cca4efc814890b1ae655dc44c889d008e2ed45d987771ab222d40b38a69145e3d942948654808f2eec7cf918f202d00160028db11916310463a8c2f17da324c8108bb7008e377480c943103a6317c9e89323197a10047078c8318fa4c2c7268a6b14d2306c4d9896d1bfe28bc6ea8e0522be2284a5d877728c9381663a85df09b62d4455e8bd3085227fc9e18cff067a2de45cc8355009658526eecc8b18be4e0446d8cbd190536c602380051b6136de3a192009b634f446b2d2cf2645011e002902117da011c5db8c05191631d4617947d083a3ad44248c8927a256ec4928d3d8f4e46c44504c9b883a30bc63a8b51157a2f4cad1912325b22e645bc835500964f44558c1e92372309a05ac79d0262383c03dd26d0da9011e0028c05192640845db8c2f00f6322494c8ab110be317c64188f318822fb463a8b0916a22f4c05a86fb052249b43328e9d0582011c5cc874318363dbc8208c7d0f3a556a05acbed17a610644798c4116122af47078c7d19362e6469e80b516f1326e63a8709193534f64798c75044e07a41ca91b9184e012c60d87072081309e133826305aa0892558c00527a12a460d0836109ea26bc014407ba6420016810800500f630a45d895a9152101ee55895a91a7a2164ad48853184e4cb417886651aca310c6188c6115822d546468c852b4a2f54a5185f71156263c80c8a6b183a25b46ff807b13fe177c07080df16f6136c67b95ab0dca1c245cd4d65a5f6214c61395a922262124ad4932d184a30cc6168bc32c160e3439f8a6b2842302a69ed5b917b9309e42c95a905e2214c61386950afa162c7ac84592226334e39c8917072620cc3d4915d0f6d309e48b95a907260bc40c88185091e0ffc92691130e721edc36784bd286e41325f4c84918852ac6814945d277d205e8178ed8800b0bc43329021000a2bf462c8c2915622d1461d8be717fe2ec42fb8c2718e652446698c79109210748338c7714d629bc53889b312da286449f8dd50bbe205c32e8859179a038406f884d18ca37745c9835f142244ac19e83d303f62fa2669cc291762212463b88f52b76570a613cbb118524ffc548c84918ed00168108005174221645ef8bdd17c617dc5ec8b2515220bc43328bbd184e2fac479885317e21f1c21188b314d625b46ff8dd513fe56642ef8b6309ba136cad58cff17061c243724c2797ba4ffcadc400590b2408461395d510a6516c17886651a7a00145d48c4517ee30fc5e291fb14d626cc5538b8b1bba359475495ab24f9001661388532baa0bc43328db7000a318c5fd8bc918ba2e3c72a8e04800b36dc81082f1184e57544298db11a7a4b74a2d86650bee400c6698e0f21de1bb48fd898f203229ac5378a71136625b46ff8a19127e3824aee8dd50bbe53d4069800509b64bf488f83990c7e46e488a80b901864e9c7aa5115865e04942049114a74f356477552fd970a4f0c5df511f9aa24b649d350ef990e577c70191faa00736dc61395d510a6400a6dbd02105e2309caea88531b6234f46db8ddd872e0bc47ac8cd303d246e4112825f229a0cb26dbd02105e2309caea88531b6234f4a2d93d51b6e49f43838ddd183d36dead58db72c3d36c696e945b0cca2eec5d68ba3202e2ed45cf898f0bee39245d28b5f2b56447a69ed5d510a60bc43328923205243bc97e83990c7e221c39f9112928727fc6fd84f4808f1c2417b8aa706be26d44db89b31ae233e44a889cd1a7a011c6d88942abab0bc4429961910b21cb433290ef25fa56ac4248c8d180e2f545cd8ed51c062a9a97ed2dd0e5a21246218c61191a263c60e50efa60221246218c8d180e2f547248b7aa11f24ec6214c2785e219948108bf5174e214c97e8c3320ce29acaea93ff21de309c66988591366423cb1450ef90b22fd4619841d185a199497e90ef0d82419c535942118163aa4ad59536abab0bc442c8c3117ea30cc33292fd20ce29ac4d995ed17862a9c5c495ab2c01408667093b2a01f1fdc482830b0f2a403c810557792163f22a80c39d0e96221a9d8c6390e7e56f2993cc6f0f3a32024c9c13d02dd093e31c89150e8a221c2da8993107a1b4400882b3049e07b2670cce12ba93a8e3a3960299c34ec4a808ce10cf619949938ea31216226444e82bd063e102c0b5816d2aee2144aed43a3910e21641d155db97ea30846198c2d083a1f1c45a8a6b14e226cc6ff893f20d22e24aed8c0b2be71c1c6a055db9cc22164b1450f18c7243c2aebc6390b6a009cae5c04d23ad56f611d8886932724543a285b5132556be077876e9d6f20ec75b883499c35754ad78ce0ab7321245f755afa64e)) (q (ReplayFast.packedGroup 6 0x32ec4248a77272a3a8265dca5f272a2d6a501c85306022fa41c98869000a0fac1978f5303d63b84a2e932d1976280c6148c25185a30ac5c48c330e12216433495371271280e180945d10d200145f48ee11ea6078c0f5839307d60cbc65d9557028e21249968c77186231845608c8d26a62d546428c7f1736297c2fb901914061c2424b961119fe24e265dc3eb29223ed43fd8437086a32ec683cb5b10923a8265dc53b0ca9280e5018eee97d3377418049cf827e443a180c30118422fa41808c2110d2001465d93212bdd0f0e25b83c323d90c061808cbb139e4ffc88949cf860221a40028cbb1a0e444c1fb89ce9a0f0c0488983011eaa32ec434800507ee4d8c42c945b1a0e508a7aac3011eaa444a510ca2118f13d56434800519760fdc6838f55028e47bcaab90e1055a4db444d4f559976516c68383011eaa2164a11d3ad272f21349afcc6518d231bc5c8870927714d16a4088b29eab21a400283f726be079488a9557225a158c2ae81450c9a4e5c7aa52c985124d1496487e3002205141e5951b2375341e65d8d0727fe0c048895395828e4e54a11832b1e4a2602a11c147015a3dc467853958172039405653458fca0a1c9644d07860232ec683911311ea40da683c869000a32ec1808d0722260a2400a83f723924d8c1e5813f19a24aeca3394ee9a0f21a40028cbb10b24d14a118d07065a0ccc1cc80cd07960f1c1438e9f08ad341e8dd83f30a6e4e546d581471a0e195c0169494a84721a4002942303de2a0c15d82b928ce0f12a11c869000a07949ca8dab028e341c4c0802d0d2a525479285372375341e68387bea72b14f49ca87bf0ac627d482693979ee61a529cac53d1c494d161fb9037268a4db643b832ca68b4d140f782bb28ce3c7a9a2c1e5225a1e8c52a430190a60c0297ac7a91dbd38be7178c769bab01ac6ea4e2f990a30745338c7e9bab01a43dd46f394ce2fca180c869000a32ec9908e2f06021ce442c911d1baa00640f18d1300d60fd409f89f3078e0a0c22b80890a821bca6ead11d1baa445288ec06903d6344a88ad1bb00de04fcaab4dd58f521b3c88a87a91ba944562ad84b7272d428e26b8feea1371f443878fba9bab1b3c2ad84b723ba4472180ce2f26da21a40028cbb264221646ea9465268a28841808c2517ea30b46158b89186219a43bd87091cab0bdc77e4a21981232346438c8117ae2e74a1193fb0e124f0c5108dea86033754a32830117f62f242118d511ca90c06334917714d625b46ea86692602548c18089ff25ea2d926eac923073237549a1884918524e546164e2fa6da21a40028cbb10b238bc39c93a70f2a44c436881e3213647b48dd83c308ae3c94a7b509b897a14dc25b91dd14ea29745318a47143627c4211898e9c5f32ec434800528ca4c8442c936d2a4652448f684171e0e44541aa8e551c5e2fd46168c3317122da4334909b212139566318e5516de428c9da4e2f8bee0c04a5e8bff18f22dcc3348e2ea97b52f44248c06a97b4bd46438b7d173a03740ff90911a020d0a88ad1bb23da46f419781eb019a27cc0378287017a115c88a86549e0f0e6478354918f3e14dc71254658e82581a97ac5f70cd238bc4248b7a9e0f46ec8de832f03d6030c0374dd58e7e3c1a180c5f712464bd432d8c072b4a4d4c6ea8a6b12da46341808b7b0e7e0e6478354458f3e27ca990d321230e2164998c3f7225a35643d887b3027e27cc6be90e1050633cc22b51878f3a44b277ac6d501561b4265dccbb2b9936be383918699773bd46d793bf10d2001465d90290f8255cc9909445190e52043ce9330a88b4c843e086c10f861f1c9fd932726634cc43b6876f286e0a041448ce899773bd465d9504a6631e7439f86cf097a48ba65dcef5197652f297ed0e9051932ee4348005277e4cc465d8a6b277e4db497e8bbb218a508642c8b9ea6db1cb4ab9945aa1bb107c177846aa197212c64250c58cd243126eacc8d26a6431265dc96d1dea4efc9b6880521ba4bf45d68bbb0bee19a46ea91050bbe034c5d284cd0e7e432c3848cbb16fd432e4028dff219621649ed50cb92da2eb43349105174a1cfc2fb85df099a37540698cbb99762164af84cbb8742012c31f82ff2196149465d84bd011216ea9eac4db0dc54f4e043926aa74f1ce4831536d9dea4efc97e8bb52ae621245dc52fd90a23bd286ed3bf10d24cc40024ef5a77e21a40028c29174e4bf49b68a6b21ba1f1c61993211de943765fa92fd184a43749d3536d90d200149df8c2925fa4db43e393a7a66230ca9b6c9b310d200149df8c2925fa20145d38bf5184a4cc4619942118161cfc9b6870917124e9c2fa9301074221640258bc306ae34dc8fb81f501a649ac17f808719754e9e334896d136623cc5988a9d0bbe406426d885924fa2f0a86ec66921b94db69df8869000a4cc45fa8c331bfe26cc6148ba716622a7442c8bc3241e1b8c26d927ca66340a4990c8f524514bf6616957320514bee0cd86a2a4fb108c1ab92d8a1bb437442c8bc294cf1f0c2ce85ef0e0e299a8d8c037006600d4883517996b6113622691b0a247448c0a39178a363051477480870d1e53dc8aec53d2a99448e3fb8287288a14f43ba511f86ae26cc4b69175232e0cfca6485de9f2322bc45584170f823e4288ac53d05120202669c6390e7e221a22fc2f10cfa19e442c83931232) (ReplayFast.packedGroup 6 0x428ca924c7b8ec231ea851c76118022e5484dc7091bd501769928c77191a32146038b9b17aa31fc02e8e012785417ea4891eca0534ebca3384570cfa26027d2ca470602034431c94650e960e5c9d588869acf14cc2b24ac998ee32346428bd515922e6cad289b50e12359a523d3bf06023444814445f97ee2efc8c68b64849b19f48ae417583fe1f1c80540d1860221a4068817519c2011c702845f21dd05d618080d1122a05d482f8f5307d60e4c197909b0866291c126804f019a0f2c54187471f4909366e3824d0e8e0142523c9150726426c219843707d63d4c52381e303d60334aab8655286e4e9a84dc3eb1996123c0db80cca0bf03441809223205135ae2d68679107611ec35d4a8d951a35ac6094fdb9872304c6328bcb21462e427d2c915073a579c013417581a20c04911817522253dae1e383c5027e051c54192ba9ad73dac6324ce9850e3b724c4c2bb2a7919065fe88d3277111767c188bf084654a211dd031205a026c009809d047646821dfcce9062908ee6f18a3c837308ec5dd41758602034448a873910b20efc33c867d1ad606e422e81750c8245ec16b82dd0a5a20d43d589f28c833e9409f80cd0f6e190403785b3131214b27d2c3c7079a46ec169852c82eb19f439c891507461a9c0ba917b1d6b0b5c41d41b99ad60c041df867d0cf2199442c80d10e722454b02905f037205d48bd82d70a5a20d43db813f0caa50dc2a080191fa105d69118eb5027e344caa881749d6b0f341418655286e3f420dcd26f24323a842fc81b89ad70344180922310b2245439c960929ed33a615590d6877f0efc0684b0b99e20a0c13c95610105117604d926f243202748d08a0708ba40b21dfc7390ca204fc3db86cf286e19320dcd2790026003c008926f24320274816909b14790346180886901a233840238e0510b206e487742f1908e2fba0dcc30110d233840238e0507262464178867d0cf21994a2e8a47009e023ca7781b92792212497941b983720efc58582d7275e12540da910e9617123c24681b505b20b4c887876e877f11644008b0b091906e692683fd0a6e1e7c84a40d18602034448c8f4322260c0406889191e8606e433e8859077e291c6749453205133a633e86790cca0c0c007801124de486404e91a1140e006c7ed8a3c948f371c1cf81b70c7a477c3a08050939f0e7c0db8eb4877f0c04068891929220fbc1df8f5307263b84a2981eb24c20cbc037816909290efe18080d104b724647a19028849b24641cf92aa81a3273c88981b90cca537c67487f910b2273c180867909e619f4485889d11320fec1fb922d0aba47746b580d127d618f47d28655077e0f0412694c9275a5204523933f284617e49a08fbb11ba2ffa126c3a1110e049c12d824d226600e2523c7f9148e00449cb83a126de221c12d8126a7d7507c42693eaa9bf273c18090ad2225508e61f88dd17ed4cfe60c88dd17e542b64858cba939f06e433283011a224c9442c89cf284633a4a4091fb205229ac536946512da37fc52294c9267e4204aa090ad0ef637ac5c98b8928962e1a856cc2b18e2512c60b4ce998f2307c64387072159273e42c83011a2206e433e9491139e50dc3258ce908ae52748dd90289a23242c91441b9860206e488983011a222464328864d027e50dcaf7887929bd57beaed86cf2bbb157403752b9a5721d7aaaec84716e1344618081b9222633c418081b92bba40a400c81e32aba3442aeec3010372216491095dd264a57bc52355f183d654f2af7d3f32ac25574aed5423a64a310c63b8c8d190a30746038c7f28462f52aeed5dd08ae4ebcaf6c7a113015776a4891ed205129d63839010948f28f450d801b13e229f453a8a4714c6508e26b8707284533a677491ed21d20f343b48ce8abb71b4c15d86ce80bb520402e515da2ba05146788ee901014576043808922b957560f583328373242c44e88991e860fec91685611a061aec35a91430c7a06e2ae6c04b099a5412a4ccc77191a2e6c5ea95a529465262a7bc04f29ed4e6663b8b9b17aa07fc9cc4ab5956a2c045a4899cab872ab457c8b41133956e61128264a32711548c955ab8422099258bcb1717e12c7e5f18b1f17f5533e5f794cf180d5276a4e83ca959331dc5dc8c0717362b245ea5595907a20cc16c8314aa9b1e045d94f2b9e564fb445755238f6e1b3aa8dc84b173d541629285230abe16eaa72cbd917062f947098bbca8c70cfc7d79462916753944594ed596362d7a459ced5298e22caa7bd02929df1d041cb8ab0a4d701f4935430190ae0c02a64d61718e62e4c3908c14a97b108c8055423884640426c6d4811fea29ac5368dff148a36345ff942318e138c63bb88971c6140468088dd8a84731cc5c98edb8ef23b6a9e5c35706be2dfa9cac9b31d914db6450856524594d9e1ab833ea68b2f2c5e7877917a14c8622b83c493571a8c4d58eee9feb4d149f693451dde22fa7aacbff170a4d9c6004ddd8a6648b2673c2bd082932ee6738898939f38944e7865486030f0c65d8c3918420c04aaa95a91fe912de25b86ce99770f0c180945d2795280e7a88a828787280c18083c321dd2fa663795951535280e9df83c3860221a4002945d17d23d4c1f581e303d6280c39c8859122e214ca2983c32aae44540a387a91b161b3c41984b7010a200a1e1c1eb03c6103c9d387950786))) (q (q (ReplayFast.packedGroup 6 0x1d4e42e88530ea61ef608c864d01163a5c5554753811616f408c864d1d2e021c328885b10a6174486081650152112c58591c925ce37746ac80830daa1b3c0ee875482331f64ad9867b0d1e1a3442988c11c2a1f64ad9867b10a62304a3688cb0f7a1a34344885b0fde29f4185844123de046493687b7224e174208cc753293651dc324839b0926123408c82bd24961742460c7bd0fb256cc33d868f0d1a1a2442d8853098e230481292e31b4e543495984c10b6e4bbc3db86cd02ce0ccc98c4eab94fa4b5a460c7d910b6214c26387bd2b661a2433d939f0d1e1a3433288c1242e543495984c10b6e4c6441f948518ee30745ad89510e164bbc52c87b70d9a21c40b38eaaa5df1fbc45c8832a42f17442e494bb0c920314af748c1a8a61f623dec7d92b6619ec347868d10a623043de8e15a2663a723dec7d92b6619ec42988c128da10e4465868d0d1229f470a80ab07da158c93687bca26753f48694e158872214c18585d10b92485c32448c18fb256cc429937d10a61f6442d84c71181369e2e885c90c920314a914a7d8fde24141858eb69183230445c87d90cf61a347e688330f521edc09f91330d1a04fc0b68655293a38542a047d9aaa2214c344867b10b61f64aeb84c92bce129ca86926d0b9a29f43244ce7a49a52c253ed5eb273e4c6452e94c9107e369a52ec3952401104e24784130925286e2e880c52bb11f66aa8867b0d1e1a34344885b10a6575c26495e724da3fb425c84c12566477409f806f13e20784008828325de557c36883c50fb2339a4f8ca3d0036297453e8a1b13e2297c3bd8a66abd731f46418c890ef654a2af3c8532bae1a2433d8aaaabaf5544ae5c8b9255d5546aa8885326fa3b4445c958791322274abe90b19da642c2768c8fb1da15546429885b0d1219ec45c9551132a4df492acf430a1a4b9cac3450d8a1a4952aaed55d2b0f31f46418c6b0ef254a2aaec99525cd55469be953da1f22272a94cc1b188231f462f8c8314ce31d2410c8210435549638e8c128e271c4c63554fb990a1c4463654f7990a2e6c6f58c06a9bf193404580871d2e4302a48d5b326f9519eae3937ca8a756cc10d5423a1ce4db64209024958f2b1c0094ddd9ab222846ee936ca83f31f4635878119114fae38b8719170d4f264208bfca75b0e5c9ae53ab833e119a62ecc8518ba300a9cbd39723bd4e9e87995049c2b1a3434780128feb1a343fa8e14a72f06f40b485cca6df02ec2e7445389ae114a91ad235180d31765bb8bd118ba30fc5f59341abd6378282ccbef180e31845ea8b7b17724164621533f914e4d7297ec62716c538be6308e2f18854bce1cb92528de7300c3798c00a5130cfc6809288a577189c81652ab98ae2dc45e58be5152230e28f7ceb7107202ac2db85d10ab252ea847d08f18ed457600485c8a28755f444e8009232a1742899d4fb0ba11bce5ff8bfb0de62fda884c0af0209032e89380caa1df229c037462789ae3fbc0ff8626a1af2f7c5ee8bbd231a2d8a22fc45f17e943163f98774a14726cc9b3505f9a321d92814cd0323b940360438fb0a003301c2118bd49f634bf41e64fa5975e3db661c8bcb1e6a2dc27b5cc4517762f5c79a8b7c907720ec616428185021e6c3b74eb5a00231ba754cbfb1792465c5d6431d97fa0c7462b4e058f8a334a6d0c27d0795341e17287fe99c31f143bc8cd38ebe34644564c7b90aa096a5a5cc21184a2fd449b8bc2958f13a46624a47981a304460c8b37182d26264868f4292f7022c04495270c9920ee3e28c2a8ff34034631431d987231bc5e582df8cd225ec862425b90a6034212bc74b07422d2a127c9150e8e58220c1c04b07424c72068c857008f0c0443480d1030633840238e0512320e4c66990ee83070c040688183049e56743a295d70cf22b1a127c3010306246406886392a02093c7a983eb0726514c9308cd3092a0cbc54181b7019a0f2a127c30104b6060a126c9190c7254046e395ca844355745bd41838602034431c8221122a1d142da88590306093475486791b41060e18e867d03061af2126c24d0602034431c82210e8a245444392230b6a093c7d886790cfa475c3fc874504ae341c41d883d05be442467383c4849f24547d886790cfa093c3db813f21e205ac1e3424d860203441108745122a21642da824d1f6219f418ed17b1d6a115a126c30101a218e41108745122a221c91185b5049a3ec433c91d7063a1fe61d1811f21e10c763a282571a0e1f9441d42218602291c7d2885904421fe418e8989264a017602e884726bd2626485851d87ee227218eca4710b208843fc80d10602344418e8dd50a3a46ec3dd95f1056247ba28ec30101a2291c7d2885904421fe46888a2100ba4c9439f84170c7216bc25e851d099a262218ec73f063928869928a2093135204ab48a6b1bfe212461495370dd51fe618090ad0ff240a463d91bb0f7e01a4ac3898898f714dc8a1917b08ae0b743ba47f9a92240a43d089f3050e1da48a1845684433e9452382211ed60fdc889422190b23e94523830101a218e439f8d11264a417c3fc805d063a1f642d784bd0a4e01341108a208fb346ec3ec87ba863b1b4436781e303d612f488a4221a9021cfc18086391e0e0e64035806d0b5e12f48dc831d2bde1b3c28e82210c9a1ddc7b68665060622ac1738a6914da09a45178a4518f6) (ReplayFast.packedGroup 6 0x1934328853702723c84a5a4511ab5e1b42261c04504a61f8423bc28113010ce642e8338889f07ac7f84339889e216c129883f10360a440228853273e11dc42f8bd50a2230746428c610b3a31dc62184d70ffa130c89d89db087e347452b86e7067221c2227c83f1036214c22793189037094c022898122461fd422091788a23129c4ca44779c1e50344ca444f90b6094c14880451c8e19444fa864d082614dc09c8cd1116e52d2220c7a52a75104e860940d098257246fe4253808a214c346868f0cf6094cae084131c2a0114209885304a6570426487e1119619ec347868d10b6448c220900f14fa0c2c8f7949b1e41104e129867b0d1a216c42984131d3a113c64184c714f9113e42984131836216c63a86891882135c022867b18be094cae0939f0cca1c1c2ce931914e614445024413808a094cae088530cf6216c347868d0826131c75542538cf601144298253119651b48c7850c84a7214c344867b273e1994022885b089e56cc26384771836094c63a8c41180a2fb498c937d14e61e5486f8a0910be2e644dc95a288ef0114227885b10a6131cad9868908ee206c972883f0f2a437c63b8c4310be24ea40dc68f0d1a206a27fc853224d113e42986890cf64e7c42d868d09e61994022841318363a7462f8c751882320c89187f709ae1c1c2ce8df509fe129c55585d10b922b54a5d86490a6e02ec062808319a2532a209c85b10a61a2433d939f082611dca2f844f0e1619944ca84a7107e521483684c29037448c96b4511887e3c544ca447790a6104c98c444f907e3072209c04511724abc44c889d19a2059c0b68655052742242e8411982da369a065c8451749011642e8119008a232c42d844f08ee032c326865124f60a4c1488412852749ec45d864d0ca210e40a288c90526549c3f6874f00221744036828d1ff6411a065c119089e011446580cb08ef0464227864d008a232c723885b10a6421c4938ce70b5a0a4474b924f10361b3c9be444f90a6046402288cb1c8e46a4a36844f141a11da227c119008a113c23bc85b02320a4402288cb1c8e214ca36885f235249ec3268a850ca1113e4658e4710a651b48d4927b087223243f692212265011642e8045089e241c08c864d2b8e194442d885308ee131c93d85110827260c3f68519291256c486085b3104604e4221806f09220ff42094983920e193492788c91ad63a5a45dc6312169144693d89070872051409f8293117511de0228119089e241c065c64d2b8e194442d88530a22032c69493192182156c4c18e97249a15e419784770d751ff6382870b1831032e483864d0ca210e40a388c9130616143fe85c90ba22c2c16c8631078a0fac065444f8232011432685290ca204b4ae3885b10a6113c60d8c7d18ea32246208c051c5e320c481892719ce217c2d68bed17a63a5c1eb8419249e0edc3f789bf291226cc35c84f50c622de2717c7c30ef64ae42f7444f8232011432695c710b6214c83f8291089e4b0c7c089270b6616b474b88a71c5e01ba925cc65182630e490bc70b1a8141fe08c80452b8e216c673844f25863e0641f8c77183a301c621945116f61c2c67c8a572425339e32881450c9a240c49385b30b5a1504a93844b2a95249e481865126ca1aec318881c889f214c08c804505df571c98c404590ba0114429844f10b60464af582ef120a2834493864d0ca22654a86855b0b9a339c3244a0d90a6241493d843911921fb491542ef90b6214c22780452bd6131c1778a0d124d38be88e937c941b0464429864d0ca22654a6f950d0ab6422474b85190b9a02242bc924b0c91249e429804526310bbe227885310b60114af584c7191204643268651027e38bcada4045889e046442d88531c8e23dc32887bd180a217460d8c7519061c1c63e87c318be16745a88b09273e3104a9484d70bde1dfc3be9103145237fc4f18a19148613fc6d79189094e0bbc83f89950ba21a8c50690470cd603dc0224753861e0794133444f90ba216c429844f098e1d4c08c86510c9a3e04493890510be2a1696292172a1a3a5c4c18a850b9a11d4189847b0c9201440905217823219444298995082606248604413920a56cc32888c90fda522486085d10b9204e4823811d0825249e7c0885b10a6113c26387530232194432689272a1a422428c8e970ab602242bc85cd0c92485c925d11d14ba01bc18a813d106e1b348a5521790a6113c893d5b326313e0642d8853089e131c08c86510c9a04fc717892691772324af788ba9c5f42249f98d3b0f6e27c60f086d0924f214c22795b31555230637f870b182522ee3f68448889f21743a981190ca2193442d8853089e1ef445d88c12a1a156c2e68649263249349bc48c18232113c3de8e2e917710e4678813f028a549c4f880110a623e02227c7530232193442988bb124e23048938983282a217c2275127917638be4298aaa9183216c45d88530ea60464326865119e204fc0a2952713e20044298806f1556422493681e10da21ddc41f8e2e9177214c08c86510c9a216c45d82911182485ca8685cd0c92156c9cf885f1b4e04f49fa912703c6550a893cc9d1bbb53fc4228cae9b4f356403788a105721b42460d0892ab922ee08c8e470ea61944326813f028a1f6445d91c9078a48b42988e528fb30f0468488a08f7b23ec723475390ba1d4c42995b30f79)) (q (ReplayFast.packedGroup 6 0x11410d84bf0a8e0d1c25d84b103764df402288530f7a3fe487e951d19a200f4064885f06660cbc0ed83aa837f030402295c11ff243f490681bf132633422a3c347008a086c25f81bb10a64df445c903689931c645cb4247848e1942243c487175d0526037844102910d1e4298045043612fca00431b908a409210dc21b037601144298ccf13ea193432885370636547445386290b9241d42e8806f0bea02bc2a3868d2182020442d81df04fe217c7f883470dc21fd442084c88d1b06ec4298145088250122a3c0872246052218dc21b0635094e6568c9d176d086e2a3825303761a3445385d1297614dc037844f04351a3e3a192428d1b214c12993188cf753a473f8b5e8a8f094c347868d0376214c891941884a71a240dd804510a617242e885f50c6a094ca5d85370a8e229c6688ff88a8f57042a395d902da410a2a3c0af2b82217c97384c998be2fb46028bd318822a445bc4253917232ea0ddc04510a606ec4658143099246a4316864d0d6a16a474b8dcc82874abc0a141bb8376090e33d8853008a424ca3341bb808a214c12187e104a606ec25f84bb18d6151c97041bb90be214c129824303761f845f68bd31036214c022950716f2317c3de90750ba2301462092e9116d206e40d937c916f02bc548425390a6011412984bf04861f8425d937d0a8f54342a342538fc2090c0dd82531037229c42d82912bde1932129c85304a64df23fbcc7f190a3d9463b4253808a1f84a8381bb10a61ef483a85d125d202bc42d885f2bc6491c12947f5a5562ff23f0c04510a61f8425f93dd008a1f8425f92e68fc306ec18dc31b0089120639495da88270e6c7a4431bab064272121c1bb008a214c2098243097e216c45382ef10be193418d852918fa320c63a8c8917a61dec24095ee863706ec1218413008a12fc45382ef10b633c432686510ba2051418d806d07e61fd43f0959286371fec2ae831b0f93078c36a431baac244d2177cd592259090e20981bb10a6090c177937d008a12ec8dd885318be1ef4896951d1a76301415882bb236e2de442f87c9078a0d5442e8bd3015e105c6208af7005238cc4b242ef90a6090c20981bb26fa214c022950716f2317c3de83f7225a41d42e8885f0c9a3014b1382b118824ba40578bd306c200a41e28965082e38ca121c41303760bbc3fb87b5008a12ec8dd93f31a7611dc13e81df078a0afc8de843904860c6a3fbc413008a0bbc25d91bb0376214c3de912d2a3a34ec15d885f0f92327c42e885b015e2bdc129cc9904a51fd6225919a85df0bbc97242438486536223bcb0b23090bbe42981bb0826216c64c80452a0e1ef483a85d110be491c97482ee882706ec0228477097e104a3f0c08b008a12fc66395db03c209f43a1834688ef214ca0044138ca233c409f91608377104c3fb81bb08ee011425f88a710a631f464185d10fea52ec644885b0a52217caf7877b18ea2f4c240c7431eca2e645188dff278511de3fb81bb0826214c02284bf0d1a1744a5d8477002e1504240940a88ef011434695cb08ed06ee42986890fee310462f8e9d008a104c25f868f0cca112c3f092e92a0e229c5bc81bb0ba202bc42f8bd3116e00a460283eb10360f12014c1a106c200a245bc94112c91fde0228413097e1a243328d550ba2328c31a87e1114e1fd43fb94bb10be57bc37d874302f6293c4038821907e310c5bd8f4f17a91fde20987e10fea1a3c0228d550c6a12fc45381bb0d1a1fdc21c83eb078a4b5c40dc2d3117212423fbc4130fc2216c3448ca30fea01146aa8635097e1744057885f107e491c6218c7716f6301cacd8cb51b36484a3fac045097e578a3f0c8530fc24c6223bc4bf0ba2355431a90470caa458423b80691baa150449786d500321d0c0f647e1ab96104a240c7b10901151e7fc87c90f7114460cc8f8e88271444429841326f91446429851127b900960128d150a8d050eabe8899113a050c15e87b88f933fe487e92088a23086c20992e68987138c25244879796520c7b644819da23afc450447780d612ec8b0444d890212148ef4413917255f2177c0af04a721c452c8d991082563a0a1c4bb0aba1f2432a404590b6094c226829105de011442984130286214c23b825328cd11de42982ef089a216c1298291008a104c23b814393ea193432885370272050c037910f13e2293223bc85305de31ac129885d281a26548384413808a333c022847710b621742798ad910b6094c2268291008a214c17790250fee3c9c2098c890ca2430445b93c688ef216c42982ef18d611341298291008a104c970444d85de0114429912306731fd4226902485df094c022885b05de232c24387e11192333c23b829126d6493c4fa8651281a3a7c19c448784a60bbc4658e47008a214c8d490870ca2333c32684870a6e23242dc87f70d764b7ca4443398f2a37e428842ef808a094c19c89f50ca2216c26182ef10420a4440d8821008a094c326853713ea333c32890c111861fdc45b48c3808a333c12989f52b8e214c87248b79bf2443c366813d2295208602282530c9a14dc4c091ed0f42230a40dd4bf02861e844f8808085df214c12982ef0671130e19c82532b8e086a207cc1d1a72310a19cc253008a216c42983390fc2131c261881b10421e5420790631e4e1b443b78cbf0ca237e4077482186722084022481b93ea) (q (ReplayFast.packedGroup 6 0x2cfc5bc8a0d1a6e0cfc0708851176e29cc2ef89d9183629f45cc8deb228a44aa53ec3951b6d29ce5bc8b51161228f45cc82f702b2204c2b5803c947b1cac52e4a0d980a2f4c1aa8cad06be2edc5cc8a018e5648020ddd5bb23f1044e4df866500524bdcadd89250cee19e433e8a01192e29ac53689b314a62914995884317ea2f0c6108ea117ba0d8cb1488710c0a302c39491db0e521f1477e8deb05d2044c0f481ba940300a497c49ed92ce26fc0149331289d26fe01492af124a1aa4947929709824acc936813f1b4d259e9e8896726fa269601492972b0e1aa44924967a61a259c9be89a52afa54f444e85c90ba248b43188d03209d269633e86790cee1994014928f0d523fb495985cd23ba4da4a7889a50e2645dc53589b314a64c244df8c6b17fa304c1b1860510e126fe420884f180a2edc59f92c316f1269625884bb245a1fec45082b105760f149dd947092cf4df401489252afa5002014c8530051249e1b08b789183210463447fd8f362c1c41a47f5908650e23f0c01327c11f5639590de8dc305cc0a890488d1b1e143c3894a8b1b004c0078011147910865c2837d16c900f617b81fb209211aa014c03d2646163401442f5a0422eda014c85d10a61b84429803d084200a42869299007a0bd442d868c8f97133437d86f885eb0bd401e8c7b0052232c8d5850c8053214c014461397fe30548c48b928b97184c5b4860d16dd151e0d082e908d50b0658f8c5880532174160803d0052216c0024029807a00a499143398f96172a014c029058200f43fe80b525ed0b0601482c10a8e0ce2370c03d2645151e01488430582151c01e92211e8a3a82014c03d00524c8a36fc1c7044919765e8835d176900a601e802908434b3c9e842f591f63d0a0a6c1591c6901de87e96128053217c42d803d00ee00140149227190500a642d803d00ee00145e98c050582151c915802906aa32b41b0835f176e2de45cc83f727ca02e419681db199900a62a382c110b601dc01e8005100a48ac2b38c4118ea2f4c6028c7d18be2d445848abd192605344b389b11402288c520847727862e644df8bb707ee00a41fb87c31c321f5477893d505ea2ccc0a780a1261e4b647a8957885eb1f0c17a87d51f1e3304406877d19bd05362b38805007a001463a8c051882317c6498a2f137e2edc1fb86df140a28244b68cf912b224fc50a93c317320534014cc9903d23a9c19680af072a00a45bc414d875e301401e8c2f18be2c2455e8889029a1f54335819b0842197450646df976e0fdc402803d18ea301462f8477029a1c2464c8b9903d23a9c19680af072a2de406680dd005235f42f18965082e1b7c4d2414d8f860ebc6028b51161205344da8a4519f20bd466d87d527aa257403c89ed1336438c6da414d976e0fdc3e1803d185e4f34914814d19da0cf45bc81ff173213fe0f483950659053620b8e31225901de03b8843007a23046164077807a4cac42d803d192613fc3fa8843100a2a745988ae9184a30a45ee8bf51786329c3e187e100ee199c0a644ff807a13fc3fa42f585ea1dfc40744ff900a216c01e86e109fe0fdc42d803d19261ff4652887114ae296467c8d991086249a506c54f08d60bd4543492787ee30946148bf51786336ca9b81e9124d27d609f8d58937f00f49d94993806e00cc2f18aec9307204c40886fb0e421ddc3678c1b097a3fe2179c77f05e6203a4adc71d0e3e2e1a493cea7065a02bc1ca802916d1132647b8c83099231a247bcd57216e2e62461c713190631a438b8c188e2723dc3898c1a8583214c1608e9b10ba230a47bc7112a49230e160803d0fe90b0601e82c126451ef61b18bfc89bb344c0f3806e88ef19ac8ad444b86c632a2160c2c10baa216c01e844b10860012225c2c10a8e11dc22591f888ef210c160c03d185e0b045fa92cf19210b062a382c111ee391a160c03d08ee216c2a38291184a0b043338c2f09ba1ef401e8e0f1dc91ef601e8c2d185e329c5ee8c2915d22cc454e85d5192630ac3e187bd0fc30d8c4388a57149e33e466a93d52095137601e8f4088ef00f4617854725ee112e1fb8476858300f461784dd0896216c01e8c29185e175464982c108b61f8442f89268fc300f4460444b807a30bc22584dd91862fd2225c85b007a30a42ea8c93185e151c225895b194e30b48918c2b0f8639c426d84dd08b64f4497b87e107ee21c442f8ca492b71fbc47b88c8928346947478cdf07a6119249dc3d319bd249e6108ca7029a2f7203dc79d00f637f20a6cbf516622a745e1814d06c621c45278cd5100e0cf419f820101be038459985de918700f46b28c9091834a6497b48b998b21c2c60848b79182305438b8c6490372d744a18b808d133e4c5fe454790a6216c344803d0a8e00143fe88b924524c8a3fec03d27a11fd64218c208dc3210c65345478dc2151c01e9323117256ea3f0cb31153a324c52b8a4f19f2201c66d85e119fe1ef642f8bc28dc300f4648468da5ee00122a3c03d289a13fe01e92f6898f54fc6164347913a42c444c42438ffa305438e8c72843731646128c11289630da0dfc491022e12320ddc21300960982022c72f098d00f6022803d097e06fa01ec1bb114e00f402281bf0f6e4af20dfc853292200f20ddc4ff007b090c0dd804510a6086c25f84bb068e151c01e937d002a256c0df403d90a6) (ReplayFast.packedGroup 6 0x2ae4102811395864f5a01ec665005200f408981bb18fa322c5e98c8919061f146f38d6f14d6317c6ff8143185e056c37d81a31926183c305868b0d0e2de460d902510c231d49e18b99060e0baa0d1c15b185e00a46458c830cca31f46f38a6b1bfe25b46b78bd303460b7a175c62b00960e6ca828265099a07d437542df8df630bc6418c1b0e422e644288595176d056e61780291916320c3328c7d1bce29ac6ff8d6f18be2f4c0ad85f51926183c305868716f2306c43080f118ea4f0c6ec95cd1731056e0148c8b1906199463e8de714da29145358dff12da35bc3e28bd302b6306c0d1c851176e10040d18c7527860a945cc41a397a61994014872910c23d6462092d10bbe46342668b790df20e4453e91b90439056e62f8c830b3a20343bb88a1080247e20a1c0291916320c3328c7d1bce29ac4b68c891ade317c22d85c108e617d416f852b0df617d40148c8b1906199463e8de714de28645368a4514d228bc53589b318be1f145a88abd18361c1c2ce8c750d3e1a8c0ad8143102221847ac8c410c924b4407b834509a6068c17582c312fa337c2a48762868b05c421880e10d2a0d142c381f50df1134e60d8b090cca00a4620864901ee2adc2b384d30d2a15dc294904c85bf17d42e080291916379c5378a1914da2914535896d0f8a2d4455e82df0b3a306c295c61f0c6a176c6204473805217242e6929725664c540b28d5885bf1ab434f41bb8376350c0dd803d0226321416f92ea8377044c01e866508e619dc0dd8d6f264506ee01485a3191a31fc6f38a6b12da06ea239c473022600f442192f70a561bec38f8b890b2b0e3c900452b88e600a401e8113108630cc3328c2b1bce29bc50c8a6d148a29ac529883b16622a7461292f70f16302c295887119261a2c34388611d4203c4614893903ea54dc1838d528a572f0c1aa83671b6e2e22239c1130cca00a42398c8d18fe2f546308de714d629b45378a53148a286498c852b0e0a1c7c38e8c771736307425f8e508a5700a464687c515822d542e0878b183a12fca838b7b0c321f2a239c113007a1994295884505be2ecc5cf84731bce1c744368a6b174a25b46aa861f0c6a2ea44ff8b5e88e71704332802905be2ecc5448b1d173e2eb480a8de714d629b45378a53148a28643c5859508e62e923c5c6150b3a385c356c80d0d46056c0a1459586ba0da4597903916bd14ae089803d005221145dd82df8802578c4508fed256635643668333027e52ea0a1c77d0efe24ca089c03d022632240a182058b464f420a1cc7d0052322c3328bd308b6317c102814327a1081664187c518d6379c5348a2f1a1a471c5368a4514d637fc3bc8c9918ea3bf43c5880d040a2a4c9e1829703aa165424e852a828731ac63e80291916320c3328de714d625b45e982df02861c4a2edc9ff16f10b7e62f87c51bce29b45228a6b12da1de45e9880d0b3a306c0a1c84f176e54745bc886118820b7c4ff4113a6fa176c0a193d1118232643328029022621046338bcb1bce29ac4b68a530d5a4b9c94f8b1316e21f2e1b488708d5b31945e581f127c5176e01e89131a664b9a2d1c9130b45050e9e888c10cca00a40a187130e2231bc6338bcb1bce29ac4b6886103e3325461c92e713fe07c226dcbcb06d251e40f8d51d16e1050ea788665007a044c0f8814306d24b9c420943c828707c401492e710824a7c75a8b13028507c60f882f590822f2a0f8c02903e20da442092e71d6a315c5b8840120de54744508be518261ddc85242df8bea2bdc49e8af283e300a44208eb5192a050e73291c4822700a49b4403d8cca00a401e80f10286044c63e8c8b17a632246418c751fea29ac4b68dff27862e6416f8707183607c433b867921263104617918d16f218ec02591d70d5a48a4add82f485bf00a43328c8b1fea29ac6ff89b318fa31d4602913f17a62d4455e80f1202207c433b8a811882424c90784db24fa2edc9988c9b17d907c60148925255e56eca2641138286044c0a18029007a0b7c6468c7f17aa301c63b952f08460d8c3828a6b20222a8c4d985f5264647dc2ed8c430cee31846aa81f085bf0b7c382871d182a1f2c84993388f9700a449292af26710b7e33282df0cee210c3e594811fea29ac53689b31bfe291485589bf153a2fd45e18c291842108c1b193d5241e4b623e5c02918f2311461993fb1656424c60f42df8052249495789d8828700f49be80292a2a4f440148925134a55f40a1889d2a7a48b42e485d11a06195492a8623208d00f64b3803d1906044e64289bf1a8500f63328029007a32346448bd5180e45dc535896d14a6044c33b8843186206ee98c92c31041044e1b18029191a108c63f87c5201607d44308c6106c632347ac8c43052a4b4416f87cb10e100f64b38665005226fc4f6811314e62c245a88c2f18fa322c5e9913f180a1f1464b8a6b14d229b453889b312da28bc522893f0376249434c8677188246345bc8a0d20160cfc0708851176e28f45cc82f702b2260c01e880b0ad21d7a539c1130df600a44df86650e3e1c7453986770cf219f4421886d18662fd45e18c211c922da47508b891816084c0258845174e07a41ca826294e700a44df892513b356ec97b4113805226fc3328113185e31f46458bd3227e30145f687c5192e29ac5368a71136625b4522893f0376249434c86771882))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ea0c6c0e50c6a18fc28f8b4e81d3039431f8635264500ee01d839b018606c478240e580760e6c0258127143a121420980c7017206ac0728257060e082c19a80e9031a03a4183803b082606ac025839b024e031c39b8a3d0426004c5a9418d831a475c29195050abe1d4c03740e98076012c1cd8127018e03a401d841300960e6c09380b9018e039418381ab041600fc27180130766585488943358be61384a84430784ae00ec92b8307090a012c39b84e70a4a169403781e5061a2d3a183c08b0076104c0d5839b00960c1c3a588590956113424493632b710c1e072803b00960e6c09380c72645095e01d804b0736049c063825701d23e52148c33518a5095e01d84130356012c1cd8127017228740df820b08c6012c1cd803b082606ac1058a1d037e121412b82908417076c10580108523012c1cd803b024e02e4063886110ca0a443a580eb13810a46b0a8b5284af06fc00c80130766218442e88570d2603c461392a52ae9039601d84130356012c1cd81270172031c2428a1d0802029c36d80e504ae139403781e5261d095e27084df037f1a44014869481cb039401d804b0736049c05c80c7090a029c36d84130356137c0098307037e01fc73a825727a106fe01d841300960e6c09380b9018e121405386db0356137c0098307080206fc48682910a3f07a49e8429180960e6c01d81270172031c24280a70db6104c0d584df00260c1c20081bf121a22145a740e580960e6c01d81270172031c24280a70db6100450e84e500de0794867830d169e1cdc1488b4f0e861d2c0728f4089cb12bc291851f0e921694aa388a0890b0e6c061834f83623cca0c6c74b0e864c0a01dd51d007504460728c2281d700a4078403b807603a63a5888481cb210c62840a783b61004987403b81ca04441cd804b0076022407580e90356585490280a700322d5a053c111073600ec0d58f330186481407580e501d2012cb0a808923ae309c0f2832b00de1584997403b890a0394088839b0096031c05c80c3021600ec053818d0a46137c2708dc901ea0c1cad5403b8032076c8dc8963002200ec2728b52831b029c257924d00de0c341a740e582220e6c0258737042603946e484e70b0202e4431886101e9039639b839b0096388c08880e5031a06ac0408f3309c6030c29285230abe4934329806e8427084c1838264866b211c62441118736044431a863f0bb60cd420093228bb707a431f863527a10d3e2ed826509160d3c11245db8116021c183826500fe122a2c0c39b00963ccc29285230362157c926929d00dd00ee01d80f50a57076c1068262890b0e6c900852b07360cbc24289fb240212ac9be452b9cc248149e84009914e0324035800921fa220c19744fda8ca419427e851387263e2227ec85909f20144095c0c9073218dc90a812a89f3215442b953489a7136c367808b05b2134c41944db8d9e3cec41e84d38a263f321e1c401121a226a177c90b11310bae3a596068093321c60488f30d320124645892525f248a44448cbb0285012634c85d501ee0f0c8328c6f109e01245dd415d97ae2fc45dd85d507a2106442882eb1866232c74c404997ae30245be83610342037434c85d516b22c4456293ff190e516c17784d317e213d45488943136226dc4d980af0cce19ac4358d9912a228644e681070bc64374848846712ae33045ce83cf02ba25141cb894100920cd481384fd09f2073c0f486c518dd134e9ff8c8716fa06841fb8c7b2afa228426984d9072e220c5ce85cd212202bc4e689690205136619791bd01920aec03744d398f60fdc45093ff0baa15742b187a30c9a1724332863310aa2c9a177d3ff082e401c8e48d7d07ee31ec09f814705de450c3ec88a10c9a33441588f590f72280c2b1832d11061722239cc7b18a90d1644e88191141081e1038987131624b403c866709b2177a175cbbb1ed62df44d989cd1e950b7e12d8be0840b00a45f041f190962eaa0ddc16d1ab1068e2e38165208e3344aad415b82b629ac97c9481199251220add3391bfe210c9e18b888287050c9be4025804a1fda0a1c8c1007a056c0a182f482b71934723865102b6168c6968529005217d42e485cd1d2e42242ad950d1a7616049c882bb0eee0fb420b8479237a411c9b48e0518b6180461e88610be603c408685248287050c4208c668287050c01e8e470ca219340ad85a31082068c64c871310c24c446f38a6b12da07c20d1c64d1082168c32881a303764c4426d861f20ea21842e6855b09625434632816501524e44037950915460aec20b955e83771f142d1864d0a5242242e488412622304c311909d16e210041b48e6311421ddc6bc41a38f8a17046f38a6b14da29bc5298a451432210443890ab155a315c26d878b1825056e0148925037642242e486310c3a491c0ad8c1916ee321c6018bd118d230fc38b8e63149e335459f415ba112172431892470bea14a4014871310e22944517815b17ae2f3c9a2935682b742242e485f50c62491c4388a4f19aa1874294802902b6320445f81a2837700a43168dcd0b9a3a5c2ad950d02ca0224045922d0fb24c820d1d0890b9218c4ae8415b82b6293c6a68a51145e050c3e288ad238e108c5fe415b90821ef4438414380524a1a01ec029007a4a040a18c8b1906236c46e8c5f180a35bc1024143805200f494088cb24ea) (ReplayFast.packedGroup 6 0x135c42c91a10bfa026c23f9279084607fc6ba8fef138e28ac4dc9197206232e42608f068477215404e885724de21648d0823b25752c7e42b926f10b2468458f8a07047640b43138855013908ee57f80130022003c5a78a5f121208ea5a7c74708fe49e457f85fd013621648d0886b21a624543178887072e474258fc6c115fe17f442c80130022003c01c863710ae2c7c484891516b62d3c5a9c3a1272d2d3e007801100262bfc42b8859007245b48e84b1f801e00440098aff0c6e215c360885900723a8c8b68e3e8bfb11fc0098011001e17f481886db16b62c7c39c92cc963f2d3c58f9218969f004c008800f0bfa40c41c98917110e1b6c5ad863328352c7e03e80130022003c01c86930bfa40c442b926f0726245c4438855013a49e481688592342045c38784d71b8628a44a889c101a218dc3178a072406434a349c7471ac517f665e943a84774f3c59d41838c721a4a08bc5fd10b217f408b818310a649e208bcb53140e045c3f0800f0022004c2fe885724de00e4ace89cf243217fc8694183801e004400985f50bfa2c7c42b926f16a6281c08b87e1007e00e45a783992062060c86985ff24321d1429184bf2529060e2fe8b4f16a6281c1cc90310742003c0088013022e1f840c1891510aa08ec425918f14bd2d3e5a98a07022e1f842fe8b1f030617d40098011001e00e46e488550252049c0638b4f02d2297c0de890f049e463c11d4b53822e1f840078011002617d42fe885724de00fc01c86070c06486434990d2969f2c7c2fa80130022003c01c8dc9024e031c8e84117822e48642fe80130022003c01c885910aa214c42b91a1013a49e493784d70bfe181c8698a07139e026c46e84231cf1045e4028117169d11fe0148b3a822f2c7c2fe85f50022004c007803f0072419443d885310ae21dca82844922ba173423f8697022e1ae25a7c5fd163e17d48328b4f01361124486915d16752d3e0098011001e17f458f906513d6215404e880508b62d4c816885910a62d3c8d04b538026004400780390e9649aa5a7d4b724f12c9e4d989cd08d52c7e2fe8aff90aa293612d8b3a8d271d1487a41b3818a06cc09145fda04a004400780130bfa20fc42088451086297c873903114ee2b6490c861b253e281a2fed0250022003c009926f15fe17ec3048a77140e4b0c72941838bea0044009800f007e00e437d8a4d013a060c81286ff0e161c145934183949a027437d85f50022004c007803f00723724349801b0dfa1c1c38490e7243227542918859097e53bc53b8183140e17f442b926e8d27215c58f92190bea0044009800f007e00e437d869316a6293404e89eb0e06275442c80270a4a16d4869926f0956180c5034693963e48642fa80110026003c01f86fb007214942da90d30a4629346e484bf10a6096c53b86930bee17cc9374b1f949a02740098011001e1c3c4ea885724de17fc30390d3049e281a526c0110026003c58f885514992c7e0078011002600fc2fa86fb10c249bc01c943f163e17ec291801b14ee1c4425f90e6964f1f8487392190a46149425f85b514ee18348694b1f8022004c007803f007250fc57f85b50e5e1492583cdc71232411c1c9888695b3424c20980850102020c56c806b00da1ec405390830e7e2b5256cc0850102020c25f803f007216eca4685210c661ca456ac0eb16752ade6a785b09557260459d4a93801e004c00888d511b223343f0809b197a297a543d223138d0c6e00780110026108c531885906352a1602c886524dd20c6812809b06c600a493c842321a6237c95789250f4e22841e784670342281c94f8e52895718dc02584ab07424e5c044808723ae20c474186df8dbe099a405cc430e5a202a540c6311ab529ce6ca80c9222128f64218ca70f4e3c6a50ed2610915283647a8c548a4f07a4366804d0a4d280e06491a693f710043d38911113527b66e381b72a91206e4fd881b13da17f45c48c291fce30b24f6cb7313da2d724fdcb8b18763f9c61f481b9c92206c5b989ed9fce2dda4ecd1d71f2a1ad24dfcb3900522d624d2c66917ae00a45e3498b8896261e30a887092fb3f0c53749678f8e1c1c49d49458ac6100a4a1d26d285525060c78128927747a46a049338c5e1732496c0290d2922561ea893a9017202c5bd4885908e17845b880dd1795220e5fd8bc916de13d45f1480b980e2f546469353101521b65ef886baac624da405d56312011fde4a18bc68f973b2c5b647bd87960f140c4917a8f17105c1e28763a00e4b74a6346eb9f062f52356cf6919191a566248c530f023132348c5b32b2919ae62988491845199e62188d317ed194e04583148c570f5c44a4137826e509a307d0e9191e0f1a2f1c6790b521ad20bfc16b02fe06f22edc9010846428c5354581a45a0f1a272c4e51791147e76b94c7115913965cf8b61177e25c45de44e1975a2fec5e4842326cd137e45684d597f2108c5e344afa97201ba244c63726dd121612d8c5488c725b48ab444d83d601ba209c7a725790ece26884d519850cd69cf929f1e110c3633f9256860f43f412bc4bb0ba5082e6f58a651dad06ae75a94e6831b2fc45ef8bbd17c62e847968b6281d3063c0df40e589c612cc29040a780de356476f403b81ca18d431f888501d200ec07286350c7e0634186806f035602e405386db095e32c49e841ab8736)) (q (ReplayFast.packedGroup 6 0x293c6a686d9007e00e45518a850fc2434c4ea926f138203c40a484d70365052636c847f003a003c0088013204a0a2c81685fd01360de4386811724f223644388a4f1a9a2a8c3ff8a63150a270407890d30fc200fc01c8149036748641c5911a829311fc93c801d204a0a2c81685fd01360de4386811711b221c45278d4d115a1f746c780130022003c017899f115e2a8c3ff8a63150a27549378673093616344e090d30cca295c21f80391b9212b4503884314ee194496186310c9a40c40d985371096052452f49d58026003c00887ff10ca298a256c04309591ffe00e9025051640b42fe809b06f21c3408b847f24f223644388a4f19aa07fc69b454786ce3eda1c5c62d21e90c6e3ce906086330adc18c428b969e0e2c2fe809b1b92004c008807d001e1ffc531828b082e0d4c1c0831b20610a2e008800f00260a2c00d87ff14c6151c5278d4d003a40942fe809b11b245bc2c68863013a1f1c4ea8e4f0cca271c4e08f4d114a1154431809d0f8e275433291d911421e944c0428b8a8e293c6a6828b21a617f404d80130022003c54389eb0f822b52543c41d150d27ae14590d30a8e296c49f8a4f1a9a007481285fd0136236445289eb013a126c2c68797146e40c41b78a9e8fff151c52d893f149e353414590d3003a40942fe809b11b222941b184230ffe027424d858d15561f843cb8ad50f822a7e59d890f01e2228c41a83cf153d2b5600e9025013623640098011001e393c5434aab8136108c00e902506c6045c55147ff8bfa229419b84570136108c2a38a4f1a9a27ac3ff872b003a508a526c7a32b7d1ffe00e90250136236445280110026003c01f807d0df21f043ff8e4f13aa271c3328f1f130227024f5c547149e353400e90250bfa026c46c80110026003c01f807d0e621be43e088ac8a8f007481285fd01362364452811700260044007883f14be27ac1b188710a8e210442286fb21ce40c40f48dfd100641743ff49eb8022004c007801d204a17f441f8a5f0516434c452803914c627ac8c9886324462b5493545478022004c007801d204a045c41f8a5f007e01f4555428b803a40942fe809b11b2045c0088013001e00fc03e85470f820a2c41f8a5f149a0d8c555c84310e2210453b86fb21ce1be456c809d0e164862145ca4f1a9a007481288a50bfa026c46c828b20b60e2c34c80130022003c48088af14c6105c432886324de06fc04e85b10b1a3c7c555428b8bfa151c1c58a4f1a9a1f0400e90250136236445280130022003c01c807d0cd222a493789c1150a218407891a108ae027477d87c70b1a1f843cb876d0ede14dc846828b01de0aac1304547803a409496b85fd10620074812809b11b2045c0098011001e00e403e89d514d629c4529893f149a0d8c211884310e221044228a770df6439c81881e91c3609842a38a06949b007481285fd114a004c008800f14c627ac8c9884121ce211481883f72c2527ae00e90250702394a4eac01d204a026c46c88aa90630074812809b11b222940098011001e1994334926f1382219443091a108ae027411d8a5f1062393c77d89c71e9a1632418c01d204a1a640098011001e29c449f8843108229dc41890e68db7334445045fd803a40940098011001e20fc52f86db1ca5112618987491dc50e2e5ad823b803a20fc812401d80260044007823b0036007442a847f24f2236c46e88cf21a6026c52f89c10b46096a00ec855002600440078b5313d600748698aff14be242c224903110b2468423f92790716026c11d801b007202742fe87c71c2627541cb926b149a24f45ae4b53803a434c0088013001e2bfc52f84490f0640c257fc47f24f20e2c04d88592342108c008800f002608ec00d888916a640b41af8afe96a71124818838b0476004c008800f00720e5c93587411b55112600e90d30892242ca1d44498022003c0098b5308920e2c04d902d06d611fc93c838b0136108c8168011001e004c11d801b15ff21540ba809c94f307fc8054449863e11fc93c801d21a6004400780130476006c01c8dc910b2468442a809d0bfa1f1c53c8a070742582498e8741089245744e04a7988fe49e41c5809b0846215c93793951e690e2e23f8aff003a434c48c885724de004400780130476006c93c8b871b8e221c5038355073a0e2c1c9902d234240c406e8855013a189c0ff9219068226d467c885114f229dc84990e6970f215c00e90d31232004400780130072216442a89cf16bb00748698011001e004c52689c12286250c6d54aff90aa17f600e90d30c5e293200ec47f0022003c009823b003649e442a809d0f8e003c0088013047617f490c8855013a006c00e86fd15fe439a00ec85724de49e433488ab14d637fc00e4b578882260200ec85724de4f543348011001e004c08b899f003a22ac80c8a6b12da17843728cff16a721645314aff8d3208ec0088013001e00fc01c873f2a0a18cc52645fd90ae49bc008800f002608ec00d8855013a1c1c23f92790f8e487a11dc8570022004c007803f007208ec90c81830e8a17f442c81bf15fe18cc429852308ae12ec4e08ddb001e19442e681651a5205248f69410969f11fc93c4b1f8e8a2154255423b8bfa21640098011001e00e457f88570476281c31b8b1f13aa093c5a94b1f95fe08ec5038637001e0044009885724de2c7c8738855013a) (ReplayFast.packedGroup 6 0x4dc48788a3080243f4342cd8b2b2904de0cc886927a24bdc3928f1b0f4e1b440f183ad17121b3c88e8c250d0a2fd41bc885b10c2218c6198c2119262d2c5e1866914d626cc4b68a5323ee34dc2ef898b01a607d42668c0b0df212cc05386a5026e02024c5c8f10e46262a342c19910d24f4497b89fb1e351a0e341868497272d746194199985e21540cc4ad5966e299470f419995aa30ba058c371020e04140cc80b0970f162c0df4b5d8052308a5add56311592d4e226832c969f0e649284b3b8f2a3ee218bc48f092a0b5c18b40d190aa034257fc73f014d1a16342800e95ab096c61141198d821d6456a86cf0982212c64685cd0232410a56cc6cf0da2130425c81e703ba01bc04080bf0b992b5699390ec95571b3c36895f715962a7e8aa85850edd028e0838109014602da549c7e30fca003a543cf75209929de3b785850ee51dd63b787750aba14fa531c4452301049e31b8399018e049a22ac8050d323024a2d918885d70224045845482bb38942ad8da7211101263a582eb1776298c53b8c3310ae216431995bd1212243454388550092012c9cb8089274e1722024ca77186618cc3a5885505d62eecade890d1812242442c8857188a298c6318b7d0c063154024815c950f0bac0dc4a778b825164175c74b072e29dc443863318660bacb0f4a7790ae242c4848a771866215442c863320ca31e400e8a859b0e43f253bc5c108e5298e48586392b79297e7d98c1c949b0f2c1e2818908ad281e479859d002527ae31792690b9a356c4eac0bf0101271e63c8c0917ae2e745538bf093830a241e5499f923653b2347c4bf0d1d265e8ac8c4116f2181c60d495d92ba2de445985f51aaa306c43090c292bb22cc2fa8d5510c2456247ac6d10d9e07ac260806e916721846dc45cb8b96529a440c2bb03dd0f6660d85f90c160f646204831841e07323ffc43707891fce3f887eb8fe6003a3f4c437001d1cd642a82130e6a1cac9e8473590aa084c2ca93d089d731243888c4e84270e3c04285630aba158431487e908020cb488581db0102130c25285c9009e13a427587350426003c3f5885513291fae48981af1ce6123a39ac38f0802442c39a913d0c91020e3e28c828103020404147e990aa02142b18e5126f912be4208c48810b0e3c7c4924d095d020e0428083001d1f862b185d08e2b01ac87e89968de704e432a46ed87de10dc24846df8e8e18dc42c804f0dbe0992352c7eb0fd2003a344c6bb0d7216d4323461797ce2ffc5e684f516e517f638a8b9a8b7700a4627458d8052314226cc0c900dd11fe6a78e3a877f429c86c43ad8f4e082210ec1c704390e2e7e38cfb0a8d0a2e019803506822b6a11dc743125d06ce12d8bc6822f0e4c48c888680fb213c624402fab2e30b200ec8530012173401780891a520072017c6d90b9a0324017806d221a16ec03e832d29720aec026889b10e6475a03ec6d90b9a0324017806d0b76018c43d91d6803b1734064802f01824434004801b003a4d8c02681df065a0e4ca2d86d9113a228488c88810eee1e947cc935f011e3634781807c811f1bb4643407d8db222cca408a6b14da53944d98a452bbe1bf4406402f80de03c4450401b89621722004c51d11ea242c00d807d005e002442c8c7b10ae30d46238c5518462f1c7ab8b6c805f00bc89687b30f3a0fdc03e851d00360334aab8877011d00be1fb802f0a3903c62b185c8813b334404dc0c90b9901f628e912d07ee21dc26c8563007f21d42e440398b9217342b187fa805f21dc197401b87ee22741fb8399065e030c8858c7b0172006c19681c9055a243447a8859005e021c1468cd1003a01bc04489090a6a35743b6402f8296527422b83c6803b021404180810039006e1fb801a801324340048bf8803748cc8e4400987ee24344858909005e232c896877700120e5c42b84d90f46158c42a85c90c661bca004c90d12162fec47a8c09121200bc896877711961a2442b8bf70cd2006c004863319a22154379401ba25a243447a8c0911960fdc2e685c90192158c42a8cd109b23d5400d402f98f62fe200dc385177d004e0d086170d49003e5a7801d204a2a4c00e902525ae003c2fe809a801f229400d809d0022004c007845b005e00fc873879d00721f04431876f08ae270403d8a4d211a03ba01cc03f21ce00bc00e9025051640b41bc8039149e35340098011001e393c4e389c1230e01ec0f683f9208500fe00e936c805f003c03e80110026006c04e801d204a0a2c81683790072293c6a6803f0b1a00bc3e087c50df21f843928e9280730a2c816801d204a045c0098011001e210471d90e72432210c56c8a76805f22b4211886314c5006e145902d003a409408b80130022003c4cf802f0e1a11fc93c85fd01360de446c887114ae291467c87ff14c603c4213842510ca49bc01c81b3106219c4869895d13ee08ec52f8a87003626f484d85511a82167a0d9c039003a4094145902d0bfa026c1bc870d022e11fc93c88d91cd621c201ccb3b00fa004c00780110ffe298c07884171b9217f404d847f24f210744e387d10b1a1f043e387e105023b7414583bf10ca0d4c00e8039259601ac9a791ed211a3ed430786510caa0eb40b581bf0ed24fdc09141498eee2282078c013001e00443ff8a63003a4094145902d0bfa026c1bc870d022e11fc93c88d910e2))) (q (q (ReplayFast.packedGroup 6 0x40dc20483cf11961e7405a80e7024a2f4c29a8b9903d20e542b9903f18ea1fdea1b87c70ee628f413494c08a6b0f3c17b912b15ba27241348d4d19ca1f04727412581a200bc421812504d7218c63a4125805e210c42880d1176e4f4499183f7016a1914645903711962a2c60280e718362fb420e8e7909ae408a073c3f717da107487e8409080e0f3c3ce863b014e12f42d78a7d0e5240fc2b28b9918ea078c192832b0a6a0bdc7d487c701022f4c51e80e714e2049449f819508d1086e485903681a300bc10d884d01a21fdc6374135876e0ed480d813512ea25dc003826b12610346017821b109a312445280d0903725f483347f780523122335cba9175619a40148bba8c2703741b289ff1bf63eba241cbbb08bf00a45d5421b84362154017885104b62eaa10dc8550436096c335421b90ae086a1e1c0192bf5086e42c845f0786086c24143c38732100419780c31ab20f0a241c45f0bee28344528783016a2014a2d8bf717f6120c5f945f78e7e1fda241c02f0bee19a405a8e4d10aa2ffa10dca0d114a00243b18783016a2014a2d885504b64ed47cc8a6b136625b410d873f0e823f048a09599171a2a9c625421b8f06283445280b5100a516c0048763276a29b45228a6b1bfe25b44d9825b1f32117c40d87f70906086ca409465016a2014a648e090c263eecaa0481b9f821fde5e68aff08122d3a22fc855141a2a7405a80090f064c04a2e8ae30cd22294402945b0ec60164535896d21ae117c12d87f716c2519440d4ae3914a1d8c402945b110626cc535885527692a7642a825b1869283642a8a0c8ae707a43ea8d59112e15ca506c0b5100a2164506903710a62a72559c191037d2a76004945d28ca023a506c25b1419206e6a8881a947b237472748c5913a10246ac40b5805e02d44218c8310aa02d401788431906044612d8c4e816b02d4017884d22264efc42193ff18d502d605a802f1092210c644885504b6314a05ac0b5005e21444219573176d02f626982b3062902d63d388c50f4e00bc42180bd016a390463a40bd817a00bc42180b518ea1e9c4fd81eb0d96377c0f48a37153a04447fc855f10c2413432686a51eb228f205ac02f10861e9c4fd80bd1bbe226446581e9173228dc36c80b5022221948968004953b34f4a1b4a3d862a20da05acc8b180a2f4c89f81ff06be402c3e88c7d18a2461c05a498b825a22ce32a8c50817b1e9c368802f10861e9c4628fe901d63142017c0bd033221a401780eb184520ee3bf826d0ec119168f884091ab22afa0adc91306fe0cb436488a2805f02f4614819910d24f4478d92f7153a2cc40ad8bf50c8a1ddc3ce87a70f6228f4615802f185a43f4477883b23e230cc5a58b8903d249248db8bc3194a0e545b48efb0846402c535901119a626cc24e8571067e454406a8cf6898f030c263483b96ba066478d92f710d24f4432287b121fa1e9c616815b17ea02f46148c33124a2d2c28e8b8917ba07a4924841d236e329455183950b9519160ad81991e364bdc322883b225a2f7241dc1991e3602f46148bf525ee21a49e890df17122f346ef877118660de438686d103c61b3c1d7841d1076383c24195f725ea12cc29f858501162aca41dcbf5033230cc46c80bd10d24f4478d92f728aa3fe453584bd14a6445c4384771921e565445185b321f919160cc92f710d24f4486f8b890d9e056c5ae8c3317ea066478d92f7225a1dc2263c383065d056e0cc92f71e362e4c0cc8f1b10d24f446b7819925ee3c6c43493d10f661ec49518b690f3a02f461487a7005e30b46158a3d1ab21ddc61285cb11da056c0f486cd17120df44388a57149e34740268e19099a2914406858f0a42131a0adcc2d11da30ac200938f26360cb45e18165071e25540ad81379b4a3d0a05ec19910d24f4478d92f7107e04dc616883b184a23b44c58bf5080230843bb879d0e6a1ec46ac87b318562e2438f88b314ae293c5228d4d254601346478c0b0c8a02f404081e323724e3c98d8165113a255423c8c331afa2b8c8b740bd8f3a356443480bd22be308c09e803d0ca1191625984e30a4621843224c0b984a302c70f885b1865323e39a8b890f3a30ac3bb87291816387c4aa8c3291672e2495188b29843066497b8f1b13162e4c5fa48b390d222cc6e58b6897271004450498b9726116c09b8199107621a49e88f1b25ee229447cc9252b7520ee09b8c2d033221a49e88f1b25ee262c3958b8911f20f3c1fb840108122f745fa8d5911de2afc619841d2536272c4e4896f1a9a0ed472782690f8247ac41d48f9833221a49e8898b0e562e2409b8f1b1ade2fd444e88f918662d2c450498b833221a49e88f1b25ee262c5c487d50f6243f48f8819925ee3c6c43493d10faa1cd45fa87b103d249245e18363026e30b4477879d185630cc211916f14d626cc8fb8a5d10c23be260ac0bd0101262e0cc8f1b10d24f444c58d6f17e92f363d99624931704dc0cc886927a23c6c97b898b0f6243f45a591f118652d2e0cc8f1b10d24f443ce8c2b0eee30b4477871f25ee20ec6f58a41147e28bc6a687611c9e22b4134957917b9262e09b819910d24f4478d92f70d9e2afc8968c330ee32f74450841d185a06644778f1b25ee0f3c87e929b0ab6272c4e4896f1a9a0ed472782690f821dc441d4137833221a49e88f1b25ee1c943d383ad223a) (ReplayFast.packedGroup 6 0x3a62086cb5d007e2624086800917464acc09f8b69262d0436004810d1766043c31b85c90b9a03145b4884f18cd043e5ae890b021a316c0148c811196262400487f72b1a573c2fa86210c6630f47e286690d46284c6a68859077904363fb810d00122ed498f810f0c6e04de2e485cd018a2da2087c00916ba21d4ac6410d96ba21d45ca8b5d1216232c4c480090fee00a42e485cd256604fc0a38145208e06f45b48855026e043442c810f10ae0bfc844864d0cca4c2c5358dff109e4d82087c84f26bd04362e680090b924acc823810d021e2d744858145131204fc0de885910ae477a09bc7f7175e04dc5bf885717124e825cac00900522eec5ca85c9256604fc5b49446972b21d45ae4b8985fe216407a4b69898235649174b5d98f6457444e8637245a40a48a14b4f8d4638ac4ff42e185c2088a5a5c7c729792c8e36c8ba316fe2eec80b8aff884629e2571c1f118a52a76a998c76941b396463b49c39c8657945d1498389ae56da4bec627175125d62e0802e92933fbc5c64931913a55142e64909885233b23fbc7f7005d23e60448087100520ee5fc841d17c11fde48493cf2ae631249e7923b109e2eaa293cbad17423b545d144e5815a0202243c4e517ad01f603e8baa8887121c4278ba9174613d45af42d5888612420e9c2e305aa20d205ec4db017a1b4209bc841109e2edc79f8423284103e639d92f481cf2e543c08b90816b0c2c95a402f805e214442180d126462edc07c81d308024cec06893d1264602d43d8802f108621445db8b9303a502d60689323005e210c4288bb703a6100407c93d126360cb41c880cd208604dc0e9802f108621440688bb701f24c6c9918401065a0e4406680e70eee02d2073c1d301a24e4a05ac0b501a200bc4218c7d10a22edc99181d312aa322c3e280e718be236c5e9880510922fb42148c5119a600f4a3945118f8a3b320e9c0d1005e210c0738851176e4c8c9e880b5100a31440adc02911f103e6068802f1086163407c80d127a200bc4218851176e4c8c05a8c8b02b61f140e9415b81a200bc42180f910a22edc99193d102b6074e63e813118a1056e068802f1086322c0ad802f108603440738851176e4c8c9e880b5100a23e20adc0b501a200bc42180e718be236c07c8bed10a22edc9e881e9173207ac991840111421ec49518b7902b64c4c432886117a631d4214836514f1056e06880e7005e210c4288bb727a207ac991840101f2116c62888a10f624a8c2e58b791ab2053c3bb80b518be236c5f681e917322c2455e8b511092379c5358a6914da29bc4b6896f145e291450c883b0ebe1d8470f852904de306c0ad86591fc224c44e183e903a640f46d841d38a52034407385cb27a21b24017884310a22edc05a88050ace15c4aa385df0a4e05cea908c4082b71a84288869e81f303449e8802f108621445db81e303d64c8c07c879d0f62445462840f9805e210c068932310a244b45db40e781a200bc421932310a22edc07c8bed01ce44b2092cd190ec1039e0689323005e210c4288bb727a203e45f6851d1ab2232c0738c7d0c8a322c05a8125146629b48b784171afa04fc628412581a24c8c9e8802f108621445db80f917da1ecc3d88777016a191464580e718fa1f143b0826913e6314207cc0f9016a00bc42180d110a22edc99193d10c8a322c0738c7d0f8a1a640e986cf0daa1bec09281e91732056c5348a6d14e225bc5178a45127e20ec29a8c0511ba37ac3be8de5016a0bdc017884301a22af45a883b708ca11a41bb815102e6252229ac40107b3244c45141d381a200bc4218851176e4c8c9e88645191635640e983d9082e10742148c0517a6244c0da8d7e87b300bc42180d110a22edc9e881e917324c8c6ac814f0eee0f6446595ba87b302d4017884301a221445db932327a2191464580e718fa1f1434c8abd16a245bc6698a6914da28bc522883b0a6a37ac17b872107b2204229ac0d1005e210c991853527a1074e068932327a21ddc07c80b5005e210c4288bb70c8a322c0738c7d0f8a1b4c37d812503a639445cc87f722de29b45228deb0a691fde068802f10864f444288bb726461ec487e86e1919622720e9c02f108603449e8932310a22edc3228c8b03a6314207cc02f1086034407c8c508a6b35bc602415b8f8a28f48b78c051196348a092c645191610742148c0517a610040ad40f981a24c8c05a802f108621445db93d10c8a322c0738c7d0f8a1a6455e8b512b7635bc4658c05147a29a45368a2f148a20ec07c87771ab2225c366875f029e14a40928b9905ee37ac4c1872107b315142b4909e824b00bc42180d101ce21445db80b5100a2124a6b803d0c9903e605a802f108603444288bb726464f443228c8b01ce31f43e28d6f180a28f4538893f14d225bc5358003083a56ec465926d0d322c245a88ff91142437c36884bd0ab60f3c5cc81cf18360f6459183b7076a0bdc39080f9188209bc2348e4b0dc1039e068932327a2410c068802f10864c8c5458c0510a22edc9e890371196191464580b5079e0fdc2048bed083a039c5bc812517320bdc1bb8465139627244b78d4d076a393c13487c119c90496017884301a221445db932307ee2fb420e83cf27a21e7405a81e90faa437c81f8c750e861fda073c0d1005e210c9918a8b180a21445db93d10c8a322c1fb8bed083a)) (q (ReplayFast.packedGroup 6 0x280c01741a987260e1499294c51896313c5c68709189e2e345f08bf90f8e082a067c7c7189502b6887879f015a46dc36688a7005d02b6a32885910ae1e74002910f0f2a1ddc1aa83990726018c43e887b10ee4c94a6280ad0136313c067858f13b21ad435f83c3101206a434b42c198ee533c7018a0c819f312c3e3851f14da29144068709171902b63ce8795264a53143b1880b18ba4ed453589b319d60b0430b89671092382483295a6800b443c05680cf000a0cd418088a701921b3489485cc866b2154002c33510c602b4067833510ca1e74014910f0f2a00146428c8d18ee04f4364802e800b02b4067833510ca1e54016910f107e001219ac0cf00521e743ca80ad265a00b48878777066a0d3441f86248d9312fc4534625805231d46418c8b17da317c5e987c7199229b45228849185e229c25f91e5183500160148c75000a320c6458c5f1882229c25f896718350d3619a8029019e1e743ca80ad265a00b4887814f0f3e21841a6883f19062c246458abd16a22fb462f8bd3262631042148f5d14d629a4537896d12de28644248c2f114e032425f86cd18364c6c2ce90790cbe301435183d7033604d21a6cc93273e12fc97443358f3a2f54017879d005a2fbc64480ad18c200a46468795190a033c996910f0eee229c06486cd097e173460e83351a361c742ce8c071d9a0d8cad2887118ee293c6a6838d10c2310a067c79d263221543ce87952806033c017434ba94651aa09ec7c7027a3182067c0290f3a1e54056931920ca215c0678c8d18c231dcad2813d9886307480495f2819f42cc016906500521e743ca80ad265a1ddc08c80cf257d04665f88bdb17c6259c5ef40cf8f8e41940678a6d148a212ca4391e51749033e4558cc910ae21641de40ad802a1e7498c802d005e033c08c8015017e03ac014910f0f3e229c06486cd015a02048dc833310ce059c1a5957f0ca902b60648029027a46dc056834d10cd17de09e80808b7746e460a832e82331e843cf86770ca21fec08c430d83ba537208cd111005d02fe01780bf221e536c18686f300230464008430d8f42536c8879513212602fc00c8f750ed21d9c0088219061a1724453909d0bd21be436481cc861b1b340e640bf805a443c0179513019e020409e80bf0ca244444318f710159033e29e84b92af500563d080cf002a27ac63d40cfa21e0c34067885504b60324499430d8f421e7c3fd893318f5046614290c4819f443c32886650cee216442a825b2a2624cc887816929b600b4014879f0f3a1e5406790650c5e250c2dc86bf10aa232c48c81190ec651846eb876314d6212c4d9946a823304645dd402d8f42443c09f802d0b7631ec1869513126627ac05f919513810c36af6910f027e0c322ddc02d0f3a4c62186c65522321da41e692db032217342f581be805b443c09f87a1061a1da432b87a1221e04fc3cf91bb293a3c94016800e89131be4433430da88a3a2a016c02d0f3e29520c0c625061905762dd934c824f100439a889a8223215408884cb176a049c627815d24da4c7a0aec4cb176a432c31b8c4f2a2e00a409385f710aa00fc668815c8257215c1cf81b7139e25044f641278c6e172207ac0c70732014409580f510ae45b4260910b0c860cc207ac127073218dc71081810912460c07a4c0b818e40ea57dd08915f6462c3b645f790aa17dc83281108bef4d442fb4bf58b76321a5f4d51d04b518fe53488ae8bef321442a85f717d22ed22fbc5f70c7e24f497f4be98222419498f4bdd8c6e00fc2e680c50db52f362e485cd256612ec3fd44f98052096c5e6805109f204ac31b92c3018e44825e6c03f00522f0e646946526b12d7636c80291b8200fc5ae93c4972b00a401f9386971318a43a3802f0c5e2454443802f07420e5c499958b28552da63a3839d004e245c18986330dbe022c75b4b61833e1a8a5aec02910aa00fc4b1d3ef108e3702314c855005e00fc01493bd0f6a2d7431486fb0e9602aca158f63282e4e1ca408a5f1ba628fc6a68b61235a4102491d3bd037a520452f893b1e2631ca314c03f275a00fc314935c837b32040de8c868c5300fc42a802f16d2258c9b18923110e216431b86330c51248e4b18029007e00bc5b48b89124518a602787b5184e07945ca86290ba2229c040806f0a66359c7b785bd2ac24e943274b958b8e0cba5c4d36310ea0cbc04280c101c602025b4c963005e24cca15950d256602a44e194b926c6445425a808096bb00a4465932d264a18bca15839d0156221a4b1c03f0f6a00bc5ae942b015624cca8692b3028a02a44e192c3072e0cac92991bb1a7612ec25a8679009e02044b1800e96bb00fc9ae8b5d007e00a442a8f63277a00bc1cb88572082211c6348c6f18ce37046328be912ce29a46098a2f0c661d2c3af88870a52248c1f594a896c319a49854b5d807e00a49968855277a323463f8c6d190a31dc37e8b5d039e4d741cb885726864d4c3a589391a8e3bf25aec03f10aa00a401785c110ae00966428c6d18ee1bf463f8c8d1ec64ef49a1904109ee2cdc5358a69143e37fc51786c5241e0092533c6a50df1270e01f935c934b270c5b08b9f06da2efa4c4cba308462eea1decbc9134a2f1201fc03f005d0bfe0358ed31ff106f660f8a6718f104360b682b90656102a01fc10d1d3200fca86810f90ea173201fc10d007e) (ReplayFast.packedGroup 6 0x18e441e88871cda27623c0c4271e31039e44480e726f90b3e37382cf0dc51a561c1910a8c8301ac2d990d881cf039c678445d815650aa073c4f711163ae43c08cdb1112135c42c86eb0d2a00a4356845d12c629ac6ff8fef01ce2e2462d886b16ba2d8ca7c864092c7222c75c888900521ab44698cdb04b624dc4578c5b0cca5034a15492d96c6211c320488b963e2e0c4448ce7283e1e241c9888b197e245e319916291171e244448ce7283e2e0c42b8be709ee2ef45b186071112339ca0f89171116336c496896d14d6214c356896311552ef642c88fd0e8e03d2496c7891112339ca0f8b830eee24b45b1869511fa18dc0558cb8925b1e044448ce7283e215c5f384d7122e24b47c386ea925b22246738bbc922f2224673941f125a316c4238916925b2224673941f125a1ab43348cf190ae2f9a675c91b062616d473e478199b61e02673c88925c924162d689049707222441f8b83283d19d606e867499cb051466546818cfe1a040074cdb911220fc42a941e920b241468b4ccf805e2e245b44ccd8d161a1c0074cb5906a3cec401478198ca1e04638492d911224b263dc7f726b92f6e4848bd99c060e3248bc85511122f6444486410f1218bc013804d01ce21643758b6318ca245c3bb885717ce189c65f87450b6a060c126858910652e0e63d86948c8321a4444941f0c820e6458fc84b17b51906444941f17b21e24444863710aa216442986ad163e24541278ca5110e1bec3204b1f90ae2f9c3c4885510a6370444486ad10b2319431b8c5b11a22a6c53589b31bfe2e0c0138b1f08ba263c65f4b8391121bac63287891706039c7ed81ff22c634dc5fe4a9792361a9454b8cb4998f246c33f8681196b1a94007830b1069316e62d8c5697072e0c9be4c5b8f02316a600c63b1abd2f9e61e878118712e0e5f38c0117064ef4ace885510b203d45ec4be7996a039c5ed8373283e0d645f34cbf982e1e046094cb5a6ba2e6c6008b83277a4ff43758367283e567407a802e995310ec21e800e980330045cd8ca9180d30060738c0119522ff2600c0e70f023004654c37906be2f9ca0f4bd984b61a525c1cbd901ce2d8c1be941f17062f9e42c86ea97b755345d74bd997061bac5cd8b7b06fa2ef642c941e97072e0c5cd836516f52e0e073836516c72dd43c08b7096b7246c926848f091a06d4188806e93df1a0c46442d5835e0b522aac69f0d4215442aa48ff921e463a436c72b01d519c63ed89ee85e31b440f581e313d50b7e0e381ec8233215408c42058cde4bea0c6c6711b05046616f885902322e0c5de818d17ce23fc178418d97ce04645c18bbd16b62fac5d0820517e20dac5ec886d16c60bc48328bdb0c4e0632436c11905e218dc65a906510da2f8a1b5c7c711ba0daa5adccbf17420bc45f3811917062ef447fc85720ca2f7c5ed80f525f923f631b9210823304640c6c85717bd046642c8119072e2e841d08b63073a2f645f38bbd197e2fac4298bf10ec623743e38b5a823321645de818d10ae2f7c08c88fd122e24545f88bd9198e2f8a08cc2f110ae2f7c0c688cb20ca2f6c5f38859177a2fac08c8be311fe24646548bf116c61f1c28f846314d50466178906510b22ef410285d517d62f9c5f8811917b2331e654886b16c50636178906517b621645de874117ce221c42b885328ca17d4317863717be2fc45f18b63009e135c435818d17b207d408c869317d532fe3fb8df685e308141784ca58c5e009cace886d80a204aa178cbe510da1fdc178486d97e22f9c5f593df0f8e2fbc5f0885905be3a644858be301822f645f38bbd29ca329442b886d16c52516485862f0b9222744a28898996b32d43fb873917de484431b938a996b0b7c5f58be710a6419442b8118995b57dc77a41198d3204645f780c117c132a65f08ca597ce096c57f8ca5276e329e31b9517074200fc5ee85c90b9a52a4668810d081602ac15a8dfd04ce012c8444ca58c6e00a4060802717de2fac9ef874120ca215c6e3811895ff132c12d44938b7202242be8f3086d70dac57f4389836e0e242494ca382da3342505c6a90b99068e2e885c9251e18c435881a30ca1198e50586628aeb15d41648952993f109c7674c9d8f9e10944564c9b8cde00ac3504c95976e2f4c2ed8c04991f443c47a4c738b1a322a62ec21321bd30be2e680c51ab6356493489f1017530b631885cd1ab602ea0a6c8f30299082e46e820a89575674255413d827a3232221c3af088530ae45291fa969f180c5a74b4b91ba2d2a40dc8df10352c7e1278b1e91d323a4a704c2980523892613c86b18a9309646e8f3e87171c341c5414182824032548c60315210ce637e8338829742b401f40478052011a089c86902250306819803e81030304040413b827602020a0c141010102ee05d8080817302e40404147828e0202054c0a9010102860508080802f005c0a54c2196f62e6c9328c1c970b29946e94b658f3a00146294ae3989e31546258c0f12ce30d252ac84b18a528364559377286905d65c68175189527b68008c8c939f26245cf40ad815a2506002879d15c5226e4258ba48d93031431b81228c4b2e6c6218b7b0c4e30721e1cd5116ca2e141b28bbe815b214c056438583c607321a6d325189e315462587c7115a29b45228b8d21362fe219ac7091d110c06832802e815b1e7c05691bb221e)))) (q (q (q (ReplayFast.packedGroup 6 0x13924e3c1451ad924ae9bf8d9090ff0ae40b6806e8c7307740f3806f0bee19422c4c5f713aa4ab2251c639022d12165bb8c0317a213d461f44558652305488786d086b337f43ce8acb0d9e2a7c3b9406386b2018c832847280c731bc999885508aa302463c835900c6318c5ce885917ae0d7c2428b7d0946271c58b8763136632344e687f72122321a251c009270d12165f48c5488ab0e4c1ac84850c66458c0479033270d0d661ac8b7d183e215c5ce885518f21c3c42c84a286b300bc1ac885901ea13f21acc06310b22f5c01780f517762e741ac885718c6307c62285ff190e023c390859d0b12215463c81ff09ae213c63780ad08aa1b5477a84a71f3241f222acb9d18120bdc39081cf159608cc3b780030f82290c22a47838b9a172406286ed99a248722c4c08f10b200bc07a90332881148e39687f728b513566318c8728b636a2031cb9d00c6307c017885518f21c3c26a885901ea2df442b84a289fb1fdca2044d5977602fc643834d8fee43b205fc063069a31bc26a84fd0c5e1aa443f80bf0d9e50dc3268c5489fb2014047834d18de55dc64692bf09fa13541a68c6f017e078c43986d089fb0d346378523017e11cc27e926903d6173429fc6d50972020205fc805011e0d3463780ad017e3152291c805011e0d3463795772881135642c8063183e0d3463784730c5e215463c8857173a1c842518b7d01ea28845dd44a3988a181c6228bd701ba135caf4434d900a023c4238c8d121640dc99941a9835e1bb2031c0630352242c9c341a990aa018c9c386390351018e31c873f069a4ec469e8062869b215448a808f015a1cfc497848483530cd462a411f863e212c6c840cf8ede1dcc2c2853e80c706a444c863910b221540d4811f0b5216bc443811b10a6018c12d9065285624cc25880cf29aa162404d83270652020403782c11ffa5434a9c82e11e010b067bd8800819f216404784a3037246ec67a8f0b001d018e31c885710b221540d4811f0b5216bc443811b10a6033c04784a3037246ec0318f0b100247543b691550a45033e08d8c4f10aa033c429811b264a216442a811f0b1e2fe45c68c4b09aa0bdc3848e5c8353046c0d486392c0a0c04160935c866b457412d42c185823344a8b802e85830d1c01741a98eee047c2d7858f0c72221c1aa811b10a621541d1885910ae278400b9065015a096c3dd81a9069a0ac415e892a802f1ddc3da87bf208201a415d82b1057a0ccc16083c50f7a29341e593c115a2021c0548ce3002d0b061109003264a046425182c1121248d44da8847148a505c6328335172105d61e28447088a003a08fc6390d6a18e4443811f02e916264258b2282eb18e47ca8174823f013408f86be82eb18e442a885723ad046e01781750c721d1448a88870b6a16242e7811b2201162648a874510ae21540ba8639110e16d42c48183023649722c4d0f30116162493941758b6a24543a28639009a215442b89d881b713540ba408f81b6023c9c340db811e31bc06d9332868f242c4a2942b2a7a0d1a06dc0db1a7230cc177c90b2856227417781bd8ac643f2047c0db037a1e0c42c8d391866036c31781bd12162eecade87411a2221544a2808e837b32340de92be944356f44a18c54837b34e461984fd01b618bc42a885928ca49a451083fd03d64c1206dcc871a463234640877b01b64cb46318855037a215c62240db9a7230cc8328b9481af036c06b8cc29a7331544248d389a7b045c5dd449f8116127a69cc029007e3232696c5870df12fd642a8bf51a7a34e40148c4b17ea34f469c80291a592fd669e8bf49a87034c09684e49a7b2154a404d3b993e34c46f84d339a76313a4b1c963007e31346998963007e3f3a69dc7c5189934ce42989631a4700fc62a49639a461c9c69980291d6a258c423952c92c7348c3938d330052258c75a4d339a461c9c1484d23a902348c69c80291a6534e69fd8c789a67312c696c7c31899348ea408bf4972b2e5462a4d19ab4a31da3fccbc918c61fe46644d178e4e1b3a68acc1509c933fe67a949d0ca219542c1800e99eb051467a4cfb8f8a471a54aca95124533de41f8841108a301c5fe8be7174533c626b86071f0d339e26b8bf299b747b496485370f3219540f9814697cf2f9c65fcd5918b7032420491a697cf2f9c5dc95e097cf17445dcc4c11ff12e0e25c86d496c744b45018d5880cb01b43d8806488bf2eac5f38bb916c6117c5db8b9f17464f2c5bf802901d62eec5c190171d0a1f043cb92e7227237f25f3c45f25d92d8e22f8bb716be2e7c5d193cb16fe2eac0148bbb11b22d8c304886b175a2f9c4dc8a5b1082210c71d8baf174e424c5d24be7973e2d7c0148bbb167e2e8a22fc45f177600bc42a8bb116461fdc9ae906510ae25f25c1cb5f114a273c5d18b9f11b229e45d888ad14d626cc6768b6390c22ea2591cba3114a2ed446e8b2296bb079c1304b2397462ec45cf93cb16452c7e0ff8b4a934736142f7497d973e2e945af897d16fd258e4238c7e925b06bc007488b86ee3f2a3c4cc670bde31a2375c98513451ab648a862f110d039e444883f283e336c4968889107e507c42b8889107e507c3c4885301ce245462d888b1d721ab43758be681cf222441f941f0f12039c65f88530d5a03dc4458eb919b61ddc42b896317ce316c375c85910d61baa4b1c7450b6a) (ReplayFast.packedGroup 6 0xd7c37649eb84b62ce2118cda30462469442c8b21084634f2118cda300e201cc02a807500a6015c2558a7b012a02444e689c9000635344f587031682214c5ac8a6510b2073c59081ff04612996038807300aa01d40298057095629ec59d8ab510b236cc59049eb800601c4039805500ea014c02b84ab14f60254048823903fe1bb642c8b2089fb23ec4888b59169a1f148b78a65215512ae02a805700e201cc03a80530956570c4f5805500ae01c4039807500a612acae186ed108e36c45aa44ab9ace12ac4708b4d10862cc44ef8bc311c22d3446588d9119a2ca45aa87a7250512ae5e184fd165a1c8c25581cf00aa01d402b807300a601c43768ab5142a2d343e290ab1486000c802836710c62c8250ac02f107e21144ef8b55163a1e9c7fc44fd9b6a21545a8885b10c621845ac8b21166a36ac1b38a15167a424c27e4a158126025c30086690d4628545298d9b0d2536d66b38b4d00aa01d402b807300a601c43768ab50e3e218459a8db9005d238647088ef11da36d45aa4db9a1061ddc5a6809510b6424c5ac8b3d022619a477e4dab9196233469f8b54895712ac58e8dab118d36d65948d6f167936ae6d58b550dda36c601f8b389b5712ac6b64da5967a23444df4da391a634f2255c4ab1acd362646e8d3c89571a4c25588cb108256ec5a044ab9b4a12ac6c4805500ea015c039805300e2368c5ab4da9879e100477b8b289b4b0d541bc832d08022ca26d1c0af0122024c6cd8a5714b210fc6cc8109162a030c6ac86d50da2129c37d8729217d366e4388e3b0e3e00bc5968413169912ae6c48d9b162a0df4255883f16aa453c1998b29079e101c2048ef7139a294c42088711c762d0437d80a7165912ae6c68b290956453c5aa4d9b9b12366c59483791b1a20fc5aa8333079e3bdc4e68a53005e21044388e3b16821bec5969635144136364728d8d16a9366e1c883309b13362456c886116691c9e308861b0e4d363647888ef167a28dc5a64d898bea36162e6802e84af095c9264d8381ba041a376c6ed16aa215441f8b50958f0f141438eed1f6a051c0a28ac7001e158c79c4d7f908e570a6bcc8a5137d35de4258b549aeb2d546b6c84b163935ae3ca8a998fbe1dba376ca9916821bb43ce8d6b225a37f43ce86cf2bee156c7fc4131a30e04c26b5c8550ea62d426b3c85516a1359659480c1167131e659e85ff10ae2cd25e1c85b16b12d5e42095c295b318242fd87268ddb015402b807100e601d402986ed2b862a6642a89eb90822d42393cb31018e2c52376c6fb0e4e1c943948b51165a218c4308b21166a0d9c3028b4d16a2025404880970dda295c5228d71087e401428481cf094e216c81f86d525023622463c84516a11d4e4228b1c8ddb38ec46588e11f922d52349c83f16a913f64218b3089f30b1c0ea44d5a99a35b2239c04926e90d361c78d2483b3001458b892e837318b46c3408f9b0e01ba031c13f19fd0126031808f009232344258063011e01245e18bba811f023c017414b869a1b42047cc5503b2018c0a58c6f0e8211cc00a808f03721ab2239c06303b23bd41a6c1dd03ce27aa0a5c1d9285618bc36090892952052c9c341d990aa11cc0ec808f09aa018c1a68c6f0e8202b456c434d90ae11cc0ec808f09aa018c36093c5009231542e490890c9a1954a548f5b027e343c376814683b311cc26a87f7191a076449e92be83b3076403184d5004e30243fb8c8d18c62df427e8855072e215c42c8c55188a2f5c27c9341179a494c5f841d998aa018c26a85cd0d2652a429b834d177603240378855072e21640ec8d228d2713542e680630fee32344258bbb01924bcc66d8981118e4b2a310ccbb1d31135642a802f0c6618dc027806309aa0e7431083130d262da417186de8c43135401786330c6e013c031808f206621645ab8bbb29de4e1a26ac02f0c6e13545dd885916ad135626a87f7011e21d481b44d598c600bc31b8b7d1812068463c8633183e170454c85f500c6323462a8621011e21645eb934108c62fc450a92f31302199426a4621991a018c3a386212bea4d62310c0630e8e00bc3198637009e0e5c3a98c630b822a645be8c0918aa18845eb84f926822fc44c08cdb1eb204ca5abcc7916fa2f5c2fa8c630b8218843198a99183e359450989c91ace302429181a11096368c6468bf10fee023c26a866516ae3e626b3c84b191a1fdc819808e9acb135c4038eca9ac7544c3db4d398e1e34e26afc7951de935763bb86d0986733bc6198ef318d50e2648d83888fdb1fbc34187ed001e35743684cc396122af46614d5d920606bc9494d578e7a472a6a9cc5111c6311a24cc59d093135461ad94251eb9351e4678d3d90a62d6269cc4d70fa2440a255c8cd137d0c3e0148af083b300a43fb80630c66009c3968c0918c60c3c646874717ae215c62284ab16fa180c06e8361268206845f892f317764a2420b90eb208e173c258814703b254e413381f5008236ec1a04d238e8e132c02787528373018c1cb81b89a23051c1e54cf5801a003a677c72501d5338e0a28cee98671cc407541439112100499d86db0285305621a94eb0a6e4b7a5cec6391de92e5682681bf0c991eee36795db0f75056e0ad9374962f1ca40754a9f819235620adc15b18a9288625f89d98ba203246ac8d771145056e99a815b26d11bce0b686f30a7a)) (q (ReplayFast.packedGroup 6 0x23bc594467f882e1844594843916b2299421a8437001e08d4434867f166a219c4dd8a4314d62ce440a8bc291df32f43494815812a025c38e881522de1ddc79c8b488cff29943088b29007608c458c807500e601c402b805300aa218453d870b156a21c45a68a4f14b20c4c6a68a1909362d24549828111de19fc2d693a9133e3c82477ca6529ea199450a4611807623bc8d288e3139a184459648ef91e223944778a5c91c700ec8d289cd1376285a27ec02f0bea13f459e8615158e2cb227ec5f5158e2cb430d8c788957238c27e84aa958f2b640174ab5812a025c38287c71cb912ae25585d7142f2cd4420802f20ee2d0250ac9811671175e11a88690baa35e443344fd91c612ac01d80950126216c4308b59166a13f45a688d50bf626ec4e68a6b08d645bc5948b3916924b7c29b85d729d61db479c800f0f82338c68583f116a926ee4b48a530e231c444638b148bf701d4039807100ae014c02a85f50bf62ad459844fd908228545a044ab80762cb42558b3d0c2a13f459488f1234a2734308ca5310e22104385871d16822d1450a8b4c89fb12ac59e8b2d0c2a20fc5aa83f1078e3d0c465891111f62d345ac86110e3a2d1427e8b49158e2ce2308c03b012a025c385887114ae1f1c72d44ab965a184425589bb11ca23bc50b49bb807646944e68a53107e21c45aa871d13751846308861b166231e658a92c30ea52b6603a807300e2015c0298055156b35545ab48e3937e08d4590807500e601c402b805300aa108c59488e316ad299646b88cd11aa297659e8a1796aa26ee9118b4c91c708c458c8ee10ea5231e03a807300e2015c029805516ae00ec1188b1910e2211437d8a5d16391c4611a8b21007602440498d828baf1e8c34944ab965212ac34945738c62497406292688957244c7a14235846a1d4a21ec8ed11c6235c5a68b5516b21e9c6a24235846a08c458c802f1082302c0f48b4086eb19a44df423584622c6403a807300e2015c029805510ca08d45ab8239870236da11acb1510c62cb411a803b04622c64048807500e601c402b809300a6015453d870b2b3e27944ac8109108202bc53f8b40846b08d458a8609118d08d64328b350c0217ec5328b3c807708d459e803b16520d8c59082390c02231a11cc239169a00ec594836f163a0d541188b1910824a845a0423980762ca41b18b21118e26fc01d8b2906de2c741b18b21046a2cf4478835504622c6404980970cd21a8c50b82390e3a1c445968db7168100ee1aa8231163201d4039807100ae014c02a8375169a20fc5aa843d11f62d642558b2106ba0da458e8b1500761f1c5a2857316ad12ae1188b19108a210458e8b4103d2140a11cca45047242aa21ec07500e601c402b805300aa2ae45ab43758ea608c458c8355046a0dd458a836916421a4c189915f080224444dd8495087a49fa1bac23116320c4c1aa883f16aa1004a9843738bae2d2201dc8d504622c6401d8b2d0e3a025404b8813147e3534664802f20de2c9211ac231163208d458a837506f62c74594802f107e21040428b5516821ec429a42578e7a14b211ac2350ea508e63e38863168908d6961802e846308c45a8823506e60d9c1bc837d163a2c845948b1504722cd425585f50bf6181456c8b31165a095c34a44ab84722cd41188b51046a0de459489bf0126025c55a8b3d11ae19a43518a17148a12ac5e1c83f169f2d3465e8b54956b08c45a8823506fa2c541b98b1d108629969618b308baf2a2c34944ab937e01c4039805500ea014c02b84ab14f608c45a8870d012a025c3e38812847308c45a8823506ce2194590423584622d4411c82350d2508e64df807100e6015403a805300ae12ac53d823116a21c3404a8091169a23543e390ab148628fc0018dff14a6353411c887103fe2c848e286e30bae231e4328b34846b08d458e88c7146e2cf2463c9bf00e201cc02a807500a6015c2558a7b04622d4438688d7118e35c452b884110e200bc5a085f50c2a4072463c9bf04622d4446b8235163a01c4039805500ea014c02b84ab14f61c3404a8091047240140ff81cf1642140c59488c71b520fdc4e48b251a9a1074420849b16822ce46af8b48918f01c4039805500ea014c02b84ab14f60254048823116a21c3411c81ff164240140e789bf11ae024c1968333070602bc58a86191b3a21c2281c401267508d64638231895627ac1188b550a062cf448584ab0c5e08d2281c23116aa1fdc5a689bf11b601c4039805500ea014c02b84ab14f608c45aa87f7169a1f1c38490ab148637fc70586ec846b0cd459c4231895608c459c825b108e41945a0423190ae2cd41188b4d1a8e01c4039805500ea014c02b84ab14f61c245968235167a259c4df423580e201cc02a807500a6015c53d84d70122025c4298b590f8e42ac5218b391cf6096ca1584a70a0508c66b682311652089c42c8b21156a2cb402882350bea31e442b812b166a181c58a423580e201cc02a807500a6015c2558a7b04622ca442c8b21156a2cb40ff8a6500e201cc02a807500a6015c2558a7b0e1e0254048809710a6215c5ac8b3526e634e44f28b4913222cec0e78234956b024c04b87450946567442b8853167a2c5459a8b590cd223445a74a6580e201cc02a807500a6015c2558a7b2b861c0c42c8b2103fe2cb442b8b3526e6135c4fc42318462) (ReplayFast.packedGroup 6 0x96e0488b09046a2c144888092849b0e3c6a5873d03d20ffc6894231846a08c456b809116121bec382870b0e1a1bfc5828ae515a62be40f4838f1a9649343d48f28846b08c456b8091161208d4586884115f2093437d87050e161c345828ae515a61e9c0f4901f005d093657080911612093456d8363006a00cc01b83e30dcd093602d886515d9092e0488841161108d604880728463024410dc845161104061878b10817f3474746409180b6215c576405b95e2016c584809115ea18048d8805b1612024457a860100522c4401b80330cd217944208af9006a281467c8d9316021c2c57281d9005d024e41f8b0c8123016c5848091161a024c05f8ae50c0a46c205fc05b1612210c5749093012b210457c40938e0a1bfc5828d7315f1024602d8073907e2c2202dc029162201cc36c8035006200dc12d805b0c5e50ac2538091160a1f1c0498acf012a1ba451489e3012e2c344238af91aaa2b943038504812f096c317890b0669025637e870715f23554572409380e600d496188591b8e2b5c56d8ae106ae2d2a048c25b0fee2c3404892c310962b5a048c25b10b22b6c3568355126602bc2ea8035006200cc567807507b62b9203ac91504b624cc31785b521e2178c0b4824d21b1016e36c825b00522c440398035006e2bd43348075140a28244b68cf9137229ac6c98b0100b62c143fb8b0d0122234456780590c06105c049885915b5024e0148b11006a00cc01b8f0f1c722b5c66d8118812318dc42c8adb242224dc570405b806a00dc02d407580522c4457a8669006600dc2f3407380e62c240488af900ea2c143fb8847161901d60488af900ea2b5c0398b0901262bd44238b0d043600fc5784093806e00d437d80910dce28a44f1807515ae01cc58486d9012646c43018acf17d22bc2048c07316121bec01a80370e721cfc582809115ea27e4049409180e62c2439f8ae50e722c143a086fb006a00dc42980bf0f8e1ba4514895101222ba44a18af081272b942ff8faa812317542fc899280eb213c57c40738db221a40758af080e317dc27240578cd62eb202ac087011205d452640538232014c53589b310960d2a029ccc9077a22aa00fc03b003e00c44ce403b80aa014c02b807100e601d401d8b51012a0dcc5aa8b3904b608c40488b2d212635fa048cb3900762d4404a825b046250ac2538933015e10f41258b3500e201cc02a807500a6015c53d80910126025c26b86070a0227944ac810101ba1bb2118c03b16a2025459c825b06e62d544df843d04962cd411a807100e6015403a805300ae29ec1188b19167a0dd430194f51426353454d87c10f8e2d345b48439165110f658a809500762d4459c8aff163a35dc1b9c09500762d441188b1906e62ce4060803f0c4210f458a8aff17ba18dc653922d112e17343c19097017510f61258b3500762d4459c8373007e18844858b3d01822ca44df843990d61bb21b9c095007627ac5a8424b8076215c5a8423580762d4411a8b550fee2d346c48d64846b369401d8b5104622c646d18b291a8e2d343a3839d012a1ab44f540959ace00ee02a805700e201cc03a805316ae08c458c80950076074e3a1892f005d00ee1188b19165a211458e81e903a62d34038807300aa01d40298057087229ec382809511c20dcc01d90df0daa092c253823509de42fa21cc09504622c643ea8752812b02543a9423584622c640f48727066102561188b19012a2ca41c781e9005e20fc1988a9f16a902560e98b4d11c20dcc0fa8235164200ec04a809308722c9420c8b271d6510e601784390f621a4a21cc231163207a423780c91ab21a4a0e9c1d30f4e1a4a0e9c52d09fa2ca421c823116321cf41b981f5046a2c8401d8095012610f45ac81d3082e11ac4e689b3232e082458e443d8a5a13f4594823116321cf421e90df1639074e48181d313de1f9c2eb82248a5b10e41188b190e7a246c189852d0d2617663d3840312f113f621c8b2911b223945ac8b550f4e2afa21ec37303ea08d459084fd084650b44e64439967a10f421c8b29137e0dcc0fa8235164200ec27e90fb139910e621c89110d2510e621c86928baf071c368443984622c6439e87a7233e362c1188b19062610e4b0e443d91e210f459444fd846a2c8401d80950126108c23544ab8c6230ba224c5d1098243f4199443984622c64017884510822c745a083ad8e8632ca1b9c439164a0dcc224807100e6015403a805300ae29ec11a8b2104622c642eb8b3510ba2d642148ab5169a211458e883f10822d541d68b408893112459485d7166a21745ac88cd11aa2d3a224cd8d0ea50dce42d8b5906e6236446688d5169e2ca21b9c861166a10e45928373165a18142248a4f12ca1c42224c85b16b208d45908861166a18144dd8a6b071a2cf42148093012a00ec4e6846b165222bc1188b190122025c66a8faf1212177458a88c714ae10fc28386fb0e2e2d042ca8d6f1ae90dce11a8b2108722c9442d8b590852218459a803b06e62ca48d288e3139a27244d98d4d1f5e1764833437388722c944308b350bf608c458c82351642216c5ac842910c22cd44dd8a6b19920e343e08b3d08922d348b78372887308c458c84ab082e13f43088b29086a10dc21c800f16b2299433f8b2d102a2d3455a8b4510c21cdc2738b350df226ec3e08ec8902b12ac27e84170c22))) (q (q (ReplayFast.packedGroup 6 0x214c0248859159607b43b781290232014c32882472b924b140b18a930d9224aa029c0490f8201447ad81bf01d206143fb86c900a625f45d84129930204fc5598ee8823f06cc42b8855000a3bd4087885310b2079c0f582b3055a078415c876f0ee6336445087c11cae34440248119085204a4734811f28c104a684781ad109604a41af8ba28367215c11a833b05021f8c0d98b9484473804a7c41b386760a043b590890a7a08d43f182ab00da16dc3cd87e50366215c42a804706ea173c9ae885710aa011c42c808103be073411183971a450dd643a887910fa20f415982b5281d0aae11a833b05022a4c3e081b310ae2154023810f10a6012442c904d0a6e42243b583e300de091c45380c525b6199408c80531eba2ea45d28bb10a0a29aa140c33b046a215c42a804705020aac5ca864d0eda55ec1ba880885570cec11a82ab2596215c42a80470366422499f42ab8f362b443b78e57055620e443988368503215c42a804705024b2c09f865519fe05b41f1433b836613bc19d8f6289df215c0d99040867706cc08788530092215c42a866909de31dc6368c1d27de31fc96a85ff0e023f5c49c833b202113be42980490cd2215411a81b310ae011c087885909de2a3426c8f2b14d625b427e8aff26b913f629685ff09fa1402296cbf310d62d9a282cdff12da33c4a7c8b708a032dcc3808b7089fb19a44358f8719ce2ffa277c85310aa215c99e44d98e8e009c667839d062623f436f804f135108d60d9885310ae21548208f63046a18a454a9342846b06cc42a88531ec6215c820804914be17fc023810f046a18dc110886b01ba48d42438aaf0852263426b8a34890f215c42a804710a6121c03685370caa26046148b951eb6161c2b18d0f0ba23314054448790a6215c42a92df086a10dc0078aeb0a76542a11ac1b310ae215402388530b922bec844950a8367215c42a80470fee00fc31088750b92422461486550f4a00e2087c8530092215c42c885520d6043c5ea87f717a21f1c26c81190366011c060803f012e188411a8ed710e621d453894a9127e121c70784ef15bd121e08c80c125ba08d43fb8b9f090e329c9a344ef90b2043c5ea87f720d6215c00ec01d0c662a1200ec6330039136642c810f17aa13645e3806387f6018a26cc859021e2f5426c8bc70fee215401f8cd11851136642c810f17aa2f1c01f853708831104037443d96d2009c1ce83130fca18cc36f43e38ba217343199088821f216408791ae86eb00648c541b390b22f1a087c85906ea2f4442a843d179e02b4087934b178d043e42a8859087a2f3c056837517a206cc832873907c63f3426c946507b658940648513021e565226cc8592a3513565ce81e703ba03a4325806f13aa139221ec85907c62f2442b8bc5036641945e0906b10a601243e8893b0e1e2e04a32951a87c721641f14439819e1dbc54984d513e22a1a1f1c3e32a35048e42c885502462a4a1f1c85906ea2f440d9862f013646bc1edc73907331edc47a43758366222442c8857178a41ac4298049200641945e08967179218bc4258b9f013649a40f58bc7126650ac4a18ef51ab6323c08b82bd05620dce040950d06af214c42c8a4d27820f120d9c85910aa06ca1a5c24f2b3a046a19ac70f1a8104a60248763035a546c094889a835b212c5bf4129a1661c3c0ff8ead2016135c33341238c7a014448a88570fee214c3e088f9035a0d2c094835510f61ae4433863d00a204ac0d680490cca19f40c8818f0316048c3078763023222d453589b31bfe540c7048335015a2aaa19ad47b29f25642094c1ad122a18f40948335110d0d2e0d689150c7a0e64b028129066b207c0c786bc861f17d4649893d15ed0a2e9f58fd91721096e26c91248497062c5c3423597922efc47988eb17a21fdc5ea421b9932320c63a8b9919162f4c3e381ff085243fa080c83f18a502fe928806e812b022c45e8a1c8127210462b40919086308a02dc3b50776054c8174037886a0f14169848a806b125415b8316806706dc600403181222c240498091161200cc0188ae1108a2e4c56b403380662bd404a803115c200bc3bb87a70f3a2c14580803511f62c443e280bf1aaa016c2fa80371a622cda05fc091161223b457286150e3a374c5248faa80e71c746e9405b805e41dc5764035812a00bc9578af0806700c4570802f0b462bc2018c0911612024c0488b09017e2b6c1b1828b005e01cc0488b09017e2b6c1b1805b15fa00d40188033136a35c44208af902022c1482e8413039e2b943918d96820301cc0488b09017e2b6c1b1803500621c7c6f94073805e01cc5868ad302022b3c0488b09017e2b6c1b1805b15fa00d40188033108a21041a08ad715f226dc4ae81e91b320414057844882030404017821b15ae031c05f8adb01222c2401a803308463a444db8951046a2bd494f85cd15da17d401b4073812201ca11ac02f04364b0c56b423187ee1a5210dc091043502fe02d886315f902560488095161100de01980370bca19a4080409180b6215457e405b80b62bb442b809100b62bb40188037161200bc41f884510822c3456b8af914424a7c5728acf0e16186c7468a2913c6141425389d8812302445848235017e244c04940bf95ea02fc1258af901222c2402d8aed108641dc57440bf84b608c40488b0915ca18547d580bf13b5) (ReplayFast.packedGroup 6 0x214c996805d0ba218dc43e88591dce02f48238097023e05141f58037001e1254188806f0a62169c2b2411f90ae21540238015119600fc012862f10f218cc429932d00ba1744a5d8d291cae23e4419409790ae21540238637002a232c01f80250c5e21e43198853265a01742e8904710fa025c03682bb236d025e42b8855008e18dc00a88cb007e0094317863310a64cb442c887d1dce02f426c8a8d0bea043c024806f0aba1934332933d18ee310c60e93ef16f603747eb405da1122e54826864d0afa2e1c79e8833056e4a2a012c03f002a232c42b8855008e214c42c9065004a4cb4291873911fa017443e80970ba24acc2608ee7017a1edc689806f0566587205ec167027e04e4797849505ae116204bc05d10fa00fc00a8853004a4cb439c885710aa011c29188fd1196171c36795db0da61ea43db811f10fe1fec0b4909d22322acc247405d807e00544298025265a1ce442b8855008e148c47e88cb0b92173444392b30726411a012c03f002a215c42a804710a624cca15862f12864acc58380bd02ca1edc992401590ae2154023885310b20094499942b0c5e0054959950d028a017401c82bd05760ac41e280971286356c58380a9258e073204bd42b012e01245c482e12a72051c9f984b10606199454684352732211c9dc405d90ae2154023802528560054959862f1266025c429804910b2117458380bd1712017408d9089151a19349dc8665108e4e6205ec1651ab649a44f880a880bb005442a8025012e214c42c8b8900b9005642a8025012e005405e935d10ae2154023862f2856026c1cb81230ac655d48db4123872e215c42a80470c5e026c03194db1266025c429845d03e630a408b80810a6e076c9b191bd05822b9a05ec015004a018c42a885729b6011c317942b1266025c42980bd01364b0c00b81f31852020429b806f03be0b047fe401790a6215c42c88550ac601bc15e82bb065a0d5443b8393002e163c86c40bd802a009442a809726b901d642a885729b6011c4e3800f050e018c499809710a607cc61493af1e1630543b785370c1e21fc16080a8802b0094031885510ae536c023862f285624cc04b8853009221648328015128613040a58ef505e20144565887f0ede200478581191b22212c495812b1645018e42b8855008e18bca158063002a250c6ad84c11676052c1788acb0871018e42b8855008e18bc031824f0e8e1ab403a839721b5018e42b8855008e18bca1580632a2e0d2c09192a680c7215c42a80472856536c879862f009a060c86d908901364134029ca931eed0096087885510ae214c024804700a6419405e806317d218cc0128d8701823d8c91a81b32081030604e8ff880c702f442b8855008e014c3198d87004a419408788530092216406081ad0fee018c08c8763194e4ed453589b3088506ce4358220835b215442b8047035a014a060c0bd10ae215402380530c66361c012906510a6012442c80c10366018c3b193b51646046442c885514d626cca3d884f2b21018e031844083673a0442594d48183215c42a804700a6419463d40bd90ae21540238053017a03040d6d06526b902f642b8855008e014c3198d87010a214c02480c110aa215c023805320ca18cc1c9916320823d8c3348be90442009442c81ad023202f4a4c8c6d0bfa321205ec10f10a6012405e8a6b136624241b28847172106b642b8855008e18cc1c991630182419424340bd90a60124334885710b221549da8dd71536105c7a987c115063b72012c85710aa011c0298633004a06b405e8053035a215c42a80470c662f3403685c90b9a4acc258950d015246ec13e81df06ad06b642b8855008e014c83289c281d331b49ad8be9101602f61c99162804b00fc42b8855008e014c83285c110a6012442c90411ec618a4334930b14d637fc05e8c6d004a1b0ca2140bd90aa215c01f804700a641947b1935d10a6012442a8857007e011c83290410cd24c2c535896d10b22fa411086031109014e42b8855008e214c0d98053007e02f407487ab057a0ac415d9343035a0cb4199887b0726576c25c8372835b215c42988552745058e66b8c710e0e305a074c0bd03663bd40f082b303d6079c029803f10ae2154023885300922164074926d256612e405481470b9a046443a863709b624aa05ec053007e06cc42b8855008e214c0248859023e058c77a80e924da4acc26084b900de1fec2fb813f027217340ee811910ea21f431b892b09a602f422c8f2e82c706cc029811f10ae2154023803f02c64acc26084b90d9a00e4037887510fa18dc2fb813f035a3a5c5ca41ad821e214c02481190852216442b8855011622f41478f2f039a202c4d281f510963e7c80541638366014c08f885710aa011c01f8853009221642e885c910ea21e443e86370da6427482386651eb2195488c800f0aba15040c8818510fe00647d8848f0ec641647b389a507c229c4425893f0a4d047e42b8855008e047c0b1865525661574877416390ae2154023803910f221f48dc8129114e1744af780a9172a3dcc326412989821b348db411f90ae21540238ef503c603a493692b3097217dc47a40e99c3a1b3a029c1b310ae215402380051dea047c0f98177172a14dc03780530192078c03885f701d21942029c85710aa011c0d98005023e05dc5ca853703e63bd426a805100de)) (q (ReplayFast.packedGroup 6 0x1d406d88590fee215c00a80171f3221542918c2b14d626cc4b6910501d203d45d5863310b2215c00a8017189e043c429804910aa213c2a980271f4a07d41d0804b0e964f4c9cb40f59826213ca3040e990b2215c00a80170fee214c0248f9900ea21542918c2b14d625b406d910520ca303a06dc8590fee214c42b8015002e3e6402488550a4630ac5368a4514d225bc5358dff1366043c5508c3718764f645fb8c3f17521f1c83284230aa60dac6068b8b0e0e39e43a086711ba613440bc877702321b3c260922e815b2ff48328bf280fb0f7c9d5407580ea24343fb885310ae005400b8f99021e012442c885520662ae45fa88b514d626cc6ff95a9189e2fd401793d900fa213c9d08bb10c66540437e93da80fb31947d28c670f1218dc1cf93c31826221c3a58b9080eb24340878853009210a47a18118802f005c01740478366017201fc857002a30d2013cc6517fa2e441b58bae802f18bc00b80470e72009c6b185730d9e27c425c80bb0b99009e0138075002e011c39c89150fee18bc00a88530092215c42c88550746052c05687b70b9a05b40b486bf104e16b433286971e4a1d8c0f89408804f00fc0239065002e1fdc317810f10ae216465280270c4a00540f88075808e005c317809b07b5011e00a88551896005c023807d0c5e01d408b874501b6005460740db802e011c03e807501b618bc08b86fb25861fdc42b9041021e00545b684d703fe0374303910681b7005c023807d002a2e3203ec747072e1ab203ac015171a005c08d80472586043c42b807518722dc43138c1280eb043c00b811b008e4b0c00a807d00ea303a03ec0170fee215caaa407589ae3fbc51489510f95011e00a807c804b077ca9c4017802e0094023406381e201ba012c0170c5e173448582ef113222746518346802f18bc00b85cd121622740dd8898802f419400b801510a6012442b885910aa4c94012874128ca052c0568bf52956137a012c01710a64c94087804910ae21540128c3b187e2fdc5c587c708460d7c53c402590aa005c429804910b200940318b2310962b22031c01710a64c9400a90650c5e043c0248859013603d42e69269078601b41a881eb097204a48de832d010223d43b182af070a033c0fa89632015009683288552992005c42980150c5e043c024887710f6018cb028b8d189607fc012406390f621dc1aa885510a64c9400a810f009221641d180db0221005e00a8855128a005c1c9839d073e018c625885510ae214c024801520ca2e3408781ff2992314c012942e80c72514023c0150521005e4a28015002e0a4201fc855002a312a00bc017044e005448c862f10b2215483280510256312c83288870df6005408788530092215c0ff8c35004b3eb46078c4f16da3b2c3e38e6e802f00545c6862f1232221c00a89450e820a4200ac8530092215c42a8047002a232c0128621007e18bc0319325002e03a4a80839d00ea221a074cb97119e2e6a03ac0151196215c42a8047004a1884429803f00c64c94a6d862f2856250c22e887b15f642242b187bf100252a415e947e802f009401f806310ae21540238227002e01d44a1875080eb009401f8063002a232c42b8855008e18844298a9d044e005cb0b932501d218bc499810f009221644438b07022e0d5432890db0cca02b48b38075119e1f1ca5192d51d59005e42a8857008e0054465803f004a018c3108853264a0124849801709464fa200bc85310aa215c0238015119600fc01280630c424c9411380e9212606e4317942b08ba1efc034801726b903a6317942b1b8e06dc4a187510a2a1afa01fc0151196215c42a8047004a18844298049265a148c21e80e9007e18dc47e95171e425682074cb9b11a22e3a01fc85510ae011c00a88cb004a1884429932d0a46012401f88d116de03a460890650c66458c62b8393294903a60878857186e21543138c58807f214c00a88cb10ae215402380250c42043c63b8c4326a62dec0ff803f183a1c3c6788a0519f2103a01fc855002a232c42b8047004a1884429932d10b2419431980e8806f03741b28342804b00fc00a88cb10ae215402388530092216401280370e5a4c94499942b0c5e2e24a8692b3023605148448a8d0c9a199433c800f26ba4b0c32087fb04f246ec3c5833b116a29ac6ff938928850cee9f788d327f100ee01d8cc281af00ec7d04031806200ec06b4303806200ec89742f1806200ec2aa42e1807600c42ba42d780762252058c03b016104d6018803b02690b06018803b0765081e018803b040d0ab6018803b0959008e01d8022829b00c40a642ab80761a32147c03b223d0a0601d8cdc82f300ec0bc424f807600c46d64247806200ec3eb423580760f9a110c0312339078601d8b32800f00c400341b3806224a20d6c031007633020c2c0310076255a0c1c03b0062254a091c0310076253203cc031007601e208fc03b129d018601d8060817b00ec4a540978076337a02ec03b128d00de00a88cb10ae215402380370b921734959805d0156221c1c9839f208d017642b8855008e00dc2e485cd2a1a4acc012803f00720aec9c14037804a00fc00a88cb10ae215402388530c5e21e443e8633265a01742e880372232194432a8f59037e06140c88e571006123c419816d057a577201bc85710aa011c00a88cb007e009431788790c66) (q (ReplayFast.packedGroup 6 0x5dc007411b907e2104636800510d24c64017811b002a193208dc86900524dd441f884118da4c640179493294655ec2b186cd271d02ae5d591c917c1020e621861d18c101fe3e3856d115629ac5348dff145e1b8c2b88f64808b2fd404140378192112200ec7a90dad00560128015237613049be4015825200949598147002a0cb40e3811a802b00a409480252566051c00e8045001600dc03f9035027e00541c08141078a218c13e828301d601bc18a800f098212ec2b1855f0cf2162c0554141869200da08dc029025200949598147003a0114005803700fe40d4197832d06a6218c2e381e303be076c93b84452aca03ac18a8039179a19e42be80ab906e2a347b193431246410203fc43306fe3c041a94037825200949598147003a0114014813f0cca005403f811b0282052c9dd8333065a022c33c858b0b0e171c9c080ab0df207d46f6841708ea11e479e9375007a22bc53589b3107e2de46208b99006e2f4a055c0ab0de254e401c414b838e077c0e4806f078a158c93b8435015634b4007414183b60d3208dc01d0052219a03fc129004a4acc0a3801d005204fc08d8283078a1ef403f411796e2182461c407f8116005403f802910ce4f040ef806f0976158c276811682370054014800f08ae29342c585871e0209f4037856310ce045e05586f8808b00a483780c725861a541998f590392293200ecccd02520094959814705060f143438015003a4df2012c129002a05040a586790d0e162c2be8583008a022c0948029223217444ca811b018e05e40c280eb0e5e1bc43da8117004a1fea0c2c521009a076c19694d7049212220bcc1e302f10116014814b0cf24e042c1857d0d0e0054094814123760fac32a8565124217444ca811b07820cac0e680450f6a05e658b86d2808b15f42c5808b008a3cf4290824524e5052eab68015001e04a401485d101020a0c0a5838526f9052e10b821910cd050601485870be2003c2768dcd1eb104a60148015025219949be84b9114e3dcc0078179206a55b47ac81852126322c63e8c0518360644252814b028213cc03786cf1ca2277c3bb8b9919061c8472a41918c9614cc0c7d1bb2939061600a84b91ee606140078179114e00a47ac9093031e218c07584f32bde12920c7c4b9114e00a44338e5107560d4403789df107e00f20c2d2c3230606fa0bcc3eb005210d4a4e83c5027e09e4169806f096a55b42e48f590d521aac2484129802a04a4ab0897b07e6003c5858174825304a4326414b8972576c15481418dde03aa094c651027e0054a9385390a663a5c5859561237617441e2843526fa0d44af7886d144d00560438145002a00640948cf31f6104ae004937c8253005429e904c823b31f45d9835d179d00560a28651002a06440c7812b2099005600a808924420644826854100d605141e68141039609a49598f25031e1a2c01485d10b92052c3e081792436047431a835309da219c09486f882f300b40a28d7d26f9052e01489c7030a051495985d10d164134294818f032219940a5817919ca35f4063832706a620fc40541798052271c0c2904d0a5219940168178830b232ca3e8f43270105e6973814b991631f482f88aa82531994094873125da00f2041c08318f904a60a292b3079e00b44e3875702520fc498c412980ea1bec2e485f5005251f40948bb7139e4dc45dd41298b9217d42e880af005204a453592b1115e211489f41298df626b4529832310e230ca016c145011204a401683cd0ca241340c7812b0a8205042ae81c91de904ae0a283c721d214dc77486f300dd00b6095802d03e504ae00c8129028a4032094c14519e5045e326904d0aca003c2d28f6e821f48a41fb8897005e045c087411b828e195208bccef2452225c91684c10d9d04465f69229063e00bc088922d112e13040878cef0d9d04464448b0f208635643d3803d20a9043e014802f26322c3c914931507f648b41fc926909821aa4318909c81eb1e1c3c2805c81d31634a1840db98a203464228baa80eb3e6c5cc8f3717a500fe6938322803b003c03f82dd0709005e0cf819b1a5e0172004c0150012314c0178017002a07c200bc4cb002e214c00e803f002a043c03a801516d902b65fe886b18ad01d66238c2717f1007600a8857003a30d2013c27f00dd007600e80150012295200ec00910a6215c00a80171f32043c024885518a62eac1c9801d01a2144c1ed8c49122e312c6238c0f177a17fc26b870116da3e1c49d8a050f8233e45b48948803b002400a8c5310aa005c623885310ae2b8c42383011891001e0038184801300bc42c87f700ea214c42b8015002e3e6402488550a4630ac53589b3004e002426580ad003a220c61b40ad8c2e30ea00eca6b015a1fdc4d980090232216442b84cb090a29c449f8a6d148a37fc42980170a46043c024801d0f8e036c3838dd31a821ddc5b588a106c20f3c58d40db8a5a303200ec7f7002e215c42c9065003902b600a8bf8804f21643fb807510a6215c00a80171f32012442a8523185629ac4b6810f01b6009c21193ed13122fec88280ac804f01d406d88590fee214c42b8015002e3e6402488550a4630ac53589b3021e313c0138aa918b22eb45fd84e11d52213c8ba80df0402080c62b81e120ca39e4608402780ea00540138bf8815b213c0564027802a215462588530092) (ReplayFast.packedGroup 6 0xcf419f81f703f6037c070803a822b306c5cc870f18ea00bc3908c8313be1bec976911d00de053c0638bd3157a1b4c237833109722fb41aa8391180a489420c83d702ce08bc62f9469127a17d43118115188203a42728325067a07d4116942907090c961eb8419136226dc4b78951143211dc83c865f026908be92e802e80e3001c0048bd3063a4bb437d802f16f20c945cc822f18361c843878c8318ea277c88e806f019201c4198931b075501c6976802f13be447403780c9000e14a40f1833b09721734194861d00e24134628407181e601c4628433b805e277c88e90ee86532184324422f86ca001c01784bf042e187c31685f5188203a406e89ff141225644dc8341045e041405785d0864b0c7400492ed0df600bc0f48d2b063a0024976800716f21bec017804f064a31744308009064f001c6208bd316f230144ae852910b64dd472480998cca0262192c0070012306c18e92ed03d22f4c37d802f18ea2ac43838355071e320c602801d064e11bc5f6841908a63104192911128d10c960038bd3183631d49768ab106aa0e3c602802f03d2320c00e832708de2fb420c845318820c948888c5e864b001c602802f19060074976832708de2fb45e981a1064a37844e58a611aba18aa193c02f0192344a00ec4c100390c966028c51112200a46af9375227e274c63e431d800e0c060048c8885df0adc5ae42e78ae215a428342dd8e7a0a461c09200850711349c74249805e130492695d500dd09161069580846b33e452b8e62808f130425c806f0142053c02342179aaa00ba0f9c0c90ade01ba0f8c1e90e86407a0f0c5f5005e17242e684c1019243f40e5cd59114106ee08686d483670614451419b8e76407a0c8c71d174906166ac8c5b005d05e6260856482ef218464c414b854208d20a1c73511ed050601780c72a3a174419993e523160aec00c81ee80e718d42e9402d83420dec8b98e62800f21144208529005a001c03980291142193444c8655079e1994465812d02524b9c637912d08022f945fe9497076e3f8c8334129805e1954096864d0cca413444c80c1025213042b285d10b924a3c2be90470c4606fa094c0291776226446588a1079e4e449168ba31c5a2e8408dc41d1fd503060178ff909820302039c007005a211442085291756312403980c1805e17242e880c911ea1b540f581e3065601bc04088a30aca0aa4415850f0d6215ec2de4073805a21145d58007005e21045dc8c48800f00b44228841005e01cc0038bab197e3122041c6cd0ba1001e422883f10d214a401780290c9a19540038d590f6600143d392af02ca00e401e85d10d5212fc3668863006e21949d04007805e14a432a812d0c9a1994826802910824b9c5568c6f2afa225c04187af0f5a32f46ca890f0f2e0d1441480390ff62ff409f8c5718ce17d45f2949720ce29ac53489b312da294c4b783bb04d21d74137827101822f2c22883631a6e47dc0fa82e7199a003c61c831d0ace11dc06f849d000d03062fa832f06aa0e0443888632369020e01792e72afa21040148c6f0a521934332883f10d231a404187a30ac600f46338eb52af64a3c6f3892514d210cc5178e3081072104634802f25ce55f40148c6f155a14a432a812d0c9a1994422883f10d2020c62b892508b6030415d806f00721fec0a7813f0bea457c5f28bcb08523d745348a6f12de28641dd83b705360fa44e2811f0b36152434f40c190d2050c064914e810700bcabe8897209a1954326883f10d219e4354800f295200e4060827902ea00f2039c02f119601cc957957d25cd01ce42088cb108a2eac4628c48805b210441f88690a5200bc98c8c6d18a600a408d802d250240d43db88a701361b3468d402d907e00bc434931900e64b0c5bd884118da14a4016811b2126307430d804f000a31fc3bb802926ea04a44568a6b14d229b4538896d14a628bc522893f0ec2020c642871d02f6398c40781e910da0d54788408384d220fc017886926324b0c5bd884118da424c60e861b0d32001463f802926ea20143db87ab0f520324453809b13e61b340418bef066245c46f8826f04da0ccc98d835503060f3c6038e3b13420bec2324129800a31fc0148529025200ba039c529005a046c41f884118da001463f886900524dd498c802f26f601cc094d52d0eba1edc3d480c9114e1b34237833317de0f3c0b383b50c9e25bc332863e80e721a4014937526f620fc630884118da001463f8777005e4c644568a6b14d229b4538896d14a628bc522893f0ec209a403987b70f561ea406488a713e6173425f86cd17de17d460e833106664c6c1aa83cf180e38ec58d8b9b1b7a2dea039c86900524dd49bd883f18c200bc4208c6d263232140398c1d1aaa12fca8e9075162e17d42e88c4326a620842ef823902f21eec266804d254a020208dc64d005a20fc4208c6d10d24c64017866502363bd40f48b9b0282052c0648128829721a40149375005e20fc4208c6d263217342e885f5097e130460e806f1f1240d460388af06f211fa0a0c1e3005e0ca419285cd0ba212fc26084b900de17dc038816f0bda04543558648823721a441f884118da4c640348128805b21a40149375107e21046369319005e046c326802d2926528c1bf8f89025300bc77a88f503d649b46778b1700de17242b286a71edd00b600a802d29d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ac0944141800e2f4c6458529180a2cfc4d98a6b2916049604c8900822300bc0638141037a1742046c00727ba2f4c6208c8b0a5222647fc88a1225a232c03683cf08022fb484a8c05227e31f40468b9902962de404e84f5190626cc7a3408d800e4f7401788a1080244fc6028ff918d631046458529184a320c51b81150132082a038c0070012218c5e988611882216c64580711732023408893dd024a2264465822d16f2037404e8365190604d448988a1225a30141e78bed28c63404895422d805e001c620852925860264a8e820b861e306c0e4c89911962f4c64588a1225a10047af8c05227e29ac1af89b312da06e68b8907904590496003800927ba00640178125018e54749314125800e00249ee801917a63104645802f16f2037404e8365190604d40a18c05024a2cfc60d8997231626dc02185d11b3244220a1c401227904d60038b79188214a462f809915ee236c4ff861312da2fb45358f9102532cdc63e4111811a001c00480711732218c430885b191614a401781290eee35643ce87a718fa011408884bf0ba205944594111800e3104641852901822edc645804718362b5462f8d6f180a082c0888c50825314a40468009000e00bc36789f1098201bc09488a0811b01c400480070a5200bc98c937d03c646e436986d1097e130460d808d018e0e44199846f057a1044094c167116502361aa81e300122e644318bd310c231040178b7912ba0eac06e8043263602bc064916900de07d4158838480e3218c4308009000e00bc038931926fa1654192832680e3083c00c800910c62f4c4308c4110b6322c017807127ba076c70d8b79011a013c44f8125801200bc6458bd327ba02746418c05227e522c59f886b1366317c53581b922de3fe412d87a518f9027651b8cbd18be21ac602408d805e076c70d8b79039a098c130838f180a0b140464071841e00244308c4110b6322c431802f03ba37f482e86d30da2073463e8c83008a12fc3bb818504d21d845198a6d166e317c6b784ab011a4fc2023c007005e01c404e8009026a1ddc3ce87a718fa320c0a188cb008e04a463a81c9097e1b3460d87211732083c18e8bed10b6218c0e68c8b17a609a402281251fc9072604e8071026a356401780470286225c37d86d3039209ac1e581650ba109ae0038009005e14a41354129805e1c1c3848c1b0d1e2e62023c0070012163400380710012027409a879d0286232c3d38129176e14a46458045008e301418e8bed1316170a18ec0070012027403881351ab214a487b8c50808f001c04e8071026a1e743d380450286225c4658009190631f46ac87770a52244c62f80991bce29a45378a2f14321d84134804717da0f2c136c02f02ca38a409d4047800e002404e8071026a1e7463e87770ec200bc6ac826d0286232c29483af008e15242a28c510d3e17d4a54426d892e16246284047813a01c409a800700122af43ce8c7d075e00bc3d98529008e09aeabd8c5082870274038802f000e00249578c50826b001c004809d00e204d4450810f18a104d604e80710df614a409a95f71bf904d60178071000e0024450809d0df61b3c2608da702ce4acc628404784da09c40234129800e002404e80710a520c7c0c2812918a103060c280c0813b001c04e800927b90276003800918e601c40178529000e002404e88f7190631ac5cc871b1836045487e870318ea1bec09a88a1005e1ebc6ca80c9066636fc1a2802f0df2142c2e64135801223dc641802f1142229c6ca41158f5a474a04ec00700e200240a181150a5200bc04e83cf07ee43f42048bed0a86052c09a826b118612ec31685af21b2225c2b2426b946e01c209ac00716f2301420e88a518822af462f947d01d22bdc0d080591a7629ac5348a6f12da25bc50c85df076e1a8424e81550269052e01780c7180a10744528c4125860c3c2e88c5f28fa03a425a805914d629a470d896d12de076c2f08d43076d027600380710012050c6028115188231ac017809d0296001c620807116f209ac60d870118ea218c5e982c590d628dc62f426b800e14a4017826b0c5a317c4358bd3070252e419780c90b8e3654868806e84d7228401781778136365204ec009180a22940178c8311863264a45886317a644fc0bb8b7910d62cfc62f89b30c5a29ac450916f013a31f20bbc02f0297031c9f2414380e2001c2008009114232f46418143193104560038071001231ac017811519064a649b4817718361c0463a826b00e200bc94f800716f2306c94c8abd063e222429488cb121e244462f8099160630140d0886317a644fc1b0890114d629bc53889b3143224fc8a8833d0d42404c2a7846b08ce0b140af81ad05ae052a0bbc009022a05dc038426baafa31420bbc007190600bc30f8d85019236548638ff8822b00244028176815b02b45e5407182560c7437d800925da01c4148800900e2001c5cc811518361c3c1354115800e00245cc8071063a4bb437d802f022a032449787b719061c24135411580ce00ba038c31d00124bb40178071064a40e408a4325818e0e540f48330822b001c0048c1b063a4bb40178071018e1bec5cc87210e1e320c63a89df223a497408a92a3045e216c490422fab2a587432985b6822b00bc03886fb000e002460d8b990e42320c18e92ed0e1e31d488e811513be01bc36688a6845b) (ReplayFast.packedGroup 6 0x17d465c81a90c0221a46508c93097e024a08fc11f134d06e627385ab0a4906a64348c9315ee32842fa9307097e173c06381a3908a2bca0bec263056609920a5c009108231420a0d3a90b5a16cc0d4800e826310bc854411b9bfe57ca089c08b010e06fa067d3d70226515a03dc79d00f6266406790431af63fe203dcfc90f3a01ec7fc90430982277c2008d17124901ee03d8fc9019e243406d407b8f3a420c03d8f390262033c02393910b7a130473b40cf819e002408d40cf8f3a410c0a0806d00d20fe415c82af2bb23bd425c80ce8283410c0048fc90f3a052c39581411bfa1b3c42284c10972314443f8a0b0c71052e004879d029605f477a80da82fb00247e486cb0346036a0b9c84518a1052e3ce8dfd06b22b2c3b78f39150e1faa0a0d0430f3a3f243958dfd0d9e130425c887f0b9a1aa431c8baa82374c643ce90831f922494392905d0fbe35ac3b68acb1cae0a6408d80ee826b100c821403d908a20fc43484bf175600f484e411b805e228491683f907f613044ef85c90d9e1b542e893150e5607b4318921a822316fc26080848183486c2e8409d86ca24247018fe4811b100c1ec407194e625e2023c7a71222277c9414025880206ca011cf61010100160048004802b047c51c8790800f507461b4005800e3144011937d2632001c0148c8b004a03ac0178c75008e14a43268665002a52a4a5d85f50ba212fc60d800518fa1f447dd8172800b001465640158c9a43dc64780148047001c0148c8b005e009429488890c9a199403893dd2afa232c011912d21ee33446ca8c7d290200f49858a69145e38c421991e70cf22492011c02f000e01c49ee957d119614a432686650caa04b40148c8b17da008c45083cf0802301408d9066804700bc29494bb0ba2129c003807127ba55f432681b90d52317c5f688cb18d6213c3328655025a00a4645802518ea2af40238777112e02343cb86db190624940a787c722be22ac5e9821b14d629a45368429024a089c50f8dff12de29141db85450d8a3bc440782a100450236017800700e24f74abe88970eee14a4a5d85d1094e19344658c6b0cca00a4645802518ea011c63e8eef14d6287c36281cf066501c6294802f0c9a199432a80070052322c01280eb008e030495788cb00e217342e886a9097e130462f8c1b011a1ddc3ce87a7261601145c28c82811b2c3c0b38da680e31954a5d8165021e072a012c0070a520094038800926324bb49ee872b0e4a3144936864d0636218c01e40718012218429480710182001c620814b16f2216c431808d19162f4c04e8c83028210040a188a1026a1cd45cc4071800e31040a58b79022200949be87290e56306c5cc886317a601c41b280dd008617d40038529015e04144b28807013227fa038d37d000e3104012817d10c61c940a58111005e216c0388d1b0ba105f601786cb0ba101c600380708297044401786370296001c012937d018e17449368c50829704440178631000e18dc31180e90c6a17d40128529018205f40a581c988021cd4450414b804a001c08885f5005e18dc31186350c6203a429480c102fa1cc442d8c8b124a278444e83cf07ee052c5f6417d983631045cc8757253248ec412886303910446017893d0012001c088886118810446003800902fa14a42ea822d15ee218c10583f7022108b6431800700122f4c0be822d07ee17545bc85290182009489694ad190609244aa81430e6a322c62f80e9173227fc1b28a0912da26e45358ced166e105c63e91c919960fb43d18a830ff64c6a124c00716f20504003858c845b001c0048529041706e462841f7810217320dcd4a9005d05f60038009004a4df43948c1b0e562e640dc8b790086257439280470a5200bc431886117a631041b280dd1b0a02bc064810522d225ac4b281f503f607dc21f8cd5100e0b9c67689ff099e3b2c0be866501d2133401d92690552028403681eb2a7242bc62841b9927a00ba0d8d51719a104a671b84e4824b236c7664111800e00bc51b92c323e2050c038c14116f10096004811126fa4c640038c8910c62f4c4308c4110b6322c294802f004a30148cc913f024a29ac4d9896d167e2de4192903925862e6460d939f01d20d7c0dc4025801204449be9319000e01c4430802f025206c4012820b097e12e404085cd049219240da816f0bee3142105c02f0d9e576c501806e804b0024003811126324df4294802f00d6130464785d118a252ec012864c836300bc92684c10da60cac2e84129805e031c9bc85d109824932088c071000e00244318bd310b6322c4308529005e02340608bb7022232f455c8d6f1906232c62f8099025240e460d859d03621b3c0dec8a10982100a0d8c8cb008e001c01787771ab21e7444b80c5036231f40b7851104da2fb2094cc5f190631046458b7915ee03744ff8d5112da2fb45359315166e414a088c071011a001c004886317a62184620885b191630140888b7910d605046b98c5e8223001c0048c050a5201c404680c1176e218c5e988611882216c645802f207212ac9cf8c5f013251f449b8c9514d6034c4d9896d0aa6177c0fa84cd05521be405d84e50f82174409684c10b86369c09d8bec811b001c00493dd10c62f4c4308c4110b6322c294802f011a04445bc809d0282320c39a81431102317c04c830f229e27fc064896d19a2)) (q (ReplayFast.packedGroup 6 0x3122012c02503b20acc1288c4e804b002462884af02e600240128d530676314a012c0250012314408080ab02e6311c0728bc7186a0024628840101b6293c6a6810310c6312a06dc00918a2210c0cb80da81cb002462881730156068c61a8c47012a314c0728be106760d347cb838d14d625b452989ff108621c45b68c2306ce07da1a6d2cf18a90cee0b98c470012314447689fb189d039604a8c53001231440b980ab034630d4623851d01ca3b8446588fb189e2e3462a8b3706ce3992055c0ab04a30dac05340e592223d0a055cc4f01560acc0ec40ab82e6311c0048c51189e23b41288759063e029c20080e5004a34cc19d8a5114ae293c5178cf91a9a45bc7f2841717c202ac1348d0d18923b845c693c3069900960538c5511f600921b5c911004b00246288841004a312219dc00918a2210c4388c2306d24a7c5b641d9989600240ec8c5084a321945e341d983b21c1462741d98012314462586ff0e1a0944624419782e6311c0048c510c320254438884518a621041be8bab06e6140a081c8d70b6103660cb80d9020505ce0048c511086002462880d1184605cc0ec8c550012314441f884118a6191462441e1981e0024628871d108221c4624883f03c2314a12acd7b237505ce12a8bf9001231441b7817283b307645e388630676052c624825517f2002462888d906d6312c3e3839f14ae293c6a688ab19f20e5c456439f981e0024628871d11b20e7641f8871108a314c0f08baa872f0cec62587c7072e0024628836b181e09545fc8427084a1a6452289bd0b260cd4127439786d6303c0048c5106761c74611814b189207645e3825517f223645c680c117560a449618a7f07021cac5b680c91896186c7318aa314ae20ec67c8d6124a630d41c9c61d24d10cee627814b189207645e3833b171a0b741ab433b989e052c624825517f2002462888d906d6303c61182270e4603045d592c316da398c5278d4d020209545fc800918a22364911833b11fe20ec625849b189907660048c5103b212ba1c7c06b0c6203142e98783098907660048c5101a20024628883f06d6303c0048c51071e1c7412a8bf908460d8c46c8c230d32314c9618b6d1cc6293c6a6916f189a1e7489681d8871f313c04a8c53018228dc5d5437586660cbc0f494d086e731240f48b8c83ef0c945c6401b803607da1b5c00918a200bc4209093189105ce0b98baa86c31e0c05d435983d212ba1abc0c117550d460c287d484ab0024628825501a10d3e627800918a21c141a6c86118950d2e48d8f230119095e1898256869316d439d8832860710d43f442df80123144391870d0e32303c625803d18910b46189838f09190ace402800918a213ac0048c510e3e1c745c68c0f071e0aca12ac00918a220fc0048c5118a612bc489802484a309345c641d999aa35340048c5105a20c0a031c06d00c625cc2e440e381c607da0b9c00918a20dec9618b6c81cb0024628860d0c32036e611937916d903060048172814f314c04ac009107e314201ec729125e00f404a879d097e39441a58d54812b00f434784bf1ca21ca46aa86330902019c05380db1aaa18d425f803d1ca212040608067208e1a3c26191fd01ca025476185850792216c68340db81b600f425f8e510d1e1ca424080c100ce3554319885b10c646cc07280a793aa029a072c03d0e5212fc36984e301ca08fc37c40db8e52355425f803d1ca21204319885b01b6029e053931881b700f4394892f097e0304033868f1aaa18cc84986d31baa02544ea8169113a0394492825504a2122a060c03d097e39443948348812b05b4033403d8e52355431984bf0da624bc01e87a7012a078c98c40958e5224bc01e87b7097e229c7e8403d90b6218c39490771aaa18cc49780c11ab212fc2e880c90f3a1ec431a804d01ca424c3698095124a4abc01e8c50812b03241d48acb02d221fc82383cb012a15045ca80da81831ca425f80c103b2229c64740e5a12612fc394892f01ca130c2bc954683b31ca425f86d303c624bc6ea85d12bde130c04040c18e52355431a804d097e1204369892f05be3f44565801903b2375406041d98e5235543199093097e24bc0ec834d0df2139c3ba434d8fe2551c37a8520869718cc98c4349925e1e9c42a9318868f1dcc3b794d30b0a2d1a1a2cc5d064a491a1a1c4490b8e1b521a0c4c124150cfe2c6947c86771e9c82e872503d61dc2120c8cb2475080e120842080ef2e3c5e48bad00ee315a0e1c203083e0cf205ec0bd038645fa181cb6d17c20da4484842922a20c0a16bc5970d3a0b5c2334329800a1d7a0d3c157034d0c9e03c89a6863b296450c8a4f1a9a326a187c37f0b6616b46548b5a85cf0c4c8b542c580da1a42159cd4b1ca212f492642a1877e157c249426d867e26bc08241a584da06920fdc7cf03f6402a136c12312fd09ae5ec8fae84cb167c03089f6827b04f4642421f838e087a12dc4a10d9d092620e822d800a334a075c0eb045a1e7466887a3019209242e884c500320214440424981924c6a10dc21b17d908b65c980ea841757045459033197a4c547d3879d19a21e8c7c480c9010a11e47538a83239103ae81980db206603ac0f694008363188c0d890331142172420184c1280106a606281a883db1e7436784c10269045e420811683530e6c1a741a390d2068c4348af71926) (ReplayFast.packedGroup 6 0x203c2a8881289df18c427744f9850e05d217cc4f905f10a463958290804b195401245278c9a0092291c651004914862fb80248a3b14e401241398272009209fc13f004905160a280248a2b14cc01245138d160092288c67d0049143e33c80248a1b19dc01245078a760092282c5310049140629e802489a314dc012442f8e0e1dec47387c30b3a20345208a2f000a3d920b1c80502c5001e268800683f710bc0fd44ff91be3efa1a2c44129ed0a461488344805b23c401644fd819e1fe2279c70f134513c6610830089df243c49844eda496081a275c4411cb1139e763834e811f18b404744dd8e7a137202ac35f163d00c63ff80548003000401844e391be1e02270c3f716c5137e46e8c9c840b237c10244dba5e20c020d4c635035106e639781b880f701ec01742d5920e0b5226cc3810a551356946830089a71e84b124295852a0c02268c8b90739133ea7d8300899b562406044cb965e0b82264ca8f03311316a03804889072c4c1034215995e0aca0b9c84517460dec5af817309862e920b9c4c51752085402b8bad005e4b9c1ec848317460dec5af88f11f3a094c1aa84c910c6543c80b8e85131e1cf420b90631bfa0d4c25c817289932cac4318bb0898f333401244c590ca094a10ac5d500ae068c7ce825303ea0854a8784c5174a1c2c4c144c597460dec5af84c3805e40e497344af8cae0092256cba7094b4af45d244a383ee210499b449d869a0e741288daf05c1125638286e4892703240f0448f90960aca004c00920550cfe004833e86eb00241ba411d80120472129c00904a501d6004807489130024a00448780121322074c00901d102660048098890300242c6421b8012086a0adc00902b500ee004803a88ff0024a45447980121a2223ac00911851186004899688bb00244ae44598012172a22bc0090e25114e004850c88a30024a0f444d8012479a224c0092b45111600484f0874b00241d24443801244fa220c009210d10f6004899488730024a3e442180124a0220fc00925c5103e004938087f30024a1940cf8012033a1f9c00926d10fa600493e687cf00249e643e380124bb21f0c00911d10f6e004922487b3002498c43d380124d521e4c009273d0f0e00493148783002491b43bf801240d21d9c00921850eae0048fd28753002458143a780122bda1d1c00907550e86004891e873f00245cc439d8012317a1cbc00915790dce0048c0486d700244924361801231f21acc009074d0d5e00483a8869f00245e9434d8012320a19dc00912390c76004892085c3002460d42df8012192216bc00918810b260048646856700245db42a180122de214fc00910cd0a3e004875484a3002463a422180121d32103c00918d507de0048c9883c317342e8861f23150766004924717a6249c602419780124c6416e92e4830b00246028cf7005d05ce0ee934882972114a4f8ba2828f002448f82a0823728b43af41198f8e046a087c96d051e081a084c41d1f7d040e4798acc8203010c14f40e5809200a6014802481b743dc01240d9828e009206ac5ff0e0e3eea068c0250012199408788a113ea1942060c11917d901260248c8a81570d842e640a78ba2112426086cd1ff1025e04b85a080831e543b792bd0eda395c954402586ae00945f0800918a2029c1fb802f16c612ba012c00918a200945fc80c1175601041bc837b171a2db40558e1b005d02ae0048c5101820d645d540a38d2a00ba020c00918a205cc62380c11756010430686150c32308c607951d16d90106020802e812b10741108461012e0a5c1da4091870643f42638b528083024404a8c53004a2fe40048c5102e6311c47880c11756010420e88a5154a21040688c4910e2293c52c8a5b063a353450c893f1c9e419c6c78f9920ee4a7c6078b6d0342004c23582d7059206b2048c09518a600945fc800918a205cc62388f101822eac020841d114a00bc4218841189202ac0688871149e296452d8d4d1b3224fc3c08e4f20ce3e6434d929f08ce11ac5b683cf07a60f5416482e112be268404880a281a3002462888411892061401786fb05be437c5c64091801231440b98c47004a2fe4478904320ee3134607916f2a9d01060048c51020203045d5814b189203445f0804121fa1ec42a18409079e31540048c5102e6311c0128bf911e22a940488b6d0c320dec06a801701b503560048c5102e6311c0128bf911e2210c4388c230df623d2048c0c11756052c62480d117c2010487e800918a20d040484017883229445278a5b12de335449f8dc5076a0edc2338465052e029400b404198aa38f4627800918a205cc623802517f223c40208b6d09fe2e341bc871f073a31540208b6d09fe2e340128bf9149e335406a8bc7154e216c62540d58012314434a8090808338f4627800918a205cc623802517f223c4552861906f606840728b8d03d20ccca6b9043015e2f1c6268a91083230d40818a57149e296452d8cf919aa366449f8eb31b8a042406c90dd08d607d406a804105d20d3c130872b0e86312c607820105823862081c00918a205cc623802517f223c442181e120ee308a072c02517f205cc623800918a2452420c80db90be2f1a068c0c11756052c62483f716c600ba012c00918a2009406840ab82e6311c0048c510c2a068c83b8c0e804b00246288101004a3134200814b2086))) (q (q (ReplayFast.packedGroup 6 0x20ca09dc7251fd23c5c0328935078e04ec47a40e1808e0c0429683d300c20f9c103839d06c21ddc128800901c20b5c2d88a6b13660f8c8378ee105420e7c0aa8587069d05560ff91e081c30944180877702aa0e7c07092bd05c1055612683e281c31c3c0708a2319f228bc536849b082e00141ec876504d23fea070ce0b016721941a7406589721b3a023c0610eee011c1f888a0808f01841b088a507ce081c3bb806504a2011c067803f808e0d3406088a1079e100420182b30982174436786d5015e1cac0e78863069e01d401f8fe480cb0d8403083e7040e1ddc032839d1132232c4508403098215147ea82e100fb0b5c074859a80cb01841f382070eee22842008403080a13042e885c9208e486c2918065047617ac16f406187ce0d841ef80b301c20944004839d06e60cfc2d18a71127e29bc50c8a6912de29ac4d982a10602081c452877700fa0cdc1d58061018248a41b592bd05c2228491684c11faa166c16b406186e61074180833f040e22941ce83970eee228444c83cf06d60edc1da8805257a09bc14e82e100c221941e4406182be15442c8806102aa0bc20afcb611036155c030407d86020cfc1b98207114a0e741cb8777069e110c0af80c1154e0e7c19282b304a6170c8cb936700fa0f440e191f3083602941008465076a1d6c44c836b100a4af403082fb05c215444d082c1030619b42bb415f914a110c180833f06e6081c1ce83970eee138491482b304a60dac03e91f3100a01842a1922e81c302cc15083df06020f9c10388a506c21ddc070922906d6043e4ef922e81c30dcc060815f05660f4420e803d067e22941ce83970eee2264450836b1d7e4174392887f1b4e41cc0b582d701d20f244318059069e094c5358a6914e2176c07080df136625bc49f80d3232e0ed41d286dd04e2089c087415f818e029a059c3df06020cfc1f38207114a0e741b0877701ee02cc15984e11132030422c836b02be09444ef8ff882bf081c2d38373083a06844e9849b07aa29bc1538a19204d02ce0af8373073a06841ef8301067e0d8445283e7040e0e5c1b684e30b42030427f91f507ba3d2c20b84430a7a218c5348a71001228bc2a5806101660584096800525220f322a5c5430b1a152a1eec3df06021684060836107ce081c0af84e306e60e5c2cf83dc89ff0d841f3820707be0c040af84e306e60e740d080f7067e0e5c4e489d11a9a286429e849b09fe09441ee803d0752409a29ec33f114a14f422144ff86da068427f85668b430d841b9836d073a068419f841d07a204242b3c9d305ae218412844e386e60db41ce81a1067e2294402836b245203044b8841d07a227444e98a1904a2281c01e82e082bf0f7c18088a50eee057c1b5889882bf0dcc1f3836107be057c159836d0aae0e740d08301067e170410383970eee20141ee856700c20a748fa89cb139228bc6a6800509c61d9412386628acf0dcc159836d073a068407b833f06c222940a781551142159c91684c113be174412890472436274c291802508863f742c18865037d159e15980c112e210742b389ca82bf155c1808373114a081c1ce877709c2030420e889906d6169c153815502be4112153c805072e168415380608b430dcc20e8207072e20142d3806116360a748e043df911a14b41f382070eee168415083df07c5168e24d8eef08460eaa1efd2bd05c22294444831d073a0c941ef839f04a20024387893b253e0b5a2d0c3610a5a0f9c10387770b420f8c2d3888f0b45169e07b837303b20ddc16e839e8b472294444831d07be09441b9839d03420cfc2d189d28b4b219416b43df807a1f541ef45a386e60e740d088a5067e110c2d186a114263534777853a8b472294221886501d1168607b92bd0751165e170803d04a10f7e7f489df0e4a165a1eec3dd07be01822cfc7770a861e14917830081230d04048459b8b6234c4882459783d608ba2c6c269245a0f122c4c77f0efa0172030c06114761e4a2c3c37f1f120a0c26085c9257a15d222cc5f508b235541d4457ba08e17442e68579897e15d643282de8ae714a429345559222279a1f3c6c107ce15522b4c9111131155636084510a6632f4360845103320d8424080490a661ddc1b9833f11420f3c2aa80c1083a144c128849b14d225bc23485d10b9a1464012812d07f111a602483730182107419f836104a2126c534896f079e15c42b785c90ad2148c2c185eb0cca17d4024841d06c2094424d8a71127e0e7416b81130446200c17086350542068458d846913560ddc174858f073e1d2441b456981820f3c09683b68a2701241b980c1083a22841e7833f0d820e742b685710a26148c096886105ae15a402c45138b0653cc02483730182107419f86c1073a144c16b805914e224fc2b980c7091115ce1e7837305422c6c43181d88ae3149ca5780248adf3fb474b93a50a4515b6024837311420f3c19f85d10b9a1464012812d0132030420e88af0ad329a42b3c96f07f114667f6855b211214642918ff91f16059c7524555a25a152642782b284470d841288009044616c22a2c6351b0d14f6432839d06c20b5c2d8853b90c6094229cc1a308c24b0c3fa453792b62e5c3918c188a670d841a68779040d14c692281cc8a5b0d843bd834c895b1b3c36a87431595112e5d682b30c1a1854256435f88960d3c1af839e8a57) (ReplayFast.packedGroup 6 0x5e633285268283218c050411f909a081a07fc8490331039e849802e804725d40cc80e7008e246c0508777117603fc12b8023087632a4238847b0b5a25e49d484510b0a05e408f4023808e246c3bb88990142219410e804704ae06bc48d80a10046003c185848d02820dfc1594023843a1ddc023845104ae06bc0e189750332039c48d88bb0142022c0a082b306fe4cec16891cd043e078c011835284af25d40cc80e7008e246c45d80ff01421ddc1a58451043a246c35d85ad195216cc248830b023d091e2c284ae843b25d40738047123602840cc821d048e1004187924d08a2130435d81af0ba234a429142478566066410e8777008e091c0468140848f3c74960421d81ce011c48d88bb01fd0506425830081cf011c48d877701ce226422840e7808e246c3bb88990052011c18081410df61cec39282510e7a091c1cf850d0092039c1708047014210ec18583890542010c1b0866512361ddc16b84611a723f5c2c780d3043a0d4c1bf848e848f011c0c4c5110a1e003a0a0c0a10eee011c48d814106021444007830b107a0c3c24741418b5a162c419411f9236228c180811f195216b44cf8283091d047e48d811f095e05040078541035e124435d882f04b5050648d85ad0b0a267caa9411f9236047c0d781392179047e48d800f0b5a267c03790cd21761d3c29340ff808e246c05083610eee10cc2aa8451060200a43c387850092039c08f816b250a0f1409f80ff00de0c4413c8141001e162c2c2852681ff062415985550602116c07f411f83120acc2aa830108b60fbc07fc247073e0a841b88805072e218c43280f904a20b5c170846109ae1c3c0218335144628a451580ff13c6264482884a70daa073c1f2811f05f9091e48d8256843b0c2c171883883871c9454b41898866246c1bf83eb1a4a12340f581e306160a347fd416b828a0f1a07ac50f0d6d039e29680471236039c1b083970eee1f040048725152e20d44198171062216cc123806f029e03d20b0c851056505461ad82a0817b199429140a1814200ba05bc50d025a148a050c34f008e0d841cb87770b820584170816b03120dcc05e8f1d0602054418f81c313be1c947f487d500ca23d40f1839f06be02040a780a122220dd492e82ab05ae11848dd82a112c203740608043016e106413641c382a21ddc0b58189017a0584128837305c20d3c104839f06be1c3c0ff802904a20d3c0248443001233f20a8c777008e02f478e81c2817b06241b9816b069e011c1b087770a5a0d341808abf0092110c23f916f14d626cc10e85c909823fe40b58777031214b4180804706c22afc024834d088611fc8b78a6b135a0d3c1b989b3043a17242608a71127e29a44b7877d0efe1b0415982530aa6173405788a105660e5c1e7922d08ce11941fc832305ee054405e421d8c3a18c416b82a109ea3cd4060912d056506260238777031214b41808201922622620c4c16b0402499c100877702d6062402385d90b9e07cc1ec42018eee05ac0c48e4102c20b841a780470c3a18c416b82a1040225e41288627073e09341ec42018c620a8430e82d7123608044ef82510c4e095c1cf41c3891e0c020c4c16b02c2011c3bb84c10bb20c0410e81c3069e18c4150861d05ae0b840c48fe904a2189c1cf8029053906262e384c10d960624188806f036a05bc07286cb04e204e454b418992363cec41a883d1d2e1a9c359849105ca003c0c484ae843b05ac2608047123605843bb826f043a0124160890505aa0a9c00786cb0fde20d2160c91b06220c2c0378683036a1ae2153c91b120a0b54222800f0fda124446486af25a50876260821d04a2246c170834f06c222940048271053a0e7c38781ff1f8e28ac67c89b914da1b4415382e700de0afc48d82c1035e06dc150836501da030413c8141001e207c39986b485cf06d4160c4910d72105c6cf42a792360c444178f7f036a1afa14ec91b05ce1cf41898d57009e32d4171826084e32294260891b0d9609c41898d5709ba32d41728f0c84e31b2c0e788a504a2130425c891b069e0d841cf870f03fe3f1c515899104e220d465a82e5092212340da81b711ea0d5a138c2e9062208cc03783550b7601d210ec4b90e4a3fa454b81af010e246c35c86bf1fee331c411831324be087437c426f808e05ac26082018bb20c040e1d24d091d05ae023877708a23c742994161808e1ddc316816108a2081c29989790b9212ec87e854882c3424c023415f821a17420aac32f066607a41d1404781ca011c01740e1914a48a41b5873d1d62038433284c71dde0c245348a2f02aa2284012922d0a5215643b2883704d20b941e6415581b2228425b922c81c31cf4758852301b2096c2934061873e22941a7844303fe0d3c1b9833f06be402a023c3e7040e0e741b0877700c2011c18083d30a5a0384060815504a2002495e816105c21bec39e815f073e0b5ca7180b282c3094418092bd05c205841cf83d90e1e23d47c4835502d60dfc1a7416b88523aba0b0c24d091d057e128893b0e1e212c1cf824d056505567f4815503c60f620aac72500ca277c06083d3073a218416b83d911ea4474040924d1f124a8c8e6835505422f6c1a740e1808e0c04296806107ce081c3bb80e110c204ec770848e827700f44ef872500ca218c1f78fe9027610dc21a86a5043a299c92f8ec508fa)) (q (ReplayFast.packedGroup 6 0xaf429385231a0657120b5c5070a4d058606487d50e56394426084b900de020410782ee82a748f4040415189a21dca08dc3550426442c1cf8365054103661f580d5001a0c0c0b5800e811b04fc03a8f7901b101d6280876c802b0234159884b011a00541298301122209b200ac01502a200bc81c8488802b02341ec8015073a094c08d8200802303542689095004a149c0c58010802b005401484c507b20234170834d023605440e182530d32236c2ce807503320f0c450840302a60d840d884d10eda0094125852682a703043ac87c5007e008c22b8ecc824b236c72f4075811a058200ac029098a0f64046834d04a609cc4658913073a005406083f10236228200ac08d05c2167412887c70e0e22240e182b3072e01d4113825308b610a47ef812514d629a4536802313fa37fc4b78a450eb203ac7788daf0546075426483bb076a182c0a98321002a196483d85c4802b0a0419c801484e70f64136c11b1131077631892b70b91075676688130546008c16181d50eb21bac13a411d83ba083cab740d7a9d6003c288852681ab1fc4136408d8912023403a81c306ba00a45dd80d50e7a1cac80b40d5805e02340e1835d0052094c06a901503da0f6206ac11b00ea02343e08253062620d448883d8811b21bc01783d90236094c2b4811b02a2094c0468489037a3f52046c2730996070c1ae80291776197446a8a890236054407b825308b62ea43028489011a2eb402b859d01aa22ac5d88a6b14da29bc03d896d148a286408e847705461a8c82b859901ad023631885c90982023208dc11b091105460e1867b02a20aca0c6c5930f9a389c0c640d19fca22ac06880c084e315842dc411b8052046a137d039005d046e4a0827104de046c1a681c30d32033c262811d008a1ddc00283d9045a1d7c2148a33018229b40688de6823709bc1388699019e1ddc0e1835d0cba09cc265871d0b3a0f643ce811d202a2034002811a84e7130c33d42718386094c139835d04e22eb2139c39d04a609c66b783d884df1e9c1ec426d8a0e1db212dd0430a4e13442014257827e148a123c5070457143c293421da4d2031488842158cde19b4454881305460b1c19382f883cf134429341c3869e21145cf40b18e121c141cf4001908a00f4023839706c2008c128834d05420b5c1cf80490f861c2484983a7019e0e74074807f0b6224e477e8a6b03f207f411589691bfe4f5400080b080ef0d3438487c300920b5c15083a7019e0e74074807f0b6224e477e8a6b03f207f4033c22b12d237fc08293d50001011e01e84bf0e8641dc023909300ce08ec36987770f6221fc03b836104a20d3407487c303864b3c0678049035e4c2a0e1c02902830dac44e407780ee12fc3a18cb1007a41dc81c9093074e211401480a1819e028203bc03d20ee40e40238743097e32c411d87b10eee424c11386c1028219ec0b98337259e033c4228f9f17622ecc5dd8ba900ee16c40d7ca69033b0014aac4141807a41dc81c804700ce1d0c25f8cb1208e08ec3bb909306c209441a682b305420b5c1ce87c306da0dcc96780cf009216c45348a2f0ebe14a401240a1842a2ec45d98bbb17522eb455b8870808f0eb41ec40238eee011c05080230a6614b4180897503322afc0248d6f114211fc431814110ca09446b78373008a0d841a682d721260b843838d4109ae33e453a8a6d083a4c2c0608665245a0fec29385230a0a14540a287d901b20c3400741418eee011c05080230a6614b4180897503320d8443188a1079e2afc6b7847f06e60124022886505ae0d341cf82f704a21c243bb8abf00920e5c84982e1051e350426b84ab145633e453a82a1127e29b42128427028211b40c68183033a16220d6c08101360e1413b926882830ddc1b883730a6a0aca011c0a110ca1ddc0238023028206bc0d681c30332039416b825121260b843328f1d06020d841b9800911a63bbc5358dff066a079c1cf41c38eee087402341ad82820d843bb8047004606bc78e83010f0e09441b981c31196240c0248009048e0e7c12b802f01820b5c84982e109ae1c3c0d6826c84af0b5c1288e4f14d637fc19a80e705c1091e3bb830103cf1cf442590df0565070e0a083610eee011c0508023035e3c74180878704ae079c06080e505ae09441b9800911a6393c5358dff10960accb09839f066a070c17041e784ae0b5c78e836104a200a402483bf0012091c12d83610a4e079c31885c90d6a16b474b41e78a4604fc29382e109ae50dc13686fb0e1e1b5c1cf81e703ba01bc28a81c084b70b5c17084d704da096c23c82c9103a1ad42d6844d078d09b637190111446105c51783c5270a149a123c5b50e760d2435d86b5107a23e431d82d9103a091c007425785ae3c741288257005201241df800904da135c17085b506921aec35a88f90c7649c2136c2d706020dcc1b081ad0df6149c291816704da09bc037841504120b12137c06d056a3cec2a0426d8a2a1284a8f806e84b71bec849806505c21c3c1cf8eb10383036429141ad81821b8c8088a2319f210942138a2f14da2aec42481ad0a4e148c0cc89850a52059c3b282730382036428a86431705095e16b8f1d06c209441d7840d043a066484982dd05c20e7c26b870f00520dcc02483bf083a404210ecf1d10920c020e1c2090b6a1cec88e9594835f011c22887771e39) (q (ReplayFast.packedGroup 6 0x23c1ce41d1883a52cc02c41bb818e01ca04bc029206e025c26885710495025e0608049083a0e7443282d705c2218c4c782508123029c0018091012e228436d90430f4a1e8c0648333065e0e040f780192249025e81b885f06d502463cb88a0800702449618373014e0244150809700060fdc060802900460d841b98049008a09220d8d0fd07ee1ec426080df83761742001c00323e20124022802306c200dc10391f1009201141b0834d01be0e7c76d8c251482105c51795852391037e1c0829d065d00de12480c0800747c40248045069a008cb099093073e0b843908deb1486000c6e781cf006e072a04bca3701230d84053839d012e031c1188695012241cc87e820701d201cc17080df069a11d442f8177824a012206fd2990f5a15b204bc09705420e741b9811501be0fdc072814f81820f3c1a68045083a2c6c4e589c912de35340d888b081bf00a40a0809785420e741b981152532012406f8097079e0fdc87e80c1218e107458d8fbd05ad025e06f8203040e13dc94c8049100a0e741b982a103420d84053839711421ebc6ca814f01920ccc1978381073e07bc541801903c20b5c07483a7012e05dc0604097a0ce29ac5368a6f12da074450c854f0d463b0404b4177827e0f2a06fc361253201241ce83730542068408a80df079e0fdc87e80c10f5a10744e9825113be144c10340df85c2080c10380df05ae0b7c0bb929900920e74111912d0a25037e10180a711421ebc6ca80c909260ccc19780191a09029e06f92c3041a037c053862d00360b04161c4070812023a160c6db01920ccc19781db0745029e106903701be029c13b829781921b6c1fb90fd050313442b842778b9a174435490890a4d037e06f820d206e00a41b540df841a1d641b9811511fe4a643cb8049088609dc063839d069e44b4450907301820f3c16b8b4304d629ac5348a7101be26cc4b7893f067a3b641da846708ca07140cf82971a3d09de94c84430092083447f839d0f2e0dcc08a82a1225a3fe445080c1079e2c6c4e5896f076e04b42688024841b03940118361069e0dcc211820d146e0dcc1a7839d04ee0b5c43582a1014e48ec14087af1b2a225ca8e82b5818e24f42e8918b00321c540f7952a85030dcc1a7839d04ee0b5c43582a1018e22940538207225a3fe403982e10a26088a13bc373069e108c011836110c20976004822c814f029c27080c91ab23fe445084c1037508461b08023041b011411642038f4e3fe405388a100d601b41958f7e822b0454432827683cb22740dfcd9506d504561aa8277022a06fc101821103ca083411c82c0841b013c16f843d01c603c4260820d03b6136412e8863044220b444c426385be17320dfc1e5042209dc1aa8c0b018e08c434a929f04c6076c2e8855b096a4d24272817f024208fc1a9885f1c220bac0df852684c7079408a8341030a0de44208b9080e712ec0394211a5860454101821103d20ad41bd93c884230794035806d06aa09dc08a8203011e0b0c51b886304221ec41a192688423013c110828104c608448a642b5822a080c0f482b48587045413b83550d2a0cb410181e905834f241bd82b590822dc20f2c11504ee0d5487e8695065e0cb4064806f03ca080a153c0c91b29045613b885f022a0cfc146ca3708fd0a06027822104cd045613b8373022a02441508377073e29fc0f4961301923df487e411586e609dc1408115073e0ddc15080c70d2a18d418341158502081c13b8355051a00a443182a70192023c03782ab06d61eb408a88a1225a134423442ab913a340c1fb8570854f0cbc2e884bb21f90a06014827705021692151c51501010a3620395ac850301242ea820706e60d5414080c9018e0a841bb839f051a28dc1a6829d018215c420e852919c20d8436d84d121f90a7606483f724a644b444e815300de157425a928f0a4d0a3606382df087a42242b8802524a600e489642818baa0d5419785cd0ba20fdc87e90890ac60094293889903161aa41b58b870eda15b213bc1d917ce031c94f951d258617448448241050200a40248277258a0092140cbe704f10906120845284f309e40c2427786aa0764140827325864a7c0638be704ee09e41a780e9120229a44b780c122160f3c87e8ed9025a174425a833103b61392140c3f7221509e61b182f484ef4f241b9427386be32ac1b9426da58654741b5843d1132158c4f0411b866e0054200811b1141094e1259047004a148c2ad928e849717342e886a90ab6149a10cc845004506f60de8e4484031ee40e1c06f0b9a05b4450403f997a070c10092cf0f62033c02483c300f600fc1b04201997a0d340e18207005201242a282e108ea07741b0812501d202642ad8fd483bb01b403586db19a20fc400841c3922606dc0ee41b1879e1a6445286650cd2149c29181b1025a0dac20084030ab617448238fd502bb0edc5ef41399586070c09c8403115e22b402c86650a4e1344a40886102b904e65618139115d075645086db0f4604fc06d85830606160209ccac30cca19a42938523027205940ae8ac310c255a20aec15d22de30f20b2c6db2086059414941399142148c2938ac303aa1b6c82187a50a0e14043b3813902ca148401c800f0ba207842858517276a086437c41d58a522b0cab4803d10c24c440ae8ce11879070e56188a506d634840d8c899113a) (ReplayFast.packedGroup 6 0x3afc3ce8a810c62005492e81c3017609fc422876f174a2ea43e086050a3e029e6a78090812b422c29340938c620e3c3c18cbb0db63344049922c80c71b6c916863101560a24031409389a2092c8df80ba810f005c3188031026e025a01cc5b51ad2436200bc0170033000c8498488802f005c48780031a7e122200bc003002e110c024801900060acc1a7834d05420dcc16b8f35136226cc4b78a6b22de0d8401890430f3a0f3c01080c1076a48fc72740178006005400c84610122293c6a68cd5002e00e4821879d0042021c7af851f0cca1f04291876f02ce0abc20540398006005400c84610122293c66a8d4d007200840438f5f0cca148c2939047052500e600b8003002a00642308091149e33546a6889d0db600e40438f5f0cca148c0b285268073036c09f9089251e148a00bc003002a0064230809114a225bc527803100720f3c01087630116356444c8071025a005c0ae4091908a21c40c88bb4802f1d8c6a68cd5010e06fc8b78016811705b40b381170ba100e60188003009e0d6444e88a104a61ecc03890470072174435484b90d8e1b34293854101160c64133884508bd01c62918117251d00c60018488804348b41298d0321f242140124019a22214348238522802f2ecc5ba8bcf1902037445f9570800700a4001828d0481000e0148185003243f401880170042000c1c18c0b0062006487e929f0376031c0d8840907ee09b402985d10f5a146408b852702fe37bc0898ebd02420d4c11f80508007006487e80310006005e81b836b0f461344293802503162a4c3b64003803243f401081bb00064a7c01883c9018e06c42a183f7079e045413680530ba21eb428c8117096a157c293818b0cca17a45c38017014e21c437d828b106e299c11e8dbc802f1d8c5278d4d01223d7c5628bd7002e2fc2018c01921fa00840638070804300a4018801921fa008486381b107ee0f3c0018115030a21041f98b7118ae30e40e88be4804300844328031003243f41fb82df00a7025c14085cc806300641618a37004200640d88003022a11d4029846110e2295c67c80308113321c20e8bea806300640d880030062218c4208eb509d9014e432802180520224010903706d6006487e840909a2149c012818b00a5022601080310031021e6048b7d010e2f5a018d0fd07ee13442b880708043006487e81b1000600c40448115000600641fb90fd036200c40568543079e218445b83a9014e29646cc802114b624fc5278d4d14a225bc3b18093012a307c604802d16f902564568e67025e1194233819f012902b616f809781ea1732044d0c7015900c600c82c3146e00c2043cbf109ea3112018c01907ee1d8c87e81b1079e000c08a84750062021c30e85c90abe0fcc04495690cca29c435b893f032a119c0c2408788ea11844388a4f1a9a21040d5403190c2006487e81b108ea0fdc3b183cf000604542308871149e296c66a893f00e203d42b882ab021a00c4354851509ce148c040833d1a5207d4043853080e317441258fa2806343f41fb810d01ea15c415586a90a2a148c0408d291062021c92240198052006436d80c911421e5c81b807100620daa00cc02900325474038401980e2006401880970006045444e88a1028217342e8836b104a2064258850b0666045c09f852103b6071c37c8179250e21045278c67292e4e746324117804a3fb429140318c5a173200cc0710062032400c861f022e03d20bcd1b510e2027e42084828063032403880190c3e006c83a90c700de187c28680f500623684293809f03023a5a00cc0c9003205060a08d95114105d609c815a815b21041f98b71015a30e208bc1e522590066038862d003203d62b8856f0b910066038862d0036032400c808f006309f46d08175103a16a407a4019822a000c8968cbf244601c4316801b0192023c00c806d03be09f40188a4d011615049dd852703ee199408b928710e2353c7fa4091915e318a038c02900e2410c45090370f2e0dac36d80c904ed01c6014807081130fa40448a6b14a606ca044d0671ffe22aa038c07110ca228444e80710d2a022413182a706d502264508cbf07e601c400181150d2a11844508cbf146e11d44388a4f1a9a294451782ff0eee227404881792316174494785710102148c2ae9191011215020bcc1790a4e00940c590cc82f314a443194812ad21d7ca474091914232fc51b82ff113a02448c5928f0a4e34248e48863082e55a2048c8a1197e28dc17f889d0032438404881750fb20ac429386a90071024628e822a80e302440388185000604544508a37197e0bfc96183f308ea11844388a4f1a9a33548bb86650a4e34240bc41bf890a2faa0bcc1790f1606fc8b795d2837f2ddc59f8bd082f330f45e28c3f084645ba048c071012e228444e836b1b2a032413187af056901c6001809102f201c494341b390e221045b8861b182501c6001929f02f218742e49111019201c402788a101e2462c100801905760adc43083db044209840fa82250946022c043866504e248c20bcd1110192072a048c003253e025c1d48115113a22841b580911b2a4224430928701b6029c5278d4d02f23d9a053c8b710e1025e0d9820306d502462e885c9019218740df4003822a0dcc053800301220fdc87e8097005243f40dd82a1218e0b5c1fb80c10812101c1e7804903a2))))) (q (q (q (ReplayFast.packedGroup 6 0xc1f88523010e228203dc07b10c252040a08015044e025406d80cf0006116c83b83a90486024452b8a4f148a353409c81491bce08542ce80ca82932ecc10c8cd68283036c7c6407b812a01ec0178003014741dc07540959182000c2448401012a028c0a4809501b6033c0a084871082120c5b88c6717220df44388a4f1a9a379c43293108283052404a800309120dfc8af840101b6033c4208eb518ce218c0fb88652622379c536802f148a02140a981410a2a15c20a4c489012a050e001915f080200bc06486da8283000c1c383f1086614bc773848b05d205244074095812a1224648812f800610049bc41218006072407541198156188c04b41158b3a0852089c4c7021902564608115012a3e1424380db019e21045e5848317ca21c42148a4f1546353463281131eb9045646082f5017a02547c2848701b6033c4208c6709062e444388a57149e33e46a693c31bce3194089c861262104360b58523028a003a04ac0951921027e293852301f651ba04ac0db013e0252055c0db019e325c08683bd0156544204ac0950912043e001810903920a7a084c003218e021205ec00307e2075412b86da812b000c05e80eb10c20252055c4290271025606d82df012a172405585cc812b036c16f800307e2075404a40bd891211d406d80cf118202f44208aef10e102f623a822701b6033c001845b14a2295c5278a2f148a35340848c970356043409c8215017a3f12086c4fd17c504265278d4d14ae291400180cf078607243bb94810176058a07ac429045903867f28b9e81bf000c20082a481b702b401740cd9516000a05ecde719f619942b940bb9bce45bc33284170a4e0fb4b1340b78286000a056c00312263d0c54588991ade227415e9627080615c43f0409387022802046c66503cd01f622188ac8007000c01740618a2a159202cc1450a22148a016c52b005900de531800e80631484291402d84ca204a00bd207019a4382001c029002e000c23f88ff0871005e0148003087211fc78e800308fe365400188cb01162272001c0290062005c001802d0f3a3f2495e836a805b00b40188003007a01241b9802306c2002401b80310006005c914841306d5000e001802d05660dcc03e80c107a2005c01880591f920dac3ce8049015a410c1288ebf01be12e4046809310ca0e7c1288373083a112403080b393621f044b7924081271e7439e84dd1bfa3ac429095f70a46395c14c84c6811b0124060841d05c20e744c782d680fb005c0468059805a01241b9802306c201f4060841d04ba01f402c802d0092005c1ce800305660dcc0188097015a188c1b582a1113a0db40a74059805a01241b9807d0182107400182b307a2005c1ce803105ae01640848a69054225bc1fc812d022e286a03ec02d00920b8400b803124520dac3d380b7002e00c40168251001201f41b0800305660dcc070839f0e1e378c059407d86c201f41ce402d80520614422802c80af04b405e402d81b6005c018809300061e9c22580bb11420f3c01684bf02be066a016cbbb174210745d88bad02e62e943858871005a293c5af8d4d28ea199402b85230a4e188c8398d29030e03ec2f940db802e00c404980030f4e112c05d8bb102e602347cf84a517761c2c4388a57149e33e46a69217115a2ea443289ce812702ec00180170062056c1b580931f9248a4023884502e62ed45d88b23174210745518865034502ee018803d012602b405bc0310f4e043a056c7250f4e019482e89df007a22846d382b90116059c0e18a990fbe148c2f482370df1024e00180170062056c1b59229294210744228003002e05cc5d28bad0c2a029c0ba408d99760dac3cb88a1245a0226268802500e302340a28a928073083c37c402185be411c08b85c8803304fc08b85d10b92031416f4017802e217c00c84ef003200e46b980208073243c31680388043006401090892446000c01290b91e3a059c3d7840a804300642e890b91d2a3c7200cc01710ca0064001807100920dcc00b802101820b5c1a682e1011229ac431811904a102261a68a3d0f8e14ea010c48901260082038c031002e01c43188a8124ba30bc2e480bb018a1b1c36583c124d2073415788a080e3000c23080ad149e35340388088815b052c048408980064ca2038c017006202b40388fc910c6000c12990430f3a013c2308a0d0cca148c0b38da700de1bec14782af068e1dbcac087c106aa22b404894132a3202245fb8d491805022672780891a922f7a056c46100e2005c0018863265202b45358dff14a642049c6836f012102b623094811bba061472784cc80e300c403880938c6204da038c031000600869148021208622840388087827e356200bc029002d018e0438360802f006400b84ef002e000c03183730886012415982110126030405682d720e6031436d8cd108160abc3b787c1016e170a056c00300c60acc1b98017088601241a78211012603041a682e1015a000c8218ebf0f3a2a0436083d10c62005492e8c2f038602bc05d86fb04fe1dbc3e0851f201629ac5348a71135a37fc4b7893f06460ed48348d4103ad02b6318925d0b9202ae8448570812718c409b8092810f008c1164063802e18c400180ab20e6031404386db19a2018c75f840b055e29dc2dc850d0d6e496429140ab80064ca400b8631010e00c409b80032086) (ReplayFast.packedGroup 6 0x49e0008dd4824b000427541218002136a08fc0010881046e00082ca823300040bd411580024d4a087c00127dd042e000812a8213000421040eb8002107a072c001081d0386000944281bf0004a2840db8002528a06ac00125c903460009492819f00041ec40cd800211ca065c00107a5031600083be817f000456040bd80020e8205dc00118fd02de000833a815b000418e40ab80022f52053c0010601028e0008c06813b00045bd4099800230c204bc001190902560008c7681230004630408d80023232044c001183902160008c4280f70004208407780022e6a038c00117dd014e3cc8088809b00541e3949d0606131c28384ae8097187428688bb2346219404f404781aa33d201fc76f0ffa20d416983148067042c8be40198e5e18b401994c3009a1a940dc8ee30616003a00ac13f1e4201c2001c5270a020702000c003000235bc00080b709110006001803f005e012c65e800117ce04bc150801501d2023404c82971ff214040f04015807e00bc0238003009632f40008049019e082c0608019069e3d7453589b317ce005410d8429073e0d94676886105ad012e01f802f17ce00fc01780470006100400c801501561b84000834d090e22841a7802306c201243e29379022a0a8402581af0175012e1b08015073e030404b809d0c3e0b5a023c003197a024201fc03f090200bc244807b091200fc024802f073a00541cf8019069e008c1b080ab069a033c02280d114d629b46ff8a452786387c2cb403f8156000200cc0ab0002011c1b08023007e024402480cf0032000c28181eb22be02bc1bf8401002a0e7c1a6886310ca228412880e90f6202c449c80bf1dfa08a403b4047807e00643e98002807f00a400c8001073a00fc02382d7000201241b08023008a00541cf834d005e0ca451790771482387c17040478002012401f8361004601141ce834d035e2cda01fc0a3003300a40008207073a0d34024801906c2012c59b85a48033050c244401581560004072802f007e229404a800105ae032c1b0804705c2014c042825106a200541a7872b008a008c1a68003015a06f41ce80cf01a235642ce8a6b14da00644d98a450182025c076881105be07d4174839b018a020c12f4085800214ea029c001069a17bc80480ad073900fe0008053007e217c024403f80a6000401f8251040e025416b834d00061f1c01780a706c200142448cfb0a0602145188a3303b637fc53680e329f22cdc170862d0739029e0178001007e229410380950006029c05e87a3010a122205ec0031142100c26881e7097615942be949480a7000402980e481230004240405380020d340298361040e025416b802f015a036c1ce40538002039404a8001040e00fc0538003005e033431a81a9017a014c04840cd812a000c54580e91f4e232c452834f05ae0a8406e80bd021e03046a882b2814f000412882d7069a000c17080eb033203341ce80e9095100fe431800101ca000410380a7007e0d841ce809505ae0d3406dcb37009729a4517800519f500fe06d873700020d3c053839d0006216c02480cf005e037c1cd804b007e18d40d48cd100de15fc0be86f70a49037e1ce809505ae000c15080dd017a046c13580c081b7000404a80a701d20e74103834d08ea0b8406d8361005205da06dc02f02421222053c0a7091102ae65e8002812b000c65e809501be025400084810156033c02480db00460d84022802f01c207dc08481158002081c1ce834d05c204546e98099148214a45178cfa81c3038404a4115840e0d341708475024903860e4800281b7025400180db10c2042407540db80020664000811e815702dc04a40a78006244c0934095800602546b78488812b00a4432802f00020d3c2448049012a01141b08023019e0e741a6804705c2218412887071ba628fc6a680d0814701ec0174095805e01ec2444001805200bc0008be70129000600083f2808f032c02340a18972148204ac0012651024620186da8043218416f4001812a00840004087864a00ba000c02f0002025481c808710ca036c03d8863108a4e82043c09500f6036c0008087012e17d40678015014e0462043c3c3026e3564311801880f7000c065904308061304268831a80432f9c0174001805e02545f38000800f00f42ba40018042001c04a80db019e021c04b807b0a9a0244a4080a10cca22ac5358a53014612fc83a80008143148c82385790ba10246431800680f7036c04a800700f6021e001857b0a5d01ee06d8021012a011c0038575012d0086003809500061e740658be700422b2c0a881348043000c81f84bf10c603aa003c02f012a2f9c975802f012a2f9c0038f85012a036c03d8087004200060d1803d00020282010c08700f6036c16f80210b99021e03d80071f0a025406d80cf10c2520422c90770a6e024452b8a4f148a33e46a681491bce199404391c3108a0382051c3a9012101ee04a80db00061e7403d80a301d612fc256876f1eb6096a051c095000607b406d872905be02f4029813480f7025400180a3012a000c82181dd0805001e04a80df005e04e406d807b034600541138095019e000c22d80470122295c5278a4519f235340558a470e3a0504a408d810292001c08a8de68283025402380db000606f400c8d588273025401780cb8f3a000c11d81bd01d501ee03d802e810f)) (q (ReplayFast.packedGroup 6 0x132003c029000d003e29f80ce800f003c0038071005e033c0078007010e07641aa810b03d229fc11c961302362e0c064804f0102091403d4007805e03340078007107e02d2003c0cf019a016c0078355018e01cc028814d01aa05cc198925b03d620fc09b813d012a033c00384c12545053606781b71d0d01ce06780c726f201cc92640cd805e033c066800f0522042a066c02f019a0534007815301e34b0c06740cd805e033c0859613249a0ffc0a6805b2126060426080f1030e18743bb80cd290220fc01b80bb02b70674511414d829a0494085414d801e021c0a68153907e036a0a6c0cf010e016c05b814d0216584c034924d10ca0b7c01780f1898203c40c3414d819e08e40854087819e021c08541479a2a033a09bc07706ce02aa06dc0ab06d2027205ac07706fa027202dc05b016a036c01740ed81460d8c05540db819e003c0ec8cab064a09e205ac05b001e056c038c83f00bf028c1bc807680b7003c41f805b013a0df41b4807702b602aa02dc0cf107e003c02d80ab06ce01dc126810a80b7003c1aa805b005e21940bf810a8037033c316801b0b92173425d939a80b7033c187891b036e02d40c486ba8097246c02540198e763baa007c029001e006402d8109107e03140a3810a8033016c08480c501ca003c00c802e80b700a441f8071001e02340a98097026e02240a680db01561c740468861010a18144388a51149e25bc6a68cd523c610ac0b2916f01da3ebc091807912ee266c02d81c504ea0a6c02f881682a7042c09b802f019e003c077872501a2277c03780c90ba212e408b808b1bd10536431800e828f008404c4137907e042c007803d0133210c04c4135815a1a1411741178a42045a092c0cf0e561652008c0cf11ea0044097806f02ea09fc378838481c7033c501910e800f033c01480b700d20a0c07185d1018e001a013c0cf00224934092812f02ea37a437880c9004e0e12097c0cf03e61742092c0cf0da2019426981e30102218495182628043033c4ef924d0e4a034403780c91bd205bc19785cd07220082077c72501a21f7c6b58ff320c608dc0778861093e1be2087c0cf0c3a4a7c88881470b910046036801081a344740674019819e00641098cea801f00a4007409f819e584c99d91cd051e078c0328080805b4a84067400f819e042c04f80c5107e0254038808d01a2003c0a58097024a1c145518a6b14da29c401785f51bfe294c522893f092a1b8c01683251aaa064a016c0970e0a028c05f8077026e26f494d82f703fa47cc2b584fb07aa0534016400f819e20fc04a809f021600bc0a9800f0e161c340448077212641dc53e8142801f033c41f8153015600bc046809f01a201c404a80c50216003c08780bb0a3e0e2c1168a6b00ee1ddc529832503e2064a007c0cf02a600bc41f808d013e034404a80c502162d9469a92bd025e022409a89b3137229ac52d800f0321054e067802f107e023404f80d1014601c404a80c502160b7403b870d02e2043c05d8e4f202229ac52988710bea085c432815282e3033c04a82dd00ee1c344028b6510ca4af4042808902a614e44c78e3b2032024452b8a4f258610fc67c8d4d013a0b3c0b282ac80eb033c96181e9047229fc36a85c7028d00c640e86ba801f14342ea86990a3e3d7c6c787c10fba01d43b7876d049e13442838171001e0a1413d803100dd00fe3b7876d007e4aa439d8e5683270224731809c813f00bc067883f012a064c04b870502120234085819721260224961809d013e398c1d98a57154633e406d8181006d065e41f8193012e023404a810b032a036c551813902e600020cac0cf016e025404b8705029604240468069050613042e485f510e2293c6a688ab10ca04520c9c83f00e2042c01780cf012a093403b870d011a05dc0558547071626e405d8a5b16ca4af4044819102f20a7a0c8c0e5130e02420c0c0cf06fe3e240c5828282ef06040bb817e83171304036879f011e061e06788f50daa07a41474061819e13042e885c9125e1f2428d8061010105be05081850f6e05bc0bac0cf098212e4365817482df033c36a85d103e602042d985152191028606781b507fe03240b785d11bd202820c2c399019d0606067830f06fe3e243db828309821f242b282a30ba105ee067817b050505fe067837f1f121edc14184c1257a10f20bec5010a4101a6067837f00d20ffcab59613062d05ee036910f09a242520bcc0cf0c3a026c934806d05060ff40f5891b0f6e0c445c182bf05b64c6c0d686811a2627a4496917c822304440674177819e05cc1bf8f890f6e161a0bac081263505ce94f80ce8037033c316801a81af1e7c268824701ad00ae01591fe82db00a4084416b8326426202cc059048e003a0b4d093013d0596339842d115d03ee6aa8088806f02540448085021e485a019c033006e0a7a019d09310ca1874888850d013e05942938169043a03ec4f880330be5027e432861d0a1a027a0b4c7b702d2209a0b2c61d0a1a30b404f41638fbe00fa0afc0e5012a045477780ba806f016400a8247006d057602c82470fe6003c1818ce88003000426a415b8002065a0a3c001028d04f6000813c82a7000496a414f800254b20a5c0011a31052600084f0828700044054141800227b209cc001052904de0008344826b0004847412f8002533a095c001099d) (ReplayFast.packedGroup 6 0x10741eb801705ae042c12887c100121e540de876f0eda4af41cf826909a20b84097870f09ae129c00d80f10542118482889dd13b625bc1d880570771006e0568040803300bc085805f002f00bc00080490216005c00d808700120d840628251003a0e7c432807d069e29ac6ff80191f8d006e0008017018a0dcc02480c1083a006c1b0802304b9006e00380010092005c1b980c1083a0f5c062810b04a21e540de8865073e0d3c139844903fe02cc8054017805e0004085819d073e01241288177009605cc1a7839d01ca0a840ff8005002e03040268361004600243af8a311bfe1b9400cc70f20ee0b8200bc001021606741cf836504a207fc22d8049100a10a419e900b136a26cc00487db0fba35c45358795228e4af403c82e1134e1c3c0804007814e0006003801900021bec01b883f0036025c095871f0e3a01dc044813700e604a40278563002e05d200dc0370216006c02980bd005d014e4318036803700dc085801b005d005e0b284b300a6049c00b4053800e01cc01b818f0252158c0ba81b500021bec08e8196809f001c0398037031e04a42b18175003200f40278160806f042c0008007107e0254382870d012e01dc00e8098806b12fc2e8802b81920612000c0290001002e0b280c303150006017883f011a006404e810b0002117400580ab01b600ac05180c510e2293c66a8861167e0212015c83f0032002c06d80ab0216000401e808908ba1704046809d017e1b04003813500ee010c00d8097021221c452b8a4f14b2291421f8d4d1b3204c401580350176053c6f382f30b3205ac0c1812313ae017450784990cea022404e80770086041c0ab8148806b001c09a803d00320274430808501ba05740a482df015e173200dc007026a02e439289df01a201bc43080c90276020c06a400b90c6000641f808d0032027408580950016028c1bd801b012e00040a08aa30bea186c07d4001806a006c00c883f013a002c051837b018a042c000909302d2022411a80de800320fc01a8019013a002c051837b018a02340008871149e3534432815e806b20fc00d814b00160314051808d00320274085800710ca02149098a4f1a9a22ac02c81148037001c085801d107e002c0518095011a006c0558035017603847008efa806b0064003805500e2050a00dc0070216002c062883f0146023400c809d002a2194042921314ae293c67c8d4d006e424c0af400b907e0234085800b019604240bc805e8017033441f80190216001c09a80b5011a027400d800b01c233e452b81191cc6000484980888017001c02881130015006e00c8007026a02d405c81950236054c00d807b00a649a404f86ab0d5200d2066c83f0032042c0038135016a02340bb805f00aa05e40708001196d02f600c80070e4a00744ef80d10746059403780c9019902a639281bd0f2a01c4056816281230594048407b8172054c0d5819b035e4a1403d80a90a2a149a048c3c7078a04fc75d405981ae059402c40878f2a44c4089406d8c3a026c1c9405380da021c0a8401d80e61cf40e0801d0f6e03240ba4015802a01c402980ad008206242238a9280bf05dc14f400b800e04d414f800700a202e400c819b023610cc942821f00160d4a018c0bd0061016612384f900b1016e0868025026613440c4405580a600540b2949d0225014621a8287035900b6014829e8033006441f809700a204ac067871f005a01da028c10b107e014403b81b3005d0146028883f0146006404b82f700b603b408f80f70052015404a8861010a017c090887101e204e202fc141011a293c52d8d4d127e363c02f4055907e014404680ab0032025c02a80a280bf02ac051808d0282137c64f893702b20694235405b80b6042c0178019107e025c02880a3036603c481c805f00ee024404482f701f9016e3bb810b005e016c00340c7818e06ec0dc40cf803207dc1378242805b00b40da40938126033a0e0c209019d036606c80ce837f584c067416182c2033a0aac155019d06f669a80ce8377095406741b986ea033a0dbccb1019d06d650080ce83670c9406741b1889e033a0d7c283019d06b67fd80ce8357473406741a99bd2033a0d1c239019d067e2dd80ce833b0934067419ba676033a0cbc455019d064e64780ce810302040674191870a033a04dc09b019d063e3ea80ce8313559c0674187a4a6033a0bfd06f019d05d623780ce82e34934067416fa546033a0b2d1bb019d054e8e780ce82a346f4067414da372033a09ed0d5019d04de86f80ce826b3b8406741299ca2033a08dc37f019d032606480ce818f031c06740f9865a033a06ac333019d033619780ce81870fd406740b987d6033a043c1eb019d01ee0f180ce80e707a4067403f8702033a016c395019d0066014801901e200ba00cc007021600b4028801900e600fc39280d1026900fe003810b005a014441f805f00ee006404487230322293c6a68a5719f201cc01f805b005d00fe056808d018a050407088ad0f8200fa039c0cf0f2a1edc1fa813f018637a4870405b819e095434a402d819e0e540164019819e02b453e80730f2a016c00a8019007e02e40948a9280e7033c39d80f9223a46ec037813f018637a4aab4071819e0054012805909a2063a02dc0cf002a0a244e091bb0f320542026c04d053d0146067800720de00ba026c0cf07d6))) (q (q (ReplayFast.packedGroup 5 0x1e3c00a834f023e094402484430f8e22b45358a6f14e239ec50c893f0a12004c102901321ba198400f4015805200bc003801900020944024801705c2000c1b98015018200741b08023073e13cc2d24023800e006400080090216094400b82e100920054060801d06c210bc1ce80f10f8e1c1c001811f007e01cc0df818702a201b416b81bb214215842ae8665006212ba00ec0070002006400b82e10216094443282d712ce01641ce40158012001c00c800104a201243e3810b00060dcc08f83d7083a28f400a8a71127e007407882a100560e7c01f813d004500ae004800100320dcc08f888a8047002403a401d80320004003804904a2005c170839d12ce169200bc029005e005c849810a803700040048007097e18b429681b10136023a00bc02f0032001c000839d04a201243e3810b00060dcc0d1839f01620bdc0028eff0b49001600480010032001c81c82a1073e12fc1ce8373023e41d416b8a9b14de29c450c893f002e224c08140038052000400480070032094400d82e10e0e01243e380030a5a0d8400e839f000a0d3c0ad8fc6800b0004001801b05c20944432800505ad007600480010032001c128801b05c2000c1b080490a5a04243e380eb026a030400282d710ca03d41a740058002001c00c8361000a38ba001c003003a0a7a010c9750331007600c800100120944010839f00060d3c0ff80490f8e04240178001069e05cc1508365003a01440894003800e0024000801901d6006c010828f05c204240248251023621940a682d712ce0e740c081990bf2393433280030a46149c0be817a804300040758111005d006e000801b01ce03aa00dc01b005d0076000834f22ca030200dc019000e000400d834f073a094402487c701d640e4150801d05ae03a41d382cc803b000483b80ea8037002400080b701d601a40d7802f000e0004004801901d612f41ce825100921f1c08490390346018486382a1074e0e7c05887770f3e0b5c07485d11dfe0d8498580af05da01fc49c8a6b03f208a40334019801200041a64009805e00a4004810b13be1c94068806f0056174425c8019022e022c0d4401980320024085803d015203ba00cc009021600f401040098052002200bc00101d20e7415083a71c1900560008049083a018a004c02f0002006400b82d70216094400e839f001200541b0802300360b840ad833480371cec01a40158216006400b805f002a0a7a004c0010216006400b805f00921f0400480330035006601780010092030400c8373083a031400b82d70216094401b8e4f14d637fc03180010f2a06f495e839f066a0b8201bc00700020124060801906e6) (ReplayFast.packedGroup 4 0x42c01e80fe801f218c0014005821600bc001818f221e049409480930e5600f40d984b9019205542e6886102ce148c0128f710bd21d9c01c8146800700bc0148019000e00040048251000a0d843e1852d002a000c08f80490017110c1164005800e00240008019021600541a7800306e60944002800b073e0f84058827305ee07fc00782e1051e064c03580c9018605d40dc81cf073a08cc5258dd0801f005408584bf20ea00b2005c001001200140858015000601cc0d982a103b2004c170801b002e217416b801d0182002c0aa80f90192064c0c5910f00de096491c800e803b0004128800306e60054182834e802f00640048001000a042c0d982a10026006c00b82e080370004170839d00520024000801904a21c1c00a8003023e012422187c7170a22b2009c743097e06da002c001000e0024085801500061ddc00983e1000a006c063800b051e0e8c0c98065033d00160148019001200040018373073e0bdc00a827304a2042c1a7811f0092110c3e38005226e28fc24e40138eee042c0d981d3002600a4004800100320b841508017802a0d3c001811f04a2012422187c7115a29ac231810f05ad004e000810b0eee01cc36a84a7026e1bec0e982e1000600540d981d905420e741d480290012000400c800700060dcc0d0859d0f1a)) (q (ReplayFast.packedGroup 3 0x4cc3b484ae801b000c00288630022011c006814500b500460018001000e003c00b80050172042c06c879f221e1e84048813f02de10dc18189c101e6141c0a384e9055203fa002c0290012006400380010182042c002839f02da0124007834f085200441b9827307ae0bdc51281fb15ba27344e589c904d226cc4b78d4d1422371469b8ed91b1e454c06981f5025a029442481910076066424b808109c9004600080130042000c08580a1221e0042009c009000e000400c839d001e0d3c02480c102da004c17080150332196c00b82d701d2381c1c6401790c2000a00ac0030216009c3cf817101c5004e0018001000e) (q (ReplayFast.packedGroup 2 0xd3c0248045021200f40bf82e105421174390818d1e26010c06e8365045a0ca40fd84311462048c4b4897f020e069c082401380120014000800d0022003c1a78049008a042407a80c0802300140008360801b00140038009000214b2002c02900060044002810b10c600343cf910f02ca024409f949d0796) (ReplayFast.packedGroup 1 0xa40048005001a0044000800f00920114084800b005e002400280010006001c00680110032042c009886105ae04d41cf845b001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  intro h45 h58 h110 h123
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z3718,Z913,Z913⟩,⟨Z1520,Z4097,Z1520,Z1520⟩,Z2229⟩,⟨⟨(R u71 Z308 71),Z3096,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3903,Z1039,Z1039⟩,⟨Z1626,Z4161,Z1626,Z1626⟩,Z2415⟩,⟨⟨Z549,Z3297,Z549,Z549⟩,⟨Z1190,Z3969,Z1190,Z1190⟩,Z1821,Z2650⟩,⟨⟨(R u71 Z717 71),Z3488,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,Z4033,Z1403,Z1403⟩,(R u71 Z1997 71),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2892,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z3784,Z948,Z948⟩,⟨Z1540,Z4113,Z1540,Z1540⟩,Z2252⟩,⟨⟨Z368,(R (R (R Z3209 u110 110) u122 122) u125 125),Z368,Z368⟩,⟨(R u6 Z1071 6),Z3919,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2458⟩,⟨⟨Z574,Z3313,Z574,Z574⟩,⟨Z1281,Z3985,Z1281,Z1281⟩,Z1848,Z2666⟩,⟨⟨Z758,Z3545,Z758,Z758⟩,⟨Z1421,Z4049,Z1421,Z1421⟩,Z2034,Z2786⟩⟩,⟨⟨⟨Z141,(R u58 (R u57 Z2948 57) 58),Z141,Z141⟩,⟨Z981,Z3827,Z981,Z981⟩,⟨Z1569,Z4129,Z1569,Z1569⟩,Z2270⟩,⟨⟨Z457,(R u123 Z3254 123),Z457,Z457⟩,⟨Z1110,Z3935,Z1110,Z1110⟩,Z1736,Z2541⟩,⟨⟨Z618,Z3341,Z618,Z618⟩,⟨(R (R Z1346 u25 25) u59 59),Z4001,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1901 u69 69),Z2688⟩,⟨⟨Z792,Z3596,Z792,Z792⟩,⟨Z1462,Z4065,Z1462,Z1462⟩,Z2117,Z2806⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 (R u121 Z3039 121) 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z3874,Z1000,Z1000⟩,⟨Z1601,Z4145,Z1601,Z1601⟩,Z2345⟩,⟨⟨Z493,Z3275,Z493,Z493⟩,⟨(R u71 Z1153 71),Z3953,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,Z2613⟩,⟨⟨Z656,Z3415,Z656,Z656⟩,⟨Z1381,Z4017,Z1381,Z1381⟩,(R u70 Z1947 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z878,Z3656,Z878,Z878⟩,⟨Z1494,(R Z4081 u45 45),Z1494,Z1494⟩,(R (R Z2193 u41 41) u59 59),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2869,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3724,Z924,Z924⟩,⟨Z1526,Z4101,Z1526,Z1526⟩,Z2233⟩,⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3907,Z1048,Z1048⟩,⟨Z1633,Z4165,Z1633,Z1633⟩,Z2420⟩,⟨⟨Z553,Z3301,Z553,Z553⟩,⟨Z1196,Z3973,Z1196,Z1196⟩,Z1825,Z2654⟩,⟨⟨(R u71 Z726 71),Z3501,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1407,Z4037,Z1407,Z1407⟩,(R u71 Z2003 71),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z3791,Z956,Z956⟩,⟨Z1547,Z4117,Z1547,Z1547⟩,Z2256⟩,⟨⟨(R u65 Z399 65),Z3231,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z3923,Z1079,Z1079⟩,Z1707,Z2467⟩,⟨⟨Z578,Z3317,Z578,Z578⟩,⟨Z1309,Z3989,Z1309,Z1309⟩,Z1852,Z2676⟩,⟨⟨Z769,Z3563,Z769,Z769⟩,⟨Z1425,Z4053,Z1425,Z1425⟩,Z2042,Z2791⟩⟩,⟨⟨⟨Z164,(R u58 (R u57 Z2952 57) 58),Z164,Z164⟩,⟨Z985,Z3831,Z985,Z985⟩,⟨Z1573,(R Z4133 u45 45),Z1573,Z1573⟩,Z2274⟩,⟨⟨Z466,(R Z3261 u125 125),Z466,Z466⟩,⟨(R u7 Z1120 7),Z3940,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,Z2580⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u123 Z1355 123),Z4005,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1914 6),Z2692⟩,⟨⟨(R u65 Z824 65),Z3614,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1478 u125 125),Z4069,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2812⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3882,Z1004,Z1004⟩,⟨Z1611,Z4149,Z1611,Z1611⟩,Z2388⟩,⟨⟨Z506,Z3279,Z506,Z506⟩,⟨Z1163,Z3957,Z1163,Z1163⟩,Z1784,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3434,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1385,Z4021,Z1385,Z1385⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨Z886,Z3666,Z886,Z886⟩,⟨Z1507,Z4085,Z1507,Z1507⟩,Z2201,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3756,Z929,Z929⟩,⟨Z1531,Z4105,Z1531,Z1531⟩,Z2237⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u58 Z3177 58),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z3911,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1637,Z2430⟩,⟨⟨Z557,Z3305,Z557,Z557⟩,⟨Z1204,Z3977,Z1204,Z1204⟩,Z1833,Z2658⟩,⟨⟨(R u71 Z732 71),Z3510,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1413,Z4041,Z1413,Z1413⟩,Z2016,Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z3805,Z972,Z972⟩,⟨Z1553,Z4121,Z1553,Z1553⟩,Z2262⟩,⟨⟨Z424,(R Z3235 u61 61),Z424,Z424⟩,⟨(R u70 Z1093 70),Z3927,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2478⟩,⟨⟨Z592,Z3321,Z592,Z592⟩,⟨(R (R Z1319 u89 89) u122 122),Z3993,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1880,Z2680⟩,⟨⟨Z777,Z3574,Z777,Z777⟩,⟨Z1431,Z4057,Z1431,Z1431⟩,Z2049,Z2796⟩⟩,⟨⟨⟨Z190,(R u58 (R u57 Z2956 57) 58),Z190,Z190⟩,⟨Z989,Z3859,Z989,Z989⟩,⟨Z1582,(R Z4137 u45 45),Z1582,Z1582⟩,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z472,Z3267,Z472,Z472⟩,⟨(R u7 Z1130 7),Z3944,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u123 Z1366 123),Z4009,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u6 Z1921 6),Z2696⟩,⟨⟨Z858,Z3618,Z858,Z858⟩,⟨Z1482,Z4073,Z1482,Z1482⟩,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2817⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3077 u59 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3886,Z1022,Z1022⟩,⟨Z1616,Z4153,Z1616,Z1616⟩,Z2399⟩,⟨⟨Z522,Z3283,Z522,Z522⟩,⟨Z1174,(R Z3961 u45 45),Z1174,Z1174⟩,Z1796,(R u123 Z2629 123)⟩,⟨⟨Z686,Z3441,Z686,Z686⟩,⟨Z1389,Z4025,Z1389,Z1389⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨Z895,Z3686,Z895,Z895⟩,⟨Z1511,Z4089,Z1511,Z1511⟩,(R u123 Z2213 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2887,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3762,Z937,Z937⟩,⟨Z1535,Z4109,Z1535,Z1535⟩,Z2242⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3915,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2435⟩,⟨⟨Z566,Z3309,Z566,Z566⟩,⟨Z1213,Z3981,Z1213,Z1213⟩,Z1841,Z2662⟩,⟨⟨Z746,Z3522,Z746,Z746⟩,⟨Z1417,Z4045,Z1417,Z1417⟩,Z2023,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z3816,Z976,Z976⟩,⟨Z1564,Z4125,Z1564,Z1564⟩,Z2266⟩,⟨⟨Z450,(R u123 Z3243 123),Z450,Z450⟩,⟨(R u70 Z1100 70),Z3931,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R Z2484 u110 110)⟩,⟨⟨Z610,Z3333,Z610,Z610⟩,⟨Z1330,(R Z3997 u45 45),Z1330,Z1330⟩,Z1889,Z2684⟩,⟨⟨Z786,Z3579,Z786,Z786⟩,⟨(R Z1452 u61 61),Z4061,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2060,Z2802⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u123 (R u121 Z3029 121) 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z995,Z3863,Z995,Z995⟩,⟨Z1586,Z4141,Z1586,Z1586⟩,Z2340⟩,⟨⟨Z480,Z3271,Z480,Z480⟩,⟨(R u71 Z1146 71),Z3948,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1757,Z2594⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,Z4013,Z1377,Z1377⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨Z872,Z3633,Z872,Z872⟩,⟨Z1487,Z4077,Z1487,Z1487⟩,Z2177,Z2821⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3086 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3899,Z1032,Z1032⟩,⟨Z1620,Z4157,Z1620,Z1620⟩,Z2410⟩,⟨⟨Z533,Z3293,Z533,Z533⟩,⟨Z1184,Z3965,Z1184,Z1184⟩,Z1803,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z697 7),Z3458,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z4029,Z1393,Z1393⟩,(R u71 Z1988 71),Z2754⟩,⟨⟨Z902,Z3707,Z902,Z902⟩,⟨Z1516,(R Z4093 u45 45),Z1516,Z1516⟩,Z2225,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3719,Z916,Z916⟩,⟨Z1522,Z4098,Z1522,Z1522⟩,Z2230⟩,⟨⟨(R u71 Z309 71),Z3097,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z3904,Z1041,Z1041⟩,⟨Z1628,Z4162,Z1628,Z1628⟩,Z2416⟩,⟨⟨Z550,Z3298,Z550,Z550⟩,⟨Z1191,Z3970,Z1191,Z1191⟩,Z1822,Z2651⟩,⟨⟨(R u71 Z720 71),Z3491,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,Z4034,Z1404,Z1404⟩,(R u71 Z1999 71),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2895,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3786,Z949,Z949⟩,⟨Z1541,(R Z4114 u45 45),Z1541,Z1541⟩,Z2253⟩,⟨⟨(R u1 Z370 1),(R (R Z3210 u110 110) u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3920,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2460⟩,⟨⟨Z575,Z3314,Z575,Z575⟩,⟨(R Z1290 u25 25),Z3986,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1849,Z2667⟩,⟨⟨Z760,Z3546,Z760,Z760⟩,⟨Z1422,Z4050,Z1422,Z1422⟩,Z2035,Z2787⟩⟩,⟨⟨⟨Z161,(R u58 (R u57 Z2949 57) 58),Z161,Z161⟩,⟨Z982,Z3828,Z982,Z982⟩,⟨Z1570,Z4130,Z1570,Z1570⟩,Z2271⟩,⟨⟨Z459,(R u123 Z3255 123),Z459,Z459⟩,⟨(R u7 Z1113 7),Z3936,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,(R u58 Z2556 58)⟩,⟨⟨Z619,Z3351,Z619,Z619⟩,⟨(R Z1347 u59 59),Z4002,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1905,Z2689⟩,⟨⟨(R u1 Z795 1),Z3602,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1468,Z4066,Z1468,Z1468⟩,(R u58 Z2136 58),Z2807⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 (R u121 Z3040 121) 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z3875,Z1001,Z1001⟩,⟨Z1607,Z4146,Z1607,Z1607⟩,(R Z2354 u45 45)⟩,⟨⟨Z500,Z3276,Z500,Z500⟩,⟨(R u71 Z1155 71),Z3954,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3424,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1382,Z4018,Z1382,Z1382⟩,(R u70 Z1950 70),(R Z2724 u61 61)⟩,⟨⟨Z880,Z3658,Z880,Z880⟩,⟨Z1497,Z4082,Z1497,Z1497⟩,(R (R Z2194 u41 41) u59 59),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2871,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3742,Z925,Z925⟩,⟨Z1528,Z4102,Z1528,Z1528⟩,Z2234⟩,⟨⟨(R u71 Z313 71),(R u58 Z3169 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3908,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1634,Z4166,Z1634,Z1634⟩,Z2421⟩,⟨⟨Z554,Z3302,Z554,Z554⟩,⟨Z1198,Z3974,Z1198,Z1198⟩,Z1827,Z2655⟩,⟨⟨(R u71 Z727 71),Z3505,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1408,Z4038,Z1408,Z1408⟩,(R u71 Z2004 71),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z3792,Z957,Z957⟩,⟨Z1549,Z4118,Z1549,Z1549⟩,Z2258⟩,⟨⟨(R u65 Z405 65),(R (R Z3232 u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3924,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2468⟩,⟨⟨Z579,Z3318,Z579,Z579⟩,⟨Z1312,Z3990,Z1312,Z1312⟩,(R (R Z1874 u5 5) u45 45),Z2677⟩,⟨⟨Z771,Z3564,Z771,Z771⟩,⟨Z1426,(R Z4054 u45 45),Z1426,Z1426⟩,Z2043,Z2792⟩⟩,⟨⟨⟨Z187,(R u58 (R u57 Z2953 57) 58),Z187,Z187⟩,⟨Z986,Z3832,Z986,Z986⟩,⟨Z1575,(R Z4134 u45 45),Z1575,Z1575⟩,Z2317⟩,⟨⟨Z468,Z3264,Z468,Z468⟩,⟨(R u7 Z1122 7),Z3941,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,Z2583⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1357 123),Z4006,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u6 Z1915 6),Z2693⟩,⟨⟨(R u65 Z830 65),Z3615,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4070,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2165 u105 105) u110 110),Z2813⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u58 Z3064 58),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1009,Z3883,Z1009,Z1009⟩,⟨Z1612,Z4150,Z1612,Z1612⟩,Z2389⟩,⟨⟨Z507,Z3280,Z507,Z507⟩,⟨Z1167,Z3958,Z1167,Z1167⟩,Z1786,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3436,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4022,Z1386,Z1386⟩,(R u7 Z1965 7),Z2742⟩,⟨⟨Z889,Z3668,Z889,Z889⟩,⟨Z1508,Z4086,Z1508,Z1508⟩,(R u123 Z2202 123),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3758,Z931,Z931⟩,⟨Z1532,Z4106,Z1532,Z1532⟩,Z2239⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3178,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z3912,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1638,Z2432⟩,⟨⟨Z562,Z3306,Z562,Z562⟩,⟨Z1207,Z3978,Z1207,Z1207⟩,Z1836,Z2659⟩,⟨⟨Z735,Z3512,Z735,Z735⟩,⟨Z1414,Z4042,Z1414,Z1414⟩,Z2017,Z2779⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z3806,Z973,Z973⟩,⟨Z1561,Z4122,Z1561,Z1561⟩,Z2263⟩,⟨⟨Z433,(R Z3236 u59 59),Z433,Z433⟩,⟨(R u70 Z1095 70),Z3928,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2479⟩,⟨⟨(R Z601 u5 5),Z3324,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3994,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1883,Z2681⟩,⟨⟨Z778,Z3575,Z778,Z778⟩,⟨Z1436,Z4058,Z1436,Z1436⟩,Z2051,Z2797⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 (R u121 Z3026 121) 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z3860,Z990,Z990⟩,⟨Z1583,(R Z4138 u45 45),Z1583,Z1583⟩,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z474,Z3268,Z474,Z474⟩,⟨(R u71 Z1139 71),Z3945,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3382,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1369 u89 89),Z4010,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u6 Z1923 6),Z2697⟩,⟨⟨Z860,Z3619,Z860,Z860⟩,⟨Z1483,Z4074,Z1483,Z1483⟩,(R (R Z2169 u110 110) u122 122),Z2818⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3083 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3895,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1617,Z4154,Z1617,Z1617⟩,Z2401⟩,⟨⟨Z525,Z3284,Z525,Z525⟩,⟨Z1176,(R Z3962 u45 45),Z1176,Z1176⟩,Z1797,Z2630⟩,⟨⟨(R u7 Z688 7),Z3443,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1390,Z4026,Z1390,Z1390⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z897,Z3689,Z897,Z897⟩,⟨Z1512,Z4090,Z1512,Z1512⟩,(R Z2218 u105 105),Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2888,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3763,Z939,Z939⟩,⟨Z1537,Z4110,Z1537,Z1537⟩,Z2243⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3916,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1647 1),Z2439⟩,⟨⟨Z567,Z3310,Z567,Z567⟩,⟨Z1214,Z3982,Z1214,Z1214⟩,Z1842,Z2663⟩,⟨⟨Z749,Z3524,Z749,Z749⟩,⟨Z1418,Z4046,Z1418,Z1418⟩,Z2025,Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z3817,Z977,Z977⟩,⟨Z1565,Z4126,Z1565,Z1565⟩,Z2267⟩,⟨⟨Z451,(R u123 Z3244 123),Z451,Z451⟩,⟨(R u70 Z1102 70),Z3932,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R Z2485 u110 110)⟩,⟨⟨Z612,Z3335,Z612,Z612⟩,⟨Z1339,(R Z3998 u45 45),Z1339,Z1339⟩,Z1892,Z2685⟩,⟨⟨Z787,Z3589,Z787,Z787⟩,⟨(R (R Z1454 u25 25) u61 61),Z4062,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2061,Z2803⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u123 (R u121 Z3036 121) 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z996,Z3864,Z996,Z996⟩,⟨Z1587,Z4142,Z1587,Z1587⟩,Z2341⟩,⟨⟨Z481,Z3272,Z481,Z481⟩,⟨(R u71 Z1148 71),Z3949,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2600⟩,⟨⟨(R u6 Z648 6),Z3388,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1378,Z4014,Z1378,Z1378⟩,(R u70 Z1938 70),Z2710⟩,⟨⟨Z873,Z3652,Z873,Z873⟩,⟨Z1488,Z4078,Z1488,Z1488⟩,Z2179,Z2823⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 Z3087 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z3900,Z1034,Z1034⟩,⟨Z1621,Z4158,Z1621,Z1621⟩,Z2411⟩,⟨⟨Z534,Z3294,Z534,Z534⟩,⟨Z1186,Z3966,Z1186,Z1186⟩,Z1804,Z2647⟩,⟨⟨(R u7 Z704 7),Z3469,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1394,Z4030,Z1394,Z1394⟩,(R u71 Z1991 71),Z2755⟩,⟨⟨Z903,Z3708,Z903,Z903⟩,⟨Z1517,Z4094,Z1517,Z1517⟩,Z2226,Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z3721,Z919,Z919⟩,⟨Z1523,Z4099,Z1523,Z1523⟩,Z2231⟩,⟨⟨(R u71 Z310 71),Z3098,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3905,Z1043,Z1043⟩,⟨Z1629,Z4163,Z1629,Z1629⟩,Z2418⟩,⟨⟨Z551,Z3299,Z551,Z551⟩,⟨Z1193,Z3971,Z1193,Z1193⟩,Z1823,Z2652⟩,⟨⟨(R u71 Z721 71),Z3498,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1405,Z4035,Z1405,Z1405⟩,(R u71 Z2000 71),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2896,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3787,Z950,Z950⟩,⟨Z1543,Z4115,Z1543,Z1543⟩,Z2254⟩,⟨⟨(R u1 Z379 1),Z3211,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),(R Z3921 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),Z2461⟩,⟨⟨Z576,Z3315,Z576,Z576⟩,⟨Z1306,Z3987,Z1306,Z1306⟩,Z1850,Z2674⟩,⟨⟨Z761,Z3547,Z761,Z761⟩,⟨Z1423,Z4051,Z1423,Z1423⟩,Z2038,Z2788⟩⟩,⟨⟨⟨Z162,(R u58 (R u57 Z2950 57) 58),Z162,Z162⟩,⟨Z983,Z3829,Z983,Z983⟩,⟨Z1571,Z4131,Z1571,Z1571⟩,Z2272⟩,⟨⟨Z460,(R u123 Z3256 123),Z460,Z460⟩,⟨(R u7 Z1116 7),Z3937,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,(R Z2564 u49 49)⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨(R (R Z1348 u25 25) u59 59),Z4003,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1909 6),Z2690⟩,⟨⟨(R u1 Z804 1),Z3603,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4067,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2139 u41 41),Z2808⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 (R u121 Z3041 121) 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z3880,Z1002,Z1002⟩,⟨Z1609,Z4147,Z1609,Z1609⟩,Z2382⟩,⟨⟨Z501,Z3277,Z501,Z501⟩,⟨(R u71 Z1156 71),Z3955,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3432,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1383,Z4019,Z1383,Z1383⟩,(R Z1952 u110 110),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z882,Z3660,Z882,Z882⟩,⟨Z1500,Z4083,Z1500,Z1500⟩,(R Z2195 u59 59),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3746,Z926,Z926⟩,⟨Z1529,Z4103,Z1529,Z1529⟩,Z2235⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u58 Z3175 58),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z3909,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1635,Z4167,Z1635,Z1635⟩,Z2422⟩,⟨⟨Z555,Z3303,Z555,Z555⟩,⟨Z1200,Z3975,Z1200,Z1200⟩,Z1828,Z2656⟩,⟨⟨(R u71 Z729 71),Z3508,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,(R Z4039 u45 45),Z1411,Z1411⟩,Z2005,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z958,Z3801,Z958,Z958⟩,⟨Z1550,Z4119,Z1550,Z1550⟩,Z2260⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3233 u59 59) u61 61),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z3925,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,Z2469⟩,⟨⟨Z580,Z3319,Z580,Z580⟩,⟨(R (R Z1317 u89 89) u122 122),Z3991,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R (R Z1877 u5 5) u45 45),Z2678⟩,⟨⟨Z772,Z3566,Z772,Z772⟩,⟨Z1427,Z4055,Z1427,Z1427⟩,Z2045,Z2793⟩⟩,⟨⟨⟨Z188,(R u58 (R u57 Z2954 57) 58),Z188,Z188⟩,⟨Z987,Z3854,Z987,Z987⟩,⟨Z1576,(R Z4135 u45 45),Z1576,Z1576⟩,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z469,Z3265,Z469,Z469⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2586⟩,⟨⟨(R Z631 u69 69),Z3376,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u123 Z1358 123),Z4007,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3616,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4071,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2814⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u58 Z3066 58),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3884,Z1013,Z1013⟩,⟨Z1613,Z4151,Z1613,Z1613⟩,Z2390⟩,⟨⟨Z510,Z3281,Z510,Z510⟩,⟨Z1170,Z3959,Z1170,Z1170⟩,Z1794,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z676 70),Z3437,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1387,(R Z4023 u45 45),Z1387,Z1387⟩,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z892,Z3670,Z892,Z892⟩,⟨Z1509,Z4087,Z1509,Z1509⟩,Z2203,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z3760,Z933,Z933⟩,⟨Z1533,Z4107,Z1533,Z1533⟩,Z2240⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3182 u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3913,Z1057,Z1057⟩,Z1639,Z2433⟩,⟨⟨Z563,Z3307,Z563,Z563⟩,⟨Z1210,Z3979,Z1210,Z1210⟩,Z1837,Z2660⟩,⟨⟨Z739,Z3515,Z739,Z739⟩,⟨Z1415,Z4043,Z1415,Z1415⟩,Z2019,Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z3809,Z974,Z974⟩,⟨Z1562,(R Z4123 u45 45),Z1562,Z1562⟩,Z2264⟩,⟨⟨Z434,(R (R Z3237 u59 59) u61 61),Z434,Z434⟩,⟨(R u70 Z1097 70),Z3929,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R Z2482 u110 110)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3328,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1321 u122 122),Z3995,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,Z2682⟩,⟨⟨Z781,Z3577,Z781,Z781⟩,⟨(R (R Z1450 u25 25) u61 61),Z4059,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2054,Z2800⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 (R u121 Z3027 121) 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z991,Z3861,Z991,Z991⟩,⟨Z1584,(R Z4139 u45 45),Z1584,Z1584⟩,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z477,Z3269,Z477,Z477⟩,⟨(R u71 Z1142 71),Z3946,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3384,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4011,Z1375,Z1375⟩,(R u6 Z1924 6),Z2698⟩,⟨⟨Z866,Z3620,Z866,Z866⟩,⟨Z1484,Z4075,Z1484,Z1484⟩,Z2170,Z2819⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3084 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z3896,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1618,Z4155,Z1618,Z1618⟩,(R Z2404 u45 45)⟩,⟨⟨Z526,Z3291,Z526,Z526⟩,⟨Z1178,Z3963,Z1178,Z1178⟩,Z1798,(R u123 Z2637 123)⟩,⟨⟨(R u7 Z694 7),Z3445,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1391,Z4027,Z1391,Z1391⟩,(R u7 Z1978 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z898,Z3690,Z898,Z898⟩,⟨Z1513,Z4091,Z1513,Z1513⟩,Z2223,Z2846⟩⟩⟩,⟨⟨⟨⟨Z35,Z2890,Z35,Z35⟩,⟨Z945,Z3776,Z945,Z945⟩,⟨Z1538,Z4111,Z1538,Z1538⟩,Z2250⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3917,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),Z2444⟩,⟨⟨Z569,Z3311,Z569,Z569⟩,⟨Z1215,Z3983,Z1215,Z1215⟩,Z1846,Z2664⟩,⟨⟨Z751,Z3525,Z751,Z751⟩,⟨Z1419,Z4047,Z1419,Z1419⟩,Z2028,Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2911,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z3823,Z978,Z978⟩,⟨Z1566,Z4127,Z1566,Z1566⟩,Z2268⟩,⟨⟨Z453,Z3246,Z453,Z453⟩,⟨(R u70 Z1103 70),Z3933,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,Z2486⟩,⟨⟨Z613,Z3337,Z613,Z613⟩,⟨(R (R Z1344 u25 25) u59 59),Z3999,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1895,Z2686⟩,⟨⟨Z789,Z3591,Z789,Z789⟩,⟨Z1456,Z4063,Z1456,Z1456⟩,Z2062,Z2804⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u123 (R u121 Z3037 121) 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,Z3866,Z998,Z998⟩,⟨Z1595,Z4143,Z1595,Z1595⟩,Z2342⟩,⟨⟨Z484,Z3273,Z484,Z484⟩,⟨(R u71 Z1150 71),Z3950,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2601⟩,⟨⟨(R u6 Z650 6),Z3390,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,Z4015,Z1379,Z1379⟩,(R u70 Z1941 70),Z2716⟩,⟨⟨Z875,Z3653,Z875,Z875⟩,⟨Z1492,Z4079,Z1492,Z1492⟩,Z2188,Z2824⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u123 Z3088 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3901,Z1035,Z1035⟩,⟨Z1622,Z4159,Z1622,Z1622⟩,Z2412⟩,⟨⟨Z535,Z3295,Z535,Z535⟩,⟨Z1187,Z3967,Z1187,Z1187⟩,Z1809,Z2648⟩,⟨⟨(R u7 Z706 7),Z3470,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4031,Z1395,Z1395⟩,(R u71 Z1993 71),Z2756⟩,⟨⟨Z905,Z3710,Z905,Z905⟩,⟨Z1518,Z4095,Z1518,Z1518⟩,Z2227,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3722,Z921,Z921⟩,⟨Z1525,Z4100,Z1525,Z1525⟩,Z2232⟩,⟨⟨(R u71 Z311 71),(R Z3104 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3906,Z1045,Z1045⟩,⟨Z1632,Z4164,Z1632,Z1632⟩,Z2419⟩,⟨⟨Z552,Z3300,Z552,Z552⟩,⟨Z1194,Z3972,Z1194,Z1194⟩,Z1824,Z2653⟩,⟨⟨(R u71 Z723 71),Z3500,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1406,Z4036,Z1406,Z1406⟩,(R u71 Z2002 71),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2899,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3789,Z951,Z951⟩,⟨Z1544,Z4116,Z1544,Z1544⟩,Z2255⟩,⟨⟨(R u65 Z396 65),Z3221,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),(R Z3922 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2466⟩,⟨⟨Z577,Z3316,Z577,Z577⟩,⟨Z1307,Z3988,Z1307,Z1307⟩,Z1851,Z2675⟩,⟨⟨Z763,Z3550,Z763,Z763⟩,⟨Z1424,Z4052,Z1424,Z1424⟩,Z2040,Z2790⟩⟩,⟨⟨⟨Z163,(R u58 (R u57 Z2951 57) 58),Z163,Z163⟩,⟨Z984,Z3830,Z984,Z984⟩,⟨Z1572,(R Z4132 u45 45),Z1572,Z1572⟩,Z2273⟩,⟨⟨Z463,Z3257,Z463,Z463⟩,⟨(R u7 Z1118 7),Z3938,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1743,Z2579⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨Z1353,Z4004,Z1353,Z1353⟩,(R u6 Z1912 6),Z2691⟩,⟨⟨(R u65 Z821 65),Z3613,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4068 u45 45),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2158,Z2811⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3050 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z3881,Z1003,Z1003⟩,⟨Z1610,Z4148,Z1610,Z1610⟩,Z2387⟩,⟨⟨Z503,Z3278,Z503,Z503⟩,⟨Z1158,Z3956,Z1158,Z1158⟩,Z1778,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3433,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1384,Z4020,Z1384,Z1384⟩,Z1958,Z2729⟩,⟨⟨Z884,Z3661,Z884,Z884⟩,⟨Z1506,Z4084,Z1506,Z1506⟩,(R (R Z2196 u41 41) u59 59),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3754,Z928,Z928⟩,⟨Z1530,(R Z4104 u45 45),Z1530,Z1530⟩,Z2236⟩,⟨⟨Z315,(R u58 Z3176 58),Z315,Z315⟩,⟨(R Z1054 u69 69),Z3910,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1636,Z2424⟩,⟨⟨Z556,Z3304,Z556,Z556⟩,⟨Z1202,Z3976,Z1202,Z1202⟩,Z1831,Z2657⟩,⟨⟨(R u71 Z730 71),Z3509,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,Z4040,Z1412,Z1412⟩,Z2011,Z2768⟩⟩,⟨⟨⟨Z88,Z2904,Z88,Z88⟩,⟨Z961,Z3803,Z961,Z961⟩,⟨Z1552,Z4120,Z1552,Z1552⟩,Z2261⟩,⟨⟨Z421,(R (R Z3234 u59 59) u61 61),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3926,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2470⟩,⟨⟨Z583,Z3320,Z583,Z583⟩,⟨(R (R Z1318 u89 89) u122 122),Z3992,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1879,Z2679⟩,⟨⟨Z775,Z3572,Z775,Z775⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,Z2048,Z2794⟩⟩,⟨⟨⟨Z189,(R u58 (R u57 Z2955 57) 58),Z189,Z189⟩,⟨Z988,Z3858,Z988,Z988⟩,⟨Z1581,(R Z4136 u45 45),Z1581,Z1581⟩,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z471,Z3266,Z471,Z471⟩,⟨(R u7 Z1129 7),Z3943,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨Z1365,Z4008,Z1365,Z1365⟩,(R u6 Z1920 6),Z2695⟩,⟨⟨Z845,Z3617,Z845,Z845⟩,⟨Z1481,Z4072,Z1481,Z1481⟩,(R (R Z2167 u105 105) u122 122),Z2815⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u58 Z3067 58),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z3885,Z1019,Z1019⟩,⟨Z1614,Z4152,Z1614,Z1614⟩,Z2392⟩,⟨⟨Z521,Z3282,Z521,Z521⟩,⟨Z1172,Z3960,Z1172,Z1172⟩,Z1795,(R u123 Z2628 123)⟩,⟨⟨(R Z682 u110 110),Z3439,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1388,Z4024,Z1388,Z1388⟩,(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z894,Z3680,Z894,Z894⟩,⟨Z1510,Z4088,Z1510,Z1510⟩,(R u123 Z2204 123),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3761,Z935,Z935⟩,⟨Z1534,Z4108,Z1534,Z1534⟩,Z2241⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3199,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3914,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1640,Z2434⟩,⟨⟨Z565,Z3308,Z565,Z565⟩,⟨Z1212,Z3980,Z1212,Z1212⟩,Z1839,Z2661⟩,⟨⟨Z745,Z3519,Z745,Z745⟩,⟨Z1416,Z4044,Z1416,Z1416⟩,Z2022,Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z3810,Z975,Z975⟩,⟨Z1563,Z4124,Z1563,Z1563⟩,Z2265⟩,⟨⟨Z446,(R u123 Z3242 123),Z446,Z446⟩,⟨(R u70 Z1099 70),Z3930,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R Z2483 u110 110)⟩,⟨⟨Z607,Z3331,Z607,Z607⟩,⟨Z1322,Z3996,Z1322,Z1322⟩,Z1886,Z2683⟩,⟨⟨Z784,Z3578,Z784,Z784⟩,⟨(R (R Z1451 u25 25) u61 61),Z4060,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2059,Z2801⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 (R u121 Z3028 121) 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z3862,Z994,Z994⟩,⟨Z1585,Z4140,Z1585,Z1585⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z478,Z3270,Z478,Z478⟩,⟨(R u71 Z1144 71),Z3947,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1376,Z4012,Z1376,Z1376⟩,(R u6 Z1925 6),Z2699⟩,⟨⟨Z868,Z3632,Z868,Z868⟩,⟨Z1485,Z4076,Z1485,Z1485⟩,Z2175,Z2820⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u123 Z3085 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1031,Z3897,Z1031,Z1031⟩,⟨Z1619,Z4156,Z1619,Z1619⟩,Z2409⟩,⟨⟨Z527,Z3292,Z527,Z527⟩,⟨Z1181,Z3964,Z1181,Z1181⟩,Z1799,(R u123 Z2640 123)⟩,⟨⟨(R u7 Z695 7),Z3446,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z4028,Z1392,Z1392⟩,Z1979,Z2753⟩,⟨⟨Z900,Z3696,Z900,Z900⟩,⟨Z1514,Z4092,Z1514,Z1514⟩,Z2224,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2891,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3778,Z947,Z947⟩,⟨Z1539,Z4112,Z1539,Z1539⟩,Z2251⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3208 u110 110) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3918,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2456⟩,⟨⟨Z570,Z3312,Z570,Z570⟩,⟨Z1269,Z3984,Z1269,Z1269⟩,Z1847,Z2665⟩,⟨⟨Z755,Z3531,Z755,Z755⟩,⟨Z1420,Z4048,Z1420,Z1420⟩,Z2033,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u58 (R u57 Z2947 57) 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z3826,Z980,Z980⟩,⟨Z1567,Z4128,Z1567,Z1567⟩,Z2269⟩,⟨⟨Z454,Z3247,Z454,Z454⟩,⟨Z1105,Z3934,Z1105,Z1105⟩,Z1733,(R Z2487 u110 110)⟩,⟨⟨Z616,Z3339,Z616,Z616⟩,⟨(R (R Z1345 u25 25) u59 59),Z4000,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1900 u69 69),Z2687⟩,⟨⟨Z790,Z3593,Z790,Z790⟩,⟨Z1457,Z4064,Z1457,Z1457⟩,Z2063,Z2805⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 (R u121 Z3038 121) 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z3868,Z999,Z999⟩,⟨Z1598,Z4144,Z1598,Z1598⟩,Z2343⟩,⟨⟨Z490,Z3274,Z490,Z490⟩,⟨(R u71 Z1152 71),Z3952,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,Z2604⟩,⟨⟨(R u6 Z653 6),Z3412,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1380,Z4016,Z1380,Z1380⟩,(R u70 Z1944 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z876,Z3654,Z876,Z876⟩,⟨Z1493,Z4080,Z1493,Z1493⟩,(R (R Z2191 u41 41) u59 59),Z2833⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3095,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3902,Z1037,Z1037⟩,⟨Z1625,Z4160,Z1625,Z1625⟩,Z2413⟩,⟨⟨Z537,Z3296,Z537,Z537⟩,⟨Z1189,Z3968,Z1189,Z1189⟩,Z1820,Z2649⟩,⟨⟨(R u71 Z714 71),Z3472,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1402,Z4032,Z1402,Z1402⟩,(R u71 Z1994 71),Z2757⟩,⟨⟨Z907,Z3716,Z907,Z907⟩,⟨Z1519,Z4096,Z1519,Z1519⟩,Z2228,Z2856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
