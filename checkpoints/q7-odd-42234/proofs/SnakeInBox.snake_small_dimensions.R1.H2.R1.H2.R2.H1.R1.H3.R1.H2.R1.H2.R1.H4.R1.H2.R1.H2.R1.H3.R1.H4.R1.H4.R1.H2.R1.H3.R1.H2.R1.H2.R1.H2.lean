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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (lf 8486430125394151096454) (lf 9150666052579048063144)) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (node (lf 103915996881045) (lf 139653010145376) (lf 103915996881045) (lf 103915996881045)) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 32437673631771) (lf 12885426183) (lf 32437673631771) (lf 32437673631771)) (lf 1414164371881811994) (lf 136904298930329) (lf 141303956185305)) (node (node (lf 11476983971) (lf 102264782405656) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 123709622460577) (lf 141303956119745))) (node (node (node (lf 172037) (lf 3162443) (lf 172037) (lf 172037)) (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 8560226109437932765320) (lf 62129722712165)) (node (node (lf 84672462880915) (lf 1089553) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819292311) (lf 136355548954736) (lf 12819292311) (lf 12819292311)) (lf 8855378520966094717072) (lf 132507192107241)) (node (node (lf 1286173) (lf 15704342535) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 14698586269) (lf 1720445434923302974)) (node (node (lf 8412526040113556504708) (lf 102265856147496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 61029942616103) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452199) (lf 14631469140) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 14227767301) (lf 30238650343447) (lf 30238650343447)) (lf 66524279119913) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 12215001142) (lf 6375612447) (lf 6375612447)) (lf 139100905971869) (lf 69825498701911) (lf 70927023841345)) (node (node (lf 8486322021408760414342) (lf 105565196386356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55531042054213) (lf 62129454243913) (lf 3326223))) (node (node (node (lf 1417373) (lf 3375473) (lf 1417373) (lf 1417373)) (node (lf 106114751783085) (lf 138552827412566) (lf 106114751783085) (lf 106114751783085)) (lf 5436465223) (lf 62129856897103)) (node (node (lf 84628054252200188107210772) (lf 16643981317) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101716973658265) (lf 66526426865689) (lf 2089191)) (node (node (lf 53330676293657) (lf 15302008932) (lf 53330676293657) (lf 53330676293657)) (lf 69823216672815) (lf 8265145767599913156766) (lf 70926084087873)) (node (node (lf 128104984289417) (lf 116560447045686) (lf 128104984289417) (lf 128104984289417)) (lf 1630279) (lf 128108608659657) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 48933703852103) (lf 9150666052578913616040)) (node (node (lf 270353) (lf 3539325) (lf 270353) (lf 270353)) (node (lf 103366241058964) (lf 136354743648356) (lf 103366241058964) (lf 103366241058964)) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 87421711769747) (lf 14227767303) (lf 87421711769747) (lf 87421711769747)) (lf 105015911211163) (lf 9150593986187843141784) (lf 2072701)) (node (node (lf 99517145063587) (lf 117657945423896) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588483047582) (lf 13134568226422339960868) (lf 9482770506747171569856))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 68726792478821)) (node (node (lf 99516071190675) (lf 11274616837) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 1531272257522401300) (lf 132507192074449)) (node (node (lf 10805813403) (lf 16643981319) (lf 10805813403) (lf 10805813403)) (lf 139101174472891) (lf 16980386005) (lf 17249067231)) (node (node (lf 30239724216359) (lf 117659019165736) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545760) (lf 1612345848116068390) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 139104127590605)) (node (node (lf 47832447049751) (lf 1785861) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 66526426882133) (lf 991317)) (node (node (lf 12819112095) (lf 12886089792) (lf 12819112095) (lf 12819112095)) (lf 9298023808193998979228) (lf 69825364418639) (lf 70927023743073)) (node (node (lf 57727649128487) (lf 14631206964) (lf 57727649128487) (lf 57727649128487)) (lf 125907571876035) (lf 57731273269289) (lf 3424537))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 132504104607919) (lf 15436824678) (lf 132504104607919) (lf 132504104607919)) (lf 7449862223) (lf 69826438324327)) (node (node (lf 88520954912905) (lf 17046683653) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184553) (lf 66526426767385) (lf 1892535)) (node (node (lf 123705863954585) (lf 15704662122) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 1843297) (lf 141304358969585)) (node (node (lf 8560118005452542083208) (lf 125356540198966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 136904835915977) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 109964048269376) (lf 3288703013) (lf 3288703013)) (lf 99135754527527676485861384) (lf 130307900137643)) (node (node (lf 1319057) (lf 3441023) (lf 1319057) (lf 1319057)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (lf 101553310987325458780586000) (lf 9372026984762097385646)) (node (node (lf 120409073885339) (lf 1785863) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 14698504347) (lf 17249050861)) (node (node (lf 125906229436579) (lf 126454038577176) (lf 125906229436579) (lf 125906229436579)) (lf 35738221944865) (lf 130307497435301) (lf 3162371))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 99516339658901) (lf 12214255621) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558553) (lf 14295802005) (lf 141303419314385)) (node (node (lf 10805813397) (lf 17046683655) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 16980287693) (lf 17114718399)) (node (node (lf 56628540203047) (lf 126455112319016) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 16040911047) (lf 3195149))) (node (node (node (lf 368657) (lf 3424615) (lf 368657) (lf 368657)) (node (lf 62125695688745) (lf 139652204838996) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 7896026205551489900678) (lf 15301640197) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107974297) (lf 53332287348761) (lf 1024053)) (node (node (lf 14966579355) (lf 14228267092) (lf 14966579355) (lf 14966579355)) (lf 35738356211759) (lf 123710025195727) (lf 70926889590881)) (node (node (lf 89464347826474012186542088) (lf 128654940913716) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111747322053) (lf 66527500738601) (lf 3162395))) (node (node (node (lf 9961593105864873607174) (lf 3408249) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 132504104607913) (lf 16913219708) (lf 132504104607913) (lf 132504104607913)) (lf 14966989007) (lf 69826438291503)) (node (node (lf 101715631349897) (lf 10200743943) (lf 101715631349897) (lf 101715631349897)) (lf 9150449853405433594024) (lf 123709622493385) (lf 8658034777)) (node (node (lf 123708011454617) (lf 16644186232) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 12987084341976047943712) (lf 141304224751857)) (node (node (lf 58827831877675) (lf 136351656640566) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 136904835899593) (lf 3309873)))) (node (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (node (lf 11611234469) (lf 123158187999296) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 57349) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579666835849238) (lf 131957099724906) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123709085556937) (lf 111225898279995991999184976)) (node (node (lf 120409073868947) (lf 15301640199) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026797) (lf 16980386011) (lf 2089087)) (node (node (lf 125906229502117) (lf 138548666662936) (lf 125906229502117) (lf 125906229502117)) (lf 96718788228421268019740704) (lf 129757741613220) (lf 3227907))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 130307900350637)) (node (node (lf 7822122132367603810436) (lf 12885426181) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279136281) (lf 1540282755513507862) (lf 9445818464107210014928)) (node (node (lf 1286293) (lf 11274616849) (lf 1286293) (lf 1286293)) (lf 139101174472885) (lf 1135026967093543068) (lf 2105473)) (node (node (lf 100616656707747) (lf 138549740404776) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 66527500755045) (lf 3211535))) (node (node (node (lf 630789) (lf 3391851) (lf 630789) (lf 630789)) (node (lf 62126769446953) (lf 126458199326806) (lf 62126769446953) (lf 62126769446953)) (lf 15906480325) (lf 1957999)) (node (node (lf 18143619768329) (lf 15704342533) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297241) (lf 53332287332425) (lf 2089209)) (node (node (lf 8191210140627843104918) (lf 1786001) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956063) (lf 140202699612375) (lf 70926889394241)) (node (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (lf 7822338331541218279556) (lf 62129453998121) (lf 3277089))) (node (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (node (lf 8855301943827497287824) (lf 128657893703776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 16040714443) (lf 132507192058063)) (node (node (lf 7969822186296669536392) (lf 12080701492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 119311307448473) (lf 17249018041)) (node (node (lf 8265006124671624741008) (lf 17046839422) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309471) (lf 123710025179345) (lf 141304224686273)) (node (node (lf 129204361732267) (lf 109963645616186) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 136905372803241) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489772093574) (lf 8855486620552901755048)) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (node (lf 103366442524836) (lf 126459138850916) (lf 103366442524836) (lf 103366442524836)) (lf 1712209) (lf 131407411994831)) (node (node (lf 32437673615379) (lf 12886007872) (lf 32437673615379) (lf 32437673615379)) (lf 1414164371814563866) (lf 136903761928345) (lf 141303956185273)) (node (node (lf 93469629776035) (lf 105563317338136) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588751548590) (lf 9445746397715736690848) (lf 141303419248833))) (node (node (node (lf 303109) (lf 3260747) (lf 303109) (lf 303109)) (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (lf 8560262138234951729288) (lf 68727060930667)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (node (lf 855785096552431766) (lf 138554572243056) (lf 855785096552431766) (lf 855785096552431766)) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 4093878299) (lf 15704580202) (lf 4093878299) (lf 4093878299)) (lf 106115557187765) (lf 16980336845) (lf 14093889002892771967038)) (node (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (lf 141300197695665) (lf 57731273252903) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226795) (lf 123159530176596) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 132507057823917)) (node (node (lf 47830836387863) (lf 14228168788) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119897) (lf 1777753) (lf 9445818463007429755056)) (node (node (lf 2080595991) (lf 12482723857) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401697964) (lf 53332690001951) (lf 70927023808625)) (node (node (lf 8486322024707362447494) (lf 109963242962996) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 97926090784102505085681668) (lf 62129454243881) (lf 3211543))) (node (node (node (lf 1679517) (lf 3408241) (lf 1679517) (lf 1679517)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (lf 6376005711) (lf 62129856897071)) (node (node (lf 84628054252196339615170568) (lf 16644087928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280873) (lf 66526963769417) (lf 2089175)) (node (node (lf 87046200935750735069642768) (lf 15435874321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672799) (lf 9371954918371161129118) (lf 141304359002361)) (node (node (lf 6789194545579406164104) (lf 117659958689846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 128108608659625) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 99135754527527676485877828) (lf 1630363545496281162)) (node (node (lf 401425) (lf 3359103) (lf 401425) (lf 401425)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 62127843418185) (lf 9372026984762366017742)) (node (node (lf 120407194837147) (lf 14228185172) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637226) (lf 9150593986187708924056) (lf 8658067565)) (node (node (lf 125905424130211) (lf 14630977560) (lf 125905424130211) (lf 125905424130211)) (lf 9371806279240076607646) (lf 130307766132933) (lf 9482770506746634698944))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1486230763086635074) (lf 68727060930661)) (node (node (lf 117108257235091) (lf 11275378728) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (lf 14564368581) (lf 132507192074417)) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 15101239453) (lf 17249067199)) (node (node (lf 56628003282983) (lf 14631108648) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 13208364209916567142438) (lf 3178761))) (node (node (node (lf 7379382255801213173892) (lf 3424613) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 139104127590573)) (node (node (lf 84023517546408279781031942) (lf 1785989) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279021593) (lf 48934106603545) (lf 991285)) (node (node (lf 14966595743) (lf 13422362641) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 69825364418591) (lf 70927023743041)) (node (node (lf 89462576903014139050622984) (lf 123157382692916) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747289283) (lf 66528037642341) (lf 3473689))) (node (node (node (lf 385041) (lf 3539313) (lf 385041) (lf 385041)) (node (lf 106114751766697) (lf 15705260138) (lf 106114751766697) (lf 106114751766697)) (lf 100949364644900102929465414) (lf 61030076833871)) (node (node (lf 101715631349909) (lf 17046741118) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 123709622509781) (lf 1761463)) (node (node (lf 123708011454623) (lf 16107044881) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117051) (lf 12987084341976450662480) (lf 141304358969569)) (node (node (lf 8560118009301034123400) (lf 126456051843126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 136905372803301) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 7315267629) (lf 116561118134336) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 1450129) (lf 3473791) (lf 1450129) (lf 1450129)) (node (lf 1396149973103861798) (lf 136354877866086) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 101553901350691461298487312) (lf 9372022478413690945710)) (node (node (lf 102815008776339) (lf 1785991) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 122060489179290) (lf 141304224653501)) (node (node (lf 99517413531813) (lf 128653061865496) (lf 99517413531813) (lf 99517413531813)) (lf 70922862469153) (lf 129757943210180) (lf 3187075))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 132507057873069)) (node (node (lf 117110136316053) (lf 12214902838) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023607) (lf 118761551593620) (lf 141303419314353)) (node (node (lf 12684894365) (lf 17046757502) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 16980287645) (lf 17114587327)) (node (node (lf 88858040197222780681601030) (lf 128654135607336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4765294659) (lf 1071984270166769830) (lf 3244301))) (node (node (node (lf 630801) (lf 3457383) (lf 630801) (lf 630801)) (node (lf 62126769446959) (lf 14631485526) (lf 62126769446959) (lf 62126769446959)) (lf 1712333) (lf 9298240007368015970476)) (node (node (lf 7896026205551422750854) (lf 15301910628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297269) (lf 66526426882121) (lf 827477)) (node (node (lf 12819095703) (lf 14362001425) (lf 12819095703) (lf 12819095703)) (lf 35738356211743) (lf 140202833862875) (lf 70926889590849)) (node (node (lf 89464347826477860678582280) (lf 131953475846196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840344261) (lf 57731139051561) (lf 3195163))) (node (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (node (lf 7084346957107568115856) (lf 17047437438) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 16040730831) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150418326558640242840) (lf 136904298930389) (lf 13872528070709319761976)) (node (node (lf 7084274890716363292816) (lf 16912449553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 15101321425) (lf 141304224751841)) (node (node (lf 10994520702001000833058) (lf 138550679928886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 113812943986883) (lf 136904835899561) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992683) (lf 125357211287616) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 129758144315562)) (node (node (lf 10134659219) (lf 1105925) (lf 10134659219) (lf 10134659219)) (node (lf 1396149973036613654) (lf 136355146301546) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 132506252353741) (lf 111225898279995991999184944)) (node (node (lf 837756402579759250) (lf 15301927012) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026781) (lf 15101288605) (lf 70927023595583)) (node (node (lf 6641602578041397330052) (lf 139648178307096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421881) (lf 1062977070777794724) (lf 3285391))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 138551887888456) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 7822230220957683957892) (lf 12885991488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953542185) (lf 1540279456911376406) (lf 9445818464107210014896)) (node (node (lf 1548445) (lf 12080021521) (lf 1548445) (lf 1548445)) (lf 139101174472877) (lf 1135030265628426396) (lf 70927023841401)) (node (node (lf 127004935774371) (lf 139649252048936) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 57731273498697) (lf 3244303))) (node (node (node (lf 368669) (lf 3441003) (lf 368669) (lf 368669)) (node (lf 91880723694654925561987088) (lf 128657222615126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1941709) (lf 62129856929895)) (node (node (lf 31338296188951) (lf 15704563818) (lf 31338296188951) (lf 31338296188951)) (lf 106115288703145) (lf 66526963769429) (lf 2040039)) (node (node (lf 1318945) (lf 15033171985) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 122610245099679) (lf 70926621089889)) (node (node (lf 101716705222821) (lf 102266795671606) (lf 101716705222821) (lf 101716705222821)) (lf 8412634141899923931268) (lf 66527500509225) (lf 3211559))) (node (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (lf 14966972615) (lf 132507192058031)) (node (node (lf 7969822190145161576584) (lf 12214255623) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399003) (lf 136903762026649) (lf 16712016089)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 140200551866551) (lf 123710025179297) (lf 141304224555201)) (node (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 127007486189767) (lf 132506789159081) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 129205167022243) (lf 126456320278586) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489704943750) (lf 9150634525732254580904)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 103366442524820) (lf 128658162139236) (lf 103366442524820) (lf 103366442524820)) (lf 62127843434569) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 13422362631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559979) (lf 9150593986187843240136) (lf 136904835801273)) (node (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (lf 9371810785588751548574) (lf 1876069) (lf 9482770506747171700960))) (node (node (node (lf 565253) (lf 3342667) (lf 565253) (lf 565253)) (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769480) (lf 62129722712141)) (node (node (lf 46731190542357) (lf 10200743941) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (lf 8855446076609772716176) (lf 132507192107185)) (node (node (lf 2214830101) (lf 16107044871) (lf 2214830101) (lf 2214830101)) (lf 106115557187757) (lf 16980336797) (lf 1720444884026638398)) (node (node (lf 30239321546787) (lf 109962437656616) (lf 30239321546787) (lf 30239321546787)) (lf 7121298999747529801888) (lf 1612349146718330950) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3473761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 14362001413) (lf 47832447000599) (lf 47832447000599)) (lf 35737953443865) (lf 53332287348821) (lf 1024121)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697948) (lf 69825498701903) (lf 70927023808609)) (node (node (lf 8486322024707295297670) (lf 116560312827956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926681115943859833552900) (lf 66527500755017) (lf 3375385))) (node (node (node (lf 1679533) (lf 3441009) (lf 1679533) (lf 1679533)) (node (lf 106114751783081) (lf 15034171488) (lf 106114751783081) (lf 106114751783081)) (lf 7449747535) (lf 69826572574799)) (node (node (lf 84628054252200188107210760) (lf 16912449541) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280857) (lf 53332287234073) (lf 2089143)) (node (node (lf 87046201075363972919820304) (lf 15436226662) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691405495) (lf 9371954918370892693662) (lf 141304359002353)) (node (node (lf 8560118009301034123428) (lf 14631223350) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 136905372803303) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (lf 99135754527523827993837576) (lf 1630363545496281130)) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (lf 62128917192781) (lf 9372026984762366017710)) (node (node (lf 102814874558611) (lf 14362001415) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637210) (lf 14967070923) (lf 8389500989)) (node (node (lf 99517413499043) (lf 123155503644696) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 130307766132901) (lf 9482770504547611443392))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 14631370824) (lf 1433647) (lf 1433647)) (lf 1486246156249423938) (lf 132507057873125)) (node (node (lf 99516339626131) (lf 12080021509) (lf 99516339626131) (lf 99516339626131)) (lf 66524279136309) (lf 14564368533) (lf 141303419347177)) (node (node (lf 12684861595) (lf 16912449543) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 16980385997) (lf 141304358887615)) (node (node (lf 56628540153895) (lf 123156577386536) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933327044768) (lf 1612349146650951718) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3359079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781505959783715651750) (lf 136353669906516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679563) (lf 9298240007368016167116)) (node (node (lf 87421443301523) (lf 15033171973) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719541) (lf 53332287348809) (lf 1024101)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 12913153249393488019486) (lf 70927023611969)) (node (node (lf 89464347826477860678582308) (lf 125356405981236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840311491) (lf 62129454227529) (lf 3490073))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (node (lf 132503030833321) (lf 16107913328) (lf 132503030833321) (lf 132503030833321)) (lf 14027448523) (lf 61030076833839)) (node (node (lf 101715094446217) (lf 1105937) (lf 101715094446217) (lf 101715094446217)) (lf 136901614182553) (lf 119311441764553) (lf 1144050660230742198)) (node (node (lf 123705863938201) (lf 16107315312) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372719) (lf 12987084341976450662432) (lf 141304358969537)) (node (node (lf 8560118009301034107016) (lf 128655075131446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834057990211) (lf 132506789388489) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 128107668906183) (lf 130857723322570)) (node (node (lf 1712273) (lf 3506559) (lf 1712273) (lf 1712273)) (node (lf 1396149973103861782) (lf 138553901154406) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 123709085573321) (lf 1974385)) (node (node (lf 120407194820755) (lf 15033171975) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 15101288661) (lf 17249050813)) (node (node (lf 125905692598437) (lf 131951596797976) (lf 125905692598437) (lf 125905692598437)) (lf 96718788228421268288241712) (lf 129757943210148) (lf 3195139))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 139104127639781)) (node (node (lf 117110136348821) (lf 12482723845) (lf 117110136348821) (lf 117110136348821)) (lf 31339772715033) (lf 1761367) (lf 132506789224625)) (node (node (lf 1319069) (lf 10200743953) (lf 1319069) (lf 1319069)) (lf 106115557138605) (lf 1008926177527169180) (lf 140203773386943)) (node (node (lf 88859811120685952352403462) (lf 131952670539816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 1908841) (lf 3326221))) (node (node (node (lf 237573) (lf 3506535) (lf 237573) (lf 237573)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 15435874309) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 48934106505241) (lf 827445)) (node (node (lf 14966579351) (lf 14362484822) (lf 14966579351) (lf 14966579351)) (lf 69823350956087) (lf 123710025195679) (lf 70926889525345)) (node (node (lf 89464347826477860678565896) (lf 136351522422836) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377215173) (lf 66528037642313) (lf 3277083))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 8855234388183685070992) (lf 125359358771296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893198023) (lf 132507192090831)) (node (node (lf 7969714099905612644488) (lf 11275395112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405433495704) (lf 123709622493337) (lf 17249018089)) (node (node (lf 8264866511433774596240) (lf 16912621692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 17248821471) (lf 141304224751809)) (node (node (lf 10994736874783114616866) (lf 139650191573046) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118210990497987) (lf 128108474212521) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 126456722931776) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769540) (lf 130857655943338)) (node (node (lf 10403094675) (lf 139269) (lf 10403094675) (lf 10403094675)) (node (lf 12819308727) (lf 138554169589866) (lf 12819308727) (lf 12819308727)) (lf 132506252353737) (lf 111225898279995991730552880)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311931) (lf 14698586317) (lf 1720445434923434078)) (node (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389089) (lf 1892455) (lf 3350935))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 139651399532616) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 1237015) (lf 13422362629) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (node (lf 1302559) (lf 12080783412) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 1826911) (lf 70927023841393)) (node (node (lf 6715398561535624495238) (lf 100067638165556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 111063963566275) (lf 57731273498665) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3457387) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 91882494649641645491191824) (lf 131955757547606) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1695823) (lf 69826572574827)) (node (node (lf 48930482233367) (lf 16107044869) (lf 48930482233367) (lf 48930482233367)) (lf 106115288703129) (lf 53332287332377) (lf 2040023)) (node (node (lf 53330676293663) (lf 15033573472) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705583) (lf 140202699612367) (lf 70926621089857)) (node (node (lf 101716705222793) (lf 105565330604086) (lf 101716705222793) (lf 101716705222793)) (lf 8412670172895966150788) (lf 132506789404901) (lf 3227943))) (node (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 11363464596172608667668) (lf 136354475212896) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714439) (lf 140203907735759)) (node (node (lf 7969822190145161560200) (lf 12214919222) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064422427) (lf 136904298930377) (lf 16712016057)) (node (node (lf 11208532131) (lf 98966247473176) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 15101272273) (lf 141303956250849)) (node (node (lf 129204227498147) (lf 117660227125306) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 136904835670185) (lf 3473719))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 9150666052579047833768)) (node (node (lf 139273) (lf 3441021) (lf 139273) (lf 139273)) (node (lf 101167217803412) (lf 131956697071716) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192783) (lf 140203773485263)) (node (node (lf 1270031589472165906) (lf 13422878792) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105016045559963) (lf 9150593986187843240088) (lf 1153058409375531192)) (node (node (lf 95119098552483) (lf 116558433779736) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751483038) (lf 7047258149) (lf 9482770506747171700928))) (node (node (node (lf 1122437) (lf 3359055) (lf 1122437) (lf 1122437)) (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443753096) (lf 62129722712109)) (node (node (lf 46732801155093) (lf 10201636888) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 138555109113976) (lf 35737953558581) (lf 35737953558581)) (lf 1744981) (lf 141303419363561)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 106115557187741) (lf 15101239501) (lf 17249067247)) (node (node (lf 56627600613411) (lf 116559507521576) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 1612349146718330918) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 139104396091565)) (node (node (lf 47832446984211) (lf 14362386518) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 48934106603593) (lf 991333)) (node (node (lf 10805829783) (lf 12885426193) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401632412) (lf 69825498701855) (lf 70927023808577)) (node (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (lf 117111478853827) (lf 66527500754985) (lf 3408153))) (node (node (node (lf 918828892453732484) (lf 3457393) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132503030849705) (lf 15302606948) (lf 132503030849705) (lf 132503030849705)) (lf 6375989319) (lf 69826572574767)) (node (node (lf 84628054252200188107194376) (lf 16912523388) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288604825) (lf 66526963769369) (lf 1892567)) (node (node (lf 106113677910169) (lf 15704342545) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 9371950412022486253726) (lf 141304359002305)) (node (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 132506789404873) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 99135754527527676485877768) (lf 1630363545428901930)) (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (node (lf 31339772698647) (lf 128658296356966) (lf 31339772698647) (lf 31339772698647)) (lf 62128917192777) (lf 8855513644349823500462)) (node (node (lf 120407060603027) (lf 14362402902) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 14967070875) (lf 1711438235534458940)) (node (node (lf 125905692565667) (lf 125354526933016) (lf 125905692565667) (lf 125905692565667)) (lf 35738356162593) (lf 128108474179749) (lf 9482761497348356702400))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 113813212455107) (lf 139104396091627)) (node (node (lf 117110136283283) (lf 12080685108) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558569) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 1286299) (lf 16912539772) (lf 1286299) (lf 1286299)) (lf 139100906021045) (lf 16980385949) (lf 141304358756543)) (node (node (lf 56628540137507) (lf 125355600674856) (lf 56628540137507) (lf 56628540137507)) (lf 9445602263833815416992) (lf 16040927463) (lf 3178765))) (node (node (node (lf 237585) (lf 3408231) (lf 237585) (lf 237585)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 9298240007368016167084)) (node (node (lf 100615582834835) (lf 15033475168) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974313) (lf 66526963769431) (lf 1024085)) (node (node (lf 12819095707) (lf 14227767313) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 123710025195735) (lf 70926889590897)) (node (node (lf 89464347790445215167578120) (lf 126455917625396) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125908377182403) (lf 62129454227497) (lf 3522841))) (node (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 16644784248) (lf 132504104607917) (lf 132504104607917)) (lf 14027448519) (lf 69826438291535)) (node (node (lf 119309428007061) (lf 1187975) (lf 119309428007061) (lf 119309428007061)) (lf 7084382990303170461848) (lf 119311441764505) (lf 2039929)) (node (node (lf 123708011454621) (lf 16643981329) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 106390194929471083827036192) (lf 141304358904001)) (node (node (lf 1400875) (lf 131953610063926) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 132506789388457) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 11879686315) (lf 14631305280) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 130857723322538)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 1396146674501730326) (lf 139653412798566) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 132505178595529) (lf 62129856913457)) (node (node (lf 120409073901723) (lf 15033491552) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 15101288653) (lf 140754468831420)) (node (node (lf 125906229469349) (lf 136349643374616) (lf 125906229469349) (lf 125906229469349)) (lf 96718788228421268288241696) (lf 127558718357668) (lf 3219847))) (node (node (node (lf 1122439) (lf 3473751) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 131954818023496) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 130307900350669)) (node (node (lf 6641530511650192507012) (lf 12483338298) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136297) (lf 1540282755513507910) (lf 141303419117745)) (node (node (lf 12684861589) (lf 10201735192) (lf 12684861589) (lf 12684861589)) (lf 106115557138589) (lf 1135030266031079580) (lf 1153061708313116862)) (node (node (lf 96218610196643) (lf 136350717116456) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 62129454243941) (lf 3162383))) (node (node (node (lf 368645) (lf 3539303) (lf 368645) (lf 368645)) (node (lf 62126769446957) (lf 125358687682646) (lf 62126769446957) (lf 62126769446957)) (lf 1679557) (lf 9298240007367613317292)) (node (node (lf 18143619768341) (lf 15436128358) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 66526426882073) (lf 696373)) (node (node (lf 14966841503) (lf 1785873) (lf 14966841503) (lf 14966841503)) (lf 69823350956079) (lf 122610245099727) (lf 70926889525313)) (node (node (lf 97318121824421) (lf 138550545711156) (lf 97318121824421) (lf 97318121824421)) (lf 125908377247941) (lf 66528037642281) (lf 3178785))) (node (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497320592) (lf 126458870415456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14966972619) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 12080021511) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150449853405299277976) (lf 136903762026697) (lf 17249018073)) (node (node (lf 8265006124671624773776) (lf 17046683665) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309487) (lf 15101321377) (lf 141304224686305)) (node (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 136905372803273) (lf 3359031)))) (node (node (node (node (lf 73733) (lf 3539273) (lf 73733) (lf 73733)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 8265082710607389065360) (lf 111225898279994892218925104)) (node (node (lf 981886983952629915) (lf 15436144742) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504349) (lf 16980336853) (lf 1720445434923434046)) (node (node (lf 8412526037914533249156) (lf 100066832859176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744825) (lf 61029942616135) (lf 3416479))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 139104396091621)) (node (node (lf 47830433718291) (lf 13422862408) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 12214255633) (lf 4228128799) (lf 4228128799)) (lf 139100905971885) (lf 53332690001999) (lf 70927023841377)) (node (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 66528037642343) (lf 3293455))) (node (node (node (lf 1679505) (lf 3285391) (lf 1679505) (lf 1679505)) (node (lf 97318524526761) (lf 136353804124246) (lf 97318524526761) (lf 97318524526761)) (lf 5436465227) (lf 69826572574823)) (node (node (lf 48932092846103) (lf 16107217008) (lf 48932092846103) (lf 48932092846103)) (lf 136902151184565) (lf 66526426865737) (lf 2039991)) (node (node (lf 53330676293661) (lf 15301640209) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705567) (lf 140202699612319) (lf 70926620958785)) (node (node (lf 128105521225897) (lf 109963377180726) (lf 128105521225897) (lf 128105521225897)) (lf 8412670172896167501956) (lf 136904835916005) (lf 3375401))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 101716973625493) (lf 138553498501216) (lf 101716973625493) (lf 101716973625493)) (lf 16040845519) (lf 140203907735727)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 1414164371881812010) (lf 123709622395033) (lf 16711884985)) (node (node (lf 11476967587) (lf 100065759117336) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 15101206689) (lf 141303956250817)) (node (node (lf 129205167038635) (lf 14631256122) (lf 129205167038635) (lf 129205167038635)) (lf 7896134315035445444742) (lf 9150666052579048063176) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c02a800111322c6c011801f046a22a437388d50b8e07443ef83218f521fdc149405780ae1f9211ac6cb115a1b1c36486c511a223044728197164622e419c800585b60a0a001c143017a001421680c5064222c445481a300aa000c0008899046a06cc3ed87970fa604141a586e5054623a416a834f11710c8621680c511622c1405e814301b60374002842d018a0e442da88b11152068c0ad86e911aa16fc2dc88dd11a22c3c45c82d504e20a8c5838365115a22d4330831506420ebc3bc88e4872322c41c88b048cc3015401180210006000444c827d0fe61ea440182ff04662c5c0d943918cc20e42597c32f11c9198645888a903460d2c36588ad059e0a8a1c8c8b1115219841c84b2d8d9622b2330c89f003a1b2c36388ad11a20b3c0cb82870dca0a0c4748137119223742f78afa885b10b446280050cc20562595c2e904e207aa330c8a90b6a068c06a8b0f0cc222e2594c33b00cd10b60a180550002226458d88c5000a03740a1842d02b12c9e442882c9633209c40a442d81aa10b4587c1611617233436486c5118214a44724b0785b6065c0f248c98e86197c379871f10de209e446888a885b22e445481a3085a1982335c1970505198644f889b003a1b1c36486cb0cc2234446088ad156e012a330c6c70d962344456819705b607a2216c8a900aa227400088990cc210b446a81b11629198621688d50cd61b1c45e88d107d22c1c2f7881511ba1ea43308ad690471694581886e8fbb1b1c36488d1156e23023e8c3d50b2d19ae2fa839288d721dc379442d8bc60e4e36388d080af21a443b4005800a015c06288b1160a22c42e383918dd223520dac89d0006226403881b50f76072643687dc80af0014462805702b31b7447040578b8e2c22002cb0b018a22c45828b0b018a22c40e380dd01b6056c44f8023003e00140ea87e50f4621dc36586f3115a1ce436386c90d8a234446088e5164622e4166833907520a0c1d7836d03321c5c31f8274800b2c2c06288b101ba036c0ad814301fe02f444f889b00aa22740018001113208bc02b88b5020a1f443e987930f2e2c3c3dc87c30fb61bcc03881b510de11743d4884d000a19ac0b088c911b223340e48313040602142aa81588393227c44d837906ee021202bc22f161603140e480dd01b6050c02a889d0002226458a88b102862c6402b80050f521b9443788e90de6016639d87450d92239446685291181015e1c7839107261bcc43787a910060bfa002c22f0286016402b8055113a00140008827109a041c3e887d30faa1e4c3cb879b0fae1fb43e187db1046059412e866b0cc210b42354b19845e0154001800111322c62585c14300aa000444c8b0b16352c961ea8426962b01c458a87b8963b103440ec7a510392c363c987d1020d0bf631a87168393068c11981c9161a06b445882fd0b8e2c1636f88e085fb22c40a18b0505fa037406d80bd00aa22740118021003e22640ea87df0fc21f943d4879f0f4620c442687f510ee09f445686df11c21bcc36486c51182239458e8b1f00e21edc3c987d7164622e40b282cd0e8a0a8c1b888e896470584590c52911992c7e1f884b708d2169258ec14300aa000444c8b1b81962c543e14b0d828608cc02a8003000222645868b19836a2c5e3ed8b158f2e1f4c0834b138e4a2c4641a887511212c3646a80c50dce23120e4c14300aa00040e48106960f009400f8b068fd30ce41d741c9839208cc06e80db00ae227400188990fa21f4c3ea87930f2e1e6c3dc87c30fb61fa403881f5161a22c4335884d0f5221bc36f88e10de62c3e3f687d700ae015444e839302ca1d6c12e4b0d818a2c2e0d688c516131b9c46a4b07881a1184208466b8006000444c80cb036a0fc433585a4960b015c02a8003000204140f987d510be1fa2581c88d10992c06259828502762bfe22b8066895f0f5c2578289066e2bf619a80669043208443e881295f7165c2ca84590c86019a57cc44f043a019a57bc84d111a1f7a57ac1f7061d2bce1bf837d01092bc606480c715d12bbe14985a715db1ff4575c86910a52ba60d781b10f2b1e540034ae7818a0a52572c1ad052520ae41588308e4f1c9c38b482b8f5220aa571c52300cd2b8630b861d0452113c0334adf8f721ec602e87970f612b7632d85a68f231e440034adb8876186a56cc88d0fed2b5e42685a48c7718f431d806695ab0c8c1864ad386b61c7a568c3f3086e0ef23cac0710f2a21fc3dc4acf8f7201c2566c3b90c292b2e05784b295931b245214ac7832e011c0f44ac583120a1a561c0b309652ac65588a2113ba2b0c15682b705720a944d189830d8e1b2450d8ac514252ac656389ef15220acc37985b5156217143648593146e0f5455e4ac795860a9415982c705920afc4de899f12fe1b1c36489e913c22b160cb80b3050d2b0e37985b5156216fc2ea86c90b26291c1ea8a3288d70fc429f848708d52ade1ea81970b2d2ad655b8ab495770afc4ee4ab7956e2aec0cb8ac193ba2afe163899e957b291c2df8a4a95772adc15b82b3032e268a55ccab914aa138c5154ab9899e134c5174ab7854a0a0c55ac2ad13ba0afc4de42ad855a0acc4e04ab395622a2454985b715412ac65588a830b7e2a1a558c5b90b962a42557caaf156228fc2678a429563136c2648a54955f293452f84c514f92ab636386c91489) (ReplayFast.packedGroup 6 0x2304472833908591f0625882888643191403340dd918a1b8c47486c90d8a23044728b230e8e0ae4010801f01ce0c843e786f30f4e21ea02bc37111c20ae445688c508ca1ce402b88b901ba23943b3877911d2237437388d50cbe16fc37988c910de0a443d4884d0b4d1686191828281bb0dc459d405786e223844628b3b11ca2c3c39c837111c20ae42328021003e039c3e487cd0f421e9440688790de60c84474805701ba0a441cc4321803e008407387c50f52222c1aa83210e3e1684584479d80e21e743e0479b8f7a1e6c41e854c86e30dc406f47e3909a223440a4697804a007c24785c10cbe1a5c20847e1804a00842544159902e1f840128023003e16d40ac81d1082222a42478b328f7319bc38e4661919a1dcc36788e488cb11943dc42d58c82019a161c7a70fcd037e36e88c480b3197c2d6400390ea1f8a000c003028602f402c80c5116211943fa88e10002037c0b5c2cb05860b2445488ad11720a9433040df8696008400f80e70f961e8c3f280df11720b544548b2d0046007c16682a30dd2068c46a85c703a1037e00f802101ce1f343d2887901be22b40b588a90dd21b9446a88e90b8e1d1c37945d18046007c0e885b50bb6175c2e888bd11ba234436286c911ca230431f836f87aa164a0b5c2cf0dca23a41a7836f116a1b145974001800222e444c816a960b1904361416b800222e40b58021003e039c3e687a510f20b544548b2d0dd21b9446a88e90b8e1bcc46486c70e76237446888e50672227631f871685ab2cb416a866087f319141fc416b82d6226615282cb058622a4456866186de0ce458643938b8a2c5c45e436f8506065c1c9416b8e72008400f80e70f8a1ea4445816b0d8a23a447287210ef61982000c021003e0b2407387c50f921f343d487a10f4a222c406887900020dbc44c487f90fe1bca000c7390002226637288e88feb01641b8c0c505f71b7c45840df869603fc15e80df062a0bec1b8476d963a2152378c3eb0b511a5e58c871e8cc3150446645458cbe16dc2d3423187d612da000c001073101562a087208003015444e800111321c8438f854904622c52232c0c51162135c582405982860154000889900b20a3458d436f86de2c32082c8271081037e0118021003e039c13e80df0f8d016646280ff1162041445c80590dba2384232816b11d111961a5835b116a1b2c56a88ac82d71b140b542358e8a15142b7822f88ca1c7206fc8850fe9016600181430042007c06f828f045e039c3e287a91116016411a416b91ca1b1c36486cb11a2230445683390cc10566012801f0b6a1a5c208848f11b9016636e88e100b22d0458540df800605643b680bd01be1b7447084e109ce13a446088cd117a08d426186dd11c21bc40b543f98c8e019a0b5c89f1136007437388d510e61c8438f853d0cb2197c33484c111ba23641fc83f5093a160c293852b0a2a05ac21e8067010a07e430e476d8006050c010801f0e722cfc1478b3501ce1f143d4888b167a23343b68b4180aa227400088990e421c7c2a2823716292cf63bd878116792cfe0018b3502b11db647487670eda2cf64728b3b8d8a238259cc879166f21243e6415986420ae40ac43218042007c07383210f892cd636e88e109ce23343bd8b0c962f16d42dc85c711a22adc4544af38cd216b2439c8910f421fec14947d78fee22344044105918a08bc08247d38f4221ca3dcc22f11891e5e439887510191a5e2f285f911aa06b4454422f82b2138427388c1119a14a4586410591620ac40018021003e039c3e287a90fee1a5c1a581050525075e0ab8388820b0d2c3e487a1101a1f143d4888b0286075c47287d70696227c44d8055113a000444c839707320c7411788b5020a1f4c3cb87b900e2117457988e908d31c84234871e90ff1d7c58546978f8a1ea43fb86970dc623a43eec3550525015e39c87630eca238446e86f300ae16d42ea86cb115222f43ee88ac8d2f050c14881d711ca1a5c3ebc75302b11a5e3e487a1101a03fc1cb8315063a0dc618688b483af1f343d288790f921e8440687c50f52222c0eb86e311d205641b7c74707321c7c379824f0cb216d434b86c711ba234431f86ba83af1ce41cc822f03ae23a43b180dd165a23820ebc73900aa227400088990e421c7c2348b1481bb1ce43b1876511c2237437982590b6a175445487dd1179000e0a180bd01ba000c062887f117222c40ad889f11361f5c46681d706960dc41b6836f11d2021458b8b04966717e446e4b178a82227c44d801d0e8a1c8444887a1106a1b1c36486cb0d8a12dc46888c1115a23941f08339059a0a1414180af016a06640c8801b00ce0f3c21783bc83af22c458288b91162075c586c6c511c9075e44f86cb115a0ce41668b17074a0a0c15187790476087c0eb82748faf015444e80010ad2059458687d69663199438e4b1786720b341d44b07865e0c32441caeb0b4d21fe00180c511622c3c58247db87ae019a02bc023003e09642eb81cb00ae1bca065c7a30fc9000e462815900060d2c46280ff0d8e1b2436586c511a2230445688e5019622e419c866111d22b5445a835b0f871bac4584661913e00743b3842d8e2e14c429983918c96019a065c8c5019608d637188e88197050c02a800111320d3c1aa810501961f4c43f87c281b722144414003918a0564462800301b6)) (q (ReplayFast.packedGroup 6 0x65c2f1859696a30d3c38f4b4f8cbe0fac3cf871c969b03141588ad706aa2d2e58482948fd3024c04882df0fd12d2614a8af105251eee3dd8070968f17742c94b458bb61bca5a1c1050ad92d06424884691bb005c08c88dc966b256436289750a3e1b244a848518122023c17284fb16751ebe0b08ad70ac215b2039cb4100e625d436c8b348ac30bec42040738f5e214403b80730a3e14a42b04b418f5e214403b80730aca14542b347af8f5e2c7259fc699167b222c596c88d10c11ebe3d78b2d0d8a25d259dc0b301f92cd63628970966717ac597c6cd12c12cb6428807700e6147c29485629653196c2d24b238eb6123c271856a964302bc1444adf85e202cc17a47a390a61e8c3fe829290a32c8456f47a190a21e84448871c964325443648b1d8dba25c258dc1610ad92c660d685a6962f136458ac48f0ad52c3e3a5835510e60752586c8910ff721d43fd4b0b91222c1643a885095bf254403b8073160a254436c8ade961320e442487fe960b15942b3851916031b3c4ba4af78da62582571c6d712792b7e364897095af031425c4ac784b21a6a474c65d0e39167e3a6859e91bb10fc28948c58eca1c5a407c897072e1e9e3d3880e917b1b7c4a048b987d622c633485a4915b150438e48a98d9a25d2452c48f0d311a7e3b0848f0d3d227e33485a6913b0b2c3794899818a21fe1a68294906306b42d447f78fee22343e2482d95be01c2415c7e30815183e4468ad68887183c30684430855206e3348020902f05741a9839890070c5c1cb47af8ab225623c9c7af00b91e463c987908feb10844a643458772112c1ee4343868a01841a147f38ef21f9c298833c8fcf1c5c29983f88fcb126c582433d867a2ca23f0c45508a2164a3efc45707b1174622b83dc8b9b17442e689a50b9e28c22e6c5d90b9a26ba3e5ca570b6e29622e8c5d1150d1ea619d876d8c961192389c96d0e9225e234bc59711a5174e19d864708c90cee38b833b08c9174651b85d3136913fe27f8a330ba626c227fc5bb0b7a2692232c52515c509f627f858282d709240f541598d86039e11f86b881bf21a440d405786b60152011c22500cd00861aa871e8003238400088a500460a9406f86df116200843838057115a1b5415488d10be622a202bc7070b6a1b6447486db11aa1b744628025003e119402b88c10da623442f585f111ba22f432f83eb0eda1692010c6d911d21b6c46a86dd118a009401084c309f6140c28088c1117a23341f58541096e20cc59384a881bf008c47086df1162037c45686d1054e23943ba88b881bf037c36f88b10dee0a9400088a508ca230436786d311ca23443ba88b9055e22a433581970e26165206fc0df115a1b5436888d111ca17cc3ba88a9057622e206fc7010e72174446086cf0da6239446887710ec61dcc3ba85f10bbe237447488cd117222f446a816b09b21a5a011c8e10002229406f88ad0f961b5c36a86d11182234447284fb00461c1c36f86db0db216d42f585f10be622c446a88e911ba22f445481ad0cbe056457b85a680470004452802300420b6417582ed116222e445486db0db2235447481ad06aa0a4c3fb87a90fbe1fcc073827d11ba0c5444e47cd8f5221342d447cb91c2037c45686d70daa1b4446088d111ca1dc43b187730eea237447488cd11721b7446285410f9a1f841ea88bd099a1f2a3f0c7110b251f362f885f30bbe22f445488d5099a0fac07384b705f61f7a2cfc54103ab0d5439041598046007c0d685c903a1037e00088a501be075402b81590b3d1f2e36f86db0db222c446a88e906aa0fac3a687a58a8201543cfcb11096d198643a88348b3f0b94011801f0e0e1b7c36d84650b6a22c446a88c10da623442f985f1115222f40d683eb0b522bdc0e8405785ca130c38384651182131c02b41d58dee000445282e503aa23343b988e50d9e119446041d581be167c39c8001114a19842e888c10d9e1b4c47288d10ee21d8c3ba85f10bbe237447481d51171174600085d11149198639c82e50dbe1b6c36c84651162235447488c10a821b3c36988e511a21dc43ba88dd1172197c1aa871d0d2e222c44888bd0f521e843ef87fb01ce0a4c45481a3158d167e00088a50986167c46085d185ca11922cfc4c50cc1056600088a505ca167c27d85030a02230445e88cd02b21f822cfc7070db61b6427d85030a02235447488c1117a23341f587e10a8220ac25b42fb911a20c20acc82d0f3e056417d40e78046007c2e180e688cb227c00e80b316020a141b8c225050d075645e88d50d2e05ae1aa82fa81cf09640ea40578da622f42f888d080030dc4470816b06e22384596800108ca0dc402b80c50186039c45c88b111c2227c00e82cd0d8e1b2436288d11182239419c828505060e4e05a8199046b14c403340e791c22cb445886e911aa1b9447488e10d8e1b2436288d1118223941c980e710fe22a443782cf032e1ea41418803062a0cbc45a834f060106d60cb85ef0b29039e59087470042007c0b0854101ce1f143e487cb0f9a1ea43d087a30f4a20c444588430fca21e425b80550e3a08d437983570ba2167c0da47c38c8e0cfc38b432186820cfc19044638b7e10b61f585a480af0dc447086cb118a015c3e1422f832e17bc316859481bb118c1174057915a0dc44708465113e007402b80dd11721b1c36486c511a2) (ReplayFast.packedGroup 6 0x23d400d483991fe006a408c9130035201e477801a900b23b400d407b80f6006a03cc079003500f601e801a807700ec00d4037806e006a3e7c89b003501f603e801a807300e400d405d900e0172038c83f00e11ece42f87b2800f21b400347ad90da1eb23dfc88510091ef640887ce8f6b212441c40718f7e01c23d9c7bd00e101763da805c8f331ecc02e40078f32001a5b6c73f16d912be01684ae95e300c45784ae980662ba2564cac914f9251601e89448ba71de42e948a98eaa22a203ac63f00e92d863a3881a88c7196c231449185da2dca1e1c2ed16c10976045825c82cb02240b241638112058a12dc08b04b506ce01981b2804b00941e14045811a124200fc01f0089010e00f80428927023424941a184320682577c77516e9222e16f85a08127024c5c947df85b62bba04ac0951115174601687de894b00b42e84405807a10121ffc03d07fd100e01e8402880300f4200404d806e0132251c0950949127e04a849e894302542514279812a128205bc029016d02e601480b8817700a405d4275812609d2139c09304e505ce0498278812302440b94179812205e2024c0370091012e01b804a82eb02440ba40d1807203420e1c03b038506f601d81bc81a700e406943d9805a0f6213bc09304ed05de0488176838300ec0e041c5807607120dfc03b037d0f7601683dc87b700b41ed43df805a0f7a0cec02b0339067e015819e833700ac0cd4129812204a25b7c02916dd01de2258076868b00b41a24b978312064c1044b9589ae2b5a5c9c21704ed0af60b082bd072d2e4609d853b00ca0d225c7ca450d8e29325c6cb3d0e3d21a635d84730d850aae1558ae690bb21a442e4b8b832a165242cc88510b12e262a08b78970f139c4c34b8582a20c325c1c51914812e06318863300cd2dfe0ff830a81af035c0384411843a08221e2c6c5149d0ece207841107660f122a3c5470e411e6e3cd807096fb05fc1854b7b8e7a123c59f88ac96f303141558297161212f25bbc20306152dd6194871696e717f45b8c5030e0d2dbe04e812b017506860bf81a096db22b45b1cb3d0d352d86023850301f52d565888ad696971b445274b3384320c2a597c1af0b4d2cb6334871c964b0f242c9487587c221d2094c145025205d2580c6cb138921d6241841e906b21d441a84b895ef1a64426cb2d10992bbe0cb85a095c70f4c2c9464f86260c2c0968ae085ab190c16a464d8c9a019432749798b9e2b1a4bac35b060125b6569871f12d30d3c4ee496580c601843284385818a2d2c4a84383870a01fc1c149618a961c824aacb3f15a5254606284d50975253658e871e929309641a78394928b0ffc237847d0d7908d62998234917b14b429780669153123c32d85c10c461a62446c287050604dc05c488b88aa127a43ec2af069a0a4a429c1ad15dd211e2e4882f835a1e8c2d247f5805200b425947e9922602123dbc5eb0b351c4e36b87018daa2912190c92b0109036636c86e314bd035e43e87b680ef0ee421f407591a60c844e6405f92b2036428f895115ee017c423895512b2036428f89510a32257426286db12ca12d404a808f11de01dc5b7894d07d61b644bc8b6d0a822d5a02fc6d912aa1b6c06c89590a32257428f8951108e214c4b684c500ea228c03b805f12f21c4c34885410fd21c4438088a91122222c3fa8875111a0efc56683d9105e20d442084a90a0612e42b680d7126d22a636d8965108e25b432f895901b214644ae88ad12a91fa636d8965108e25b44bc865f12b2036428c895d12aa150403b80750d221c4c28f895110a61b4c36b871d12c224f444786350fd2221438b86171292201418a832f03de25141a782fe90a725b4262896512d2196c36c89790e26150438e888b111a21045b6856d129a140c49b816115c62522423c95901b2147c5aa895081b325644ba8b010a2a257406c873f16e1036606c896d12b22c0428a895d12ea255436d896510a6130c27d84f7126e253459983eb12ea1b644bc854111521dfc4a481610ada211c424889503aa22f2454c09501261b0c5928b2e90a72dc406c896d12b2255436d8b010a2a257445485eb12ca12d4429894d07d6133404a80930122023c2a08b250d861af43bf8659129222b4448888b0b2621d444684b1106a210425e856d017a05845b04b258a8218b44b486690f3e22b2429c5f716c521460d185a881b31b6c4b28b7312aa1b6c580885312ea256428a895d12ca1d5436686d112c224f45928851129a24dc266848f07d6170406c85a490a71b6c4b28b0109ee25342e0895507d6256428a895d091e13ec49b84c312ea1d5406c85c107d62dcc2d240d9909a214c44688691082205441b840f097603642b84b738cbe2dc636c897896df17c42138425079210123fac095011e22444458875111a20d442084b7162a0f843fa4b6d92da25e43898541162d22a64548960909721d44254b5596aa2bda3e4c8750f912c765b6889295c71dd43f48ae292ab255459a8b1c96032c044a8481990ea2062400c81110012db657585a496d7065c2cc4b69832e078a5b3c4b70b4a2d96575883696c7025404788ef00ee109421383c708092c562668b1496c303d449b4b5f89d21bca592c5f1012a023c5924b5d91262d6e34e886790d2219a5acc3eb091e102a5abc561096d2d5631f809501261dc42f586c296a7))) (q (q (ReplayFast.packedGroup 6 0x200a64dc65d0e3d32260a380d298ef0024005800d18ee003400580090dae322264cc77f0bee1c1a64bc02d005616d42cb4c8d805a00ac2f7859a991331ac4734c698012002c0068c89116e323442487cf0a3e31a21cdc28707360a22215c3b50855325640082969927032425c46978b6a00b401585cb0d2d32461f58950991f003400580090d8a22dc6468c82986330c445b4c8d805200ac19c8288991724bc4574c89805200ac36288e30da222bc16f8286990f1b3445b4c85854a078a2a3c35f0a8d049e1cc812707292ea636388d285cf0b9c5d44c838d962122640c6c7113531fe36288b698fb1b2444d4c7b8406185a47ec25911f931e636788c298ef1b4445b4c7587d62ca2639c4cb169931c628c87ce98df08c42b08b1698db041458a4c6b8a3e1f3a634c6d71185319e0a5817698cb1d8458a4c638c7218dc0334c6185ca317e059828498bb12ec5b285a898b71f8c207438f835a03141f585c90082254441b883b01961ef440081d301ca0e3c14c4c598bee109a62bc3ef07e21e5262ac33f0682019a57fc717067e0d0457f4c53989a314c36b8a5080471c5c2ca813b0045314e28f8a7298a312742124c4f876e1012626c6d11555312e186831304360d22624c30d04360c4a623c31d177507ce119817b03e51046186831104861042622c1970b29310e12c85d70d39009622080249883065c31c863705060a1c09b806692bb2574008800f1141168616e85a08fb712cc09d87da95fb2ebc57e4c3f8bea011c2114c3d8022004c01c4b4789d2135452f495987ae2d1a465c51912b2232c45e4c3b84de1afa61ccb05085930de38e88e90cbe2a3a1aec35d186b199c38f43918c920e42619c635005600b42cc4c318a52230a60bcbd50e41119e233840e84bb0b0415d8a2284230b1460b41d183a60744108825c96bb2d7438f4c2f858a05841cc4c2d86b62322615c3b908960f6a608c34f182130a62f0836e984f0fac20547ad8f5a1e62611cc2308150f8e1f184b6963b16542cc85f107b11ee633783e9163a1ee2612c3d509652ec60468bb098470bec40a4c218db61b7c4f54c1f8e2218525e6c317179930761a78720983718b42c94bc191e6186a15ec34f062e0af2245c48b0c4a1a62017c035005e2f044824c198296159260bc34f18253056224849e98270c74608c161072d24f649e800f002600444244107828602640834c0f8022201a606c0111135302e13783ac981319a45494c078dd6297a602c3d50b351e7e2a4879f0f71300e4e9865f139d1db63b687169803150425c4bff8cd229e25feca7b0cba29e25fdc8730e3d2fe6292863b06752fde513834d13e92fd632f8a1c97e72a1c32e8a8497e307f430b403b8026003c01d4bef8c7216625f6c5dd0b292fae31d871697d306b45874be7891e197434c4be592c624744164489891215aa5f1c5970b26089c0cd4be18cba29b25efc25907292f760d6889e97b72a642478a3497b3177c2f58bcb091e2a425ebcbd71486131c5174bd7898a13345144bd58f4e225a5e9c3eb16cd2f462f58594979f0d6c5724bcd84b20aec1ca4bcb8bbe17c45194bc985d61c1a5e3c35b05292f161f58a2c97870f3c1de4bc1891e103a5dfc08d011215ba5dec5330a6218ec19e87168fd325643f44bbb84b223ba5dcc877110706b444142bf97720b1c15f899c9773268c16089c0976f29cc532854114a511ee238847b08492ed61a6831d07292ece102864e97631234243882c975f02d419b8284975b031425e4bab93da18a44f44ba9829605d25d3c2051702185a5d2cb810c2911de04184770c3a23d41034ba3932a26444548984974305540684b9392d22e4a5cfc34f06b627724b4c72116ea25a25ceca9f0c522a325cdcb7513de23a44f64b998cb6182a5c9c9f703aa276a315c62b153218a45434b7586b61c825b9c47f0d2224ce03f8564925f00ac0148286925701f403c8564924f1a9c35686149227244c49384e309d22632493ca2f09ce2612489ca7d132e139451c490b878e107a047c91312150136047804c9247248c4cf82b112f5248e16282af12fd18ae311862b1509247e4c580c513c9244e4898a5509ae2632481c139096501ce039851d1205246e13a8223122f085c30b4913899e139c4c4490f9142133c46348ff802a23fa485ca7d14be13444cb49079396271c26789d491e705fc47949038a1a148447a806691ff02bc1438285044a067247ec34d055e0e5247cc43b077923d630a821d0c3923ce10c819a91df0d3415781ad05261f5c1ca48c98b7e2322476c73f1159006e46f801a918f231c48348e79186240a46dc8bb11fd22fe45988fc916f239c47c48a1919e23d244dc8e311e5221647588ee90db236c476485f917e226a424c8af110920fe453886c9073235c42f481191a62122403c8ab107d201645b88388f9f232c40841a19146201a01bc8a11009009e0138036803b00743e7409380560682042c23901250136013804c8093009c024404b804e012a00fc087003d010e0438042803f00bc00f4043805e010a009c013010900460088084801f003c042401b924e006a483c90f0035240e485801a91ff240c00d48fd91fa006a47cc92f003523d648b801a91e724ac00d48ef9266006a476c9230035226e483801a910b23e400d486d91e6006a42fc91f0035212648d801a907f) (ReplayFast.packedGroup 6 0x214266bcb0b0e45335662c8c4f084930062628c0099a70abc2de81ad0b4e334642b88010fb920d641a8890971b19745c68978999f07140f14ccd8a8213445738b09175930e661c88908187030c2a584b8999706441444cc981720a22663c35515cd33161098394998704641884cc18a9e1fa265fc4d317a532f6575889311d92d0e0b08b4299771b5449e4cb98da224f21f3c2fb07cd32de07e80fb0136034a65ac34b0e4132ce2128c4f084d32c620283bb0c2932be31b83cd0c2a11f41de4cad86ca32ac0958ad499570b341424ca7865e0c2a64bc7430e39323e4ed8a0f17ba281a646c1390ba2322e00b80b89907081430d4c77850e0a0c09b8c7698ff0a0c63ec32b065a019a63cc287050616542cb813708b231de114806698d70c34189813b0436019a634c2e305ca0122631c6cd13d122f622d813b00cd0fe629788bd07f23156198871692832504008800f002622fa620c937144a1d1c55549378e761d4c513483f926e0044009800f107d30f61538292891b123403a4c3382be15b25fcc9c313a6271c2e083eb16ce196c4e848ef933a273c4de89d3138226fc4e582590ec223ba57fcae514b1106620c85d08013002457f4afd80122bf25f5c00918a92ef60048c3c872300241c84bb38012318a5d4c00917d52e9e0048bbc974b002462040238012008a3edc0090fb51db6004876c970300245fc433b80120cea01dc00900752da60048ba695f700245d9407b801201ea495c00912552be60048ba480e700240394079801201e201cc009007101f6004807c807b002401e4235801208d216ac00905a922f600488bc8c9f00243274ae180122e02446c00911191f9e00487e687f300241fc47f380121fca3d4c0090f510cf6004833c8ba700242e9446580121192497c00915f123ae0048afa80cf002403348e380122b8231dc0090c75237e32d8bd291af13e407a48af889610f21c9c22104ed04b6096811a8343082c115413f8012068419c813f0eea226c4578283050a1b2436388e707262042469c219040d230e36488e6915f04fc3bd88a10ece22143ba889b0e7222bc00d8339054a0b6c16e82cd073e201c41f88bf0bae139c379886f104e234c4028009160e01e40d088c3025e0474185846504320a22469c35b00ae232446386e71071230e09c8c6b017104fe0048339027e06844618beb115e1c5c1c8845b0ca2089c14148cf98fa239a09fc0090672068446182df113604fc38b48c38a4a1f3a45dc13502e922ce097811c915f00240d085d30f9d22ae16d8b68827f0e4409f48a7850a0a24171819c914715042628b4c8d0b04e4142413f8d8e204203ac5410ad500a606280e0801b17e4383400b8d0a31ea004c00d0016002409f807518ee22bc16980289093068c0f4414182ba20b2014c89b00522ea209fc02911a6002c004800d125e1b54424402d88fe1852015c13f02821c82014c00d00160024451889b005200ac45b80750e76229a015c00d00160024451889b005200b401588ab1186237a455c0750e86229e37288ea805300a447188a38dbe01d23fac2d3050d00a601488d70dd201d2014c02d005600a430f85988053003400580090fea201c64b88a3005221dc4338c8f1176229c00d82590d36196c4368c3318fd00a60168029001a002c00486f309861b2425988e6914f00340058009005a00ac2cc863f18fd228e15282c119151fd6006800b0012320c03a802900561a5e167828680eb228c014800d001600240158c77115e32ac44d869711be229c46982890fea22ac646807518fd1fd60068009001631a441c88a711a631e44598cab11361fd42618ca7192e233c379886f19032b645724c69914e234c34b88df005a00ac2ee8596919f003400580091956226c45388d30d2e237c63488bb005a00ac3a988b7118718fc2cc48a7801a002c0048cab19011a5e3fa84c3194e003400580091956226c63488bb0eba1a5c37988a7119e22cc63b88af18f221bc56c8295005200ac1438289062a21ec3d3839504b222ac170883f018a231c27588c3001a002c0048cab18f9229e006800b001232ac44d8c6911761d7463c87f50986329c63b88af005200ac34b828705121bcc18a887b0f4e0e541cb825902c222ac17088a698f3003400580091956226c63488bb116631dc457834d100a31e463f4cab8fea31dc457802900561bfc1434ca5912203143fd829898f300a40158c31865e0a223facc77115e31a445d88b3005200340058009005630c41a6880505120cbc45b87f518f130c66538c69117600340058009194a30c44718cab116e1d046564cab994e329461888e318d222ec65588cf0e9a32b636c88ea99570034004800b18e132a62658ad69863329c6528c6911761d7c61888ce994f31dc45782a5125d329663b88af18d222ec014800d001600240158ca50ff6203465388e3050e0a241718315100e0e5412c88df001a002400588af005200ac14488a3005a1fd446186cf0da622dc46980750f6d3296006800b0012329444d8ca7801a002c00486c90fea239a652c8b3052631dc65288ae9863003400580090d8a1b246184ca580520034005800900560a1c1718807035a1b6c46b4ca384b23286247869c8f5b13bc25940438f5a010a64fc24b07113276101837d06250d4e153835301920a521f3c54907ce12da401c2a7069a)) (q (ReplayFast.packedGroup 6 0x29326e7caa70d96275a6e6ca5f0a8229f26e5c54114e93726141828905c202e26e3c6c714ad35166e38d451515371e36686cf1489137626e8dc7130e13445214dc7898a132c4c644dd94aa28fc26e89889b8b2a1c6e1c6d3149537063678a3e9b7f1b244e24dbd93be27bc4f689eb1152279a6ddcaa71b731b245274db78d8a27526a7cd4f15462a9c3ad8a7e9b6b1b1c5454db395121b345534db18d8a30326d7cae9052536b63628cfc9b571b344084cf988b6185257cc067086a2be20a6cc7d19f1027e0a6809f01a536a636889d89b4f17b41b74da589b61324540854f14c5368e0cb82db0515368642c884e9b1300446c44d9f8d7e1ae411c82170bde09ca49bc93714461d045544d9d80ce0b646be427d893a09f26cdc5ef1ac136662788d909b2f1eb40598457046a2fac0afc1930515010e0af816100851eb605987ac9a2f345c1cc4bdf8eba0b1c5ef4d95848e06f26c9c7650c8936462f08d2e9b1f1b5440840b78966240c05b474f8e9e2a926c6c23d0d7d362e3698a509b13003c00988849b0f1b0435c822304e5231e009800f0022231a68cc6231a3136162eb89b08f2f139c2eb87971ae113ae691858309d604e405c427783d607a410f827696730b2c02086f31672038a237c21f04e90ffe23783fe9b07066463b85988f2f1e5c3794d81847609d26bfc21d061532be3348cae9afb02c414246b38d661ab411542d9866e0cd403342d785b20b5c0244b7f86622dfa6bdc2cf18ed1f9e3f38983056625fa3f3c2c905722772322c7e70c8a35e638b8d778a622faa328c33905061c5c113845b0ca135c63b08d708f4319a43d0889e9aeb1dd45d34d7385fe07bc30b4d7184b230ba662c189050519163228bea95bf0c440a7811c864f0c9c192806686670ccc19880668eef0a0c56f828887f31ddc1fc4215842a33126b7c2af034a1f726b6c88f0f7e25d245ec6cd0da2273202fc05f117931a602f8c6898d7017c6354c7780be31da63fc05f18fd0fe602f83f898f3017c63c400980be002257ec05f15f92fae02f8bea8723017c1c84bb380be2eca5d4c05f17512e9e02f8ba6974b017c5d2402380be008a3edc05f0fb51db602f876c8677017c19d4b6980be2da257dc05f15f52be602f8af88023017c008400f80be003a009c05f002508d602f823485ab017c16a464f80be193a570c05f15c11f9e02f87e68fe7017c3f947a980be1ea219ec05f0679174e02f85d288cb017c23244af80be12ba497c05f125d23ae02f88ea8093017c024404b80be012a033c05f00cd238e02f88e28c77017c31d48b386220c2c0a788b29ad7017c290851d00cd35a60998c5e8f770b2426b86f282031e6408087ba9acf017c5f587171acb089c1444c0d80be004c606432180be15742af83209ac7017c11a86529ac3017c0cb8c450b2e116463b4d5f954a0d545104d5d93ce06b453b4d5b86aa0a524a6c65f0b8225326acc58308a609e26abcb2915da0a5263ec05f18f9355611482270515354e02f863b0c2d354602f833108c9303e02f8013181d353e6a7874f0ea229ea6a7ca7d0eaa2a826a6c74f0ea628826a5c6c913e12e160ab8b849a93308c25d4d4780be149c29580669a8b1b4c5274d43899a08c26a0c7231a7f2c2c2d34cd78cbe335c2a24d3d8e9634ee1aa87229a73186c30a8245040d34de39886149a6b0d341598b489a67017c291852517d62ea2620cc41154d2e0602f8775170134c636789c49a5f017c1ea85930b2e240c22d822700cd34b642a87b5099a15041184d2b8a822d3a694c1ad0b9216a2006c2e90efe0032693c3eb09aa31d4692cb650979341e0a68d069a4704c40484cf982220c422fdc5fb19f1348608280549a3f098c35f4d1d82a6028266accd503bb017c0ee8048982b11b460a429b86b60a6a68dc0cd00f13466433869a9a2f05745d84d158cd2334a689c05f0bee127427e8c9905d60ba40248c59084a0edc2524d11889a10fa43fc2a710fd343e15382bb133d34364e089bf063a23ba685c15307013426030853a9a0f027c08d4d058b7616dc51b4bbd80be003c5de4d03948e340636b89ce99ff16942de85b713691fde0d1824f03c91126236844909410f061a28513025e115c29d415b82b60f0a0bcc17702f204c402380f8826f04dc1a440e1898a16dc1f583c1091e308c11840a7854e131406280a702c22b9c3fb80e099fb017c0088013001e22da67dc423084a11441ee4cf9808e07aa67bc2490077017c01d438f89aa0e3a674c2b1198d32fe3a48ce88d1b017c09580668d171a2c041868c871f0abc1c74c57806a315a231c4d308c532be2e28cbe885f10bc65742118e9a0842608c74d1821304e3ac8c1297cb23545f249598c822562621c75d18850af63a682bc89131364244447788fe11da63ac5c118e90ed6334871e804b0ed40124c538db2314a469c17f11a533d602f8011001e004c41c48db80be0044007801311b500ee008803a99e7293c5558c0114c133c600c819a99df0efc2cd4ced86b60a4a446c01503222232415c355035a30f2231c5d508c60fac41549718bd61dfc361405f80be25c259ac6db0d2125c659a897099d723cc1854ce98a8223a25f3c5d917cd339e0598ce585c20a1a671c355187933865aa88ec99bf325442b4cdd8efe2f2266dc17f0339336616386f2818303040724851960a) (ReplayFast.packedGroup 6 0x163c3748eb79d2a0e0a75ac077057e147c2588eab0b1e17ac6e78eb507360e0a75ac51f0962385e6e788ef853a0a1a03bc2bf0dca23bc37186d90dc235ac28f84b11d560f5428a858f08ae16d430380771aaf0c046e74ab19c2e274a1a1ca9d1476298454a8c7515450c0616c8da280ef38746a78eb306960e040418243047a01dc1158513062a0d0c07f8287054a0b841808a9b14be28e454989f11542265c1f580c51aad0c0655888710d8a1efc1808a0c91df3aac15f86e51d66147c25885150b1e17ac4778e5501063a541c048ef9ad623bc1b98eb71d6923be7598381049608f439586be857f3aac2c78457069616d42e88419163a104c2f085f50bda23bc6e985190a4a3b0c15f87a9067a0e7c76fc2831dbb36fc76dce0f149936fe3658dbe9d9f1b244fd42bf955e1e3476a80091bf638cc44888970fa61e9c15f8a0b136e2a845118bcd13a90e761ce839f0b05348e3c385830292348c1c38247048608f411583430152060c03d44e189c213244c448ef88ae2c7476784650a321b9476b88ee9db31b2443b8a491496291c4d389e115d62aea76bc7670f5123be7598381048608f4477822a9dab3b443648ed394fa2a843b08a229da3292c521876114251e5e3648a4b1486269c4c38a1305921e5a767c457163a374a764cec91a9b3534550875714453b265128aa70eba2a8a69bc47f00252fc65f88d371c5a14441c08d0b014201e2758c3870f1236361258d8c9d573ac4755851f0962115c7648dff1d9a0b7c16c82849d9b1b7c1c14ecb9d9629fc3a68a249d971d0439f8a189d933aac763c51f1c093b163bf8c3a9d873afc37584c100ee054c760c08307153afe2608d070a253af6009800f19fa00446d54ebb802e0ee47534eb994fe133c5304eb78ede19f461d4eb59d6601dc0078ea79d4e144a759c081029e01dc2894eb19d563abe28f8ead8db23812755c345094a005c7538d450a32144c0ab87331c961b74754c56501061b7c1c54ea7825e053c08d4ea598fa0a22643cc87102122164458d30907322fc45b888510da006c40388390e7a3a8e55d8ea196160ed274fc3cd053a31fa74ec2d916413a6e6e78afd859a2bf41414e99953a27cc54a8bdd137139b67368aaa9d2f36a45554e958736373a647ca05191e2682749c6d119f93a4651484d3147d3a1e7438a508e771cec5558aa70e862a8a225c44b07720f62747ce8b1b9d2bfe4f18aff13513a3653d8a7714f2279c55d89ac9d170b641444e3d8602282a6ebcdd71c7a1d5c5134e898da2271a743ca3d098e298a742ca511452292c51f8a471d070fac4a648df953e28f45528a6311be2a5a1e2c6c9078939fe73e8e7f1b713a0605680a09cff1b1473ecaa9153628e452f8a93076a0fac58588b09cf72a7c3118aa49cf327dc4fe89db13f228144d0838f130139de36788e69ceb33f436283209ce728545088a1d18ea2882738c317060134c66988a4f0dae275a698c6d11a6139be36789fa9cdb1b3c52842f781ea0bda45ec565125611fc23883c70796019c36d86f51876377430188bd032637c2735c1931bfd39a633487249ccf01dc1dc807c9ccb0a0c6ff4e639c8a2a9a6d8c00f1b6233f2730c6d113a5397e36f8e049cbb1bac2b24e5b8d9a280c50d8a8d135e29d44c78e439c86307272cca9d0cd22a5272bc2e10509395620b8451093d394e007801a9ca3136452a4abb835a2b72156c2ad13e20a9c51142ad855a2aea727c74514f539365528a810eb62aa2725cb8f1c931b4c3648a888e771cec554873d1541389e04e8e268eab1d545558aa30e9229fa723c06300ca0d1a693caab15461d2c512474f94762a7454a8a611546266469389f28e771cec3a74d27818a349a722c6d113a9390e5ea82109c7718ac71d8a8a9c831b345554e3f86fa0dfc0084e3d8e7a375a71dca9d0c422a8a71cc9af15062a144f483b51c6f2c2c5ee4e35949227845098a451496291c4d3865d19a538ce390871f1bc6197c6f248ef97d60c5447786cb1c631b5c5264e2f8dae27ea716c24b0486185a715c7731a891e0e3c186be9b4b36945284e29933e35c44bf4e278256046a712c5eb1c473774710c6d11c3f273c4e389cb13b2274c4e18d2d1c2d387655c8a3914be133453e4dcf9b9e36de3688db69c1737d45548e0b1555386e36a8a8688c7123c2314e1998ea21344544e17939e271c4e88c75138538560c186e50385384e4d88a05143a2f344e74e1181f203ec09880ba9c1f1b5c4ea4d5d9aba26b2706c2d9059a0a0a705c751150138263648a489c0f1b145544def9bde2aaa45cca8514ae2a0c45c8a309c0b36cc6dac6c51b6937d67018df5154d380e39d874514fd380616e8c5e988324dc6204dff917a37aa604cc09153537f6542866915050afe15f86f2995f28ec5308caf153937ee5548df98d9229426fbcaa90d8a2aaa6fac73f14f937ce36589d8998b0b8c6624ddd947637745514df185c60a0a6f7c6cd151937b63668a869bd72a2c6f4c6d513ad379e5558a610a8229fa6e5cdcb14ad379653b854114b1378e5528a5d0a8229ea6f0c3eb14b5377e54b8a1d14ee29644d88a8f132232fc5ea8d709bbb2aac5308a9d14fe2a546968c749bb72a441f58a369bb31b544ec47558eaa2a9439f8a7a8eab1cf43aa8a809baf2a943a08a209bab1b4436b8a4e9ba736ec6e8c6c50d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x12c428f8d6b078e067c36d86031cd63a946ff419f80ee03ac1cf8db10dbe35ac25885151a6e2e4400c85f90db21cd41c48325060e067c45ec2df05090c1e6d88d6b00ee03ac1cf86df1a6e2e441dc83b70db2145439a8389064a1b7428f85210032005c45e83068e6b1bd439a4db180ee03ac6d88d451c470cc437a87169b6311946a2439f81d601dc22b83091b620e7c2c785df163a35ac36c88ee9b63115c075830900ee0e7c2c78b1d09623a9436c85df0a3e14542f8872d8dba388a1cfc45701d601dc1ee84b10a3e37fc63e86fd05090c262f585f707b503ae03b8457069603ac1dc83b71a6e2e446eb858f07920f3c72e84650a320cc43b68d0d0e72004c73f84a30e5a0e7c3c683a104560c24289853d1dc11cb66d8872d090139fe07580771a6e2e446eb858f1cba11941988d0d00261db439c83cf07920edc1dc834b0b6a17742e988c5060e0e242ab8e9f1b7e39f272ec0eb1bae0f3c6e94d0d848608f411543078a260c24183822b0d6a343270bc1391d4a34c26ebcec71c9534de1dc861b1c5a2b34184851302ae34da6d8c37d0aba004a691c1ff0c353436359822b1b1a1aac685c48100252fc61c48b9182ae3aca39ac0831caa3632075c0eb0a3e12c403b84570e6a163c7528dce8ea70a8453f8aa70ebe289239acec701d50a861508a230eb229f2150c7510ea62862075c41900ee16d425285d10b1e104c2f085f50bda03ac39a82a091df38b40ff86170c36233e21c86908e6b14646e942a1894a115c1cf82a086db01f434842a18e6a38b446182a106da10e430d83090a250db671686ed0982054c5de42a186f20d940b982a106da14ec5c881110272144c18880a1087208146d6889a8e6b1ccc1a587351b7e1e5e5548a9b136e2a4c5508ea313e10e7e22b82bf18fe14ec004839f0f191cd61b2878d0837374c1cdc46506621db2075c4a50ba217d420b858f083203ac03b436d88ca35440ff822a81d7115c1b685530a3203aa1c1c1fb119d03ae698836b06f631f463f828905ea1cac075858286db0db4252438183f6226a1b6c36d1a621194198872b0ed90db622b82bf0a761cac004407788ae0d2c755858f00ee38b41c0836d083617ac2ef85f1163a1454258851f0eaa1b7c1c186dd073611dc3688ec288ef27644e989cf13863a0c4e3436d80320db423b81570025106e1c080771c5a106c28a879702ae01cc1c5847f1cb9106e20c838100ee3aac716858f08ae174420984170bc217b4461841b0a36146403387351a62383469188ee9187143430a847f0d21106625584188f2f0e0403b8eab1c5a163c20d84b10a3e385c75b478391da27f220dc58f08ae174420c84130bc217b420d87358716054c26086ec8837106c76e47338e72382c3d484008837383415f878d0e650e0603b841b0db20e02398cd0d13ad106e28687350c290e0603b8eab0b1e115c1b6841b0a2a14642e88419082e38b469886e50e620e0416c839d05051cc60a4872b0b05106e03b836d0836147c6e7807706da106c6b584b11d560f5422b86e50dc21e0c30383010e622fc23c1ceab00ee163c339861704360a2220dc0771d56163c22b85d10832106c2fa85ed0f061e5a3fac0110fe91e5e71684570dca1e5c1ba8ed70a7604bc28984391b611e5e1a582f10702342c0a480fb1daa1e5c76d47f5918630323c1c72b057e1cce699853a86db005c21d8ea680ef3aac2c7845700ee055c3fa83cf0e660db436e87830aa2146c28c801300ce090c11e822b1a621b7c16c83828f07055c754454f8eea1ea2200c4010a9e29ec3a58a188a9f1d243a68a2088032a045528761144d0e1e52886d713b10db63998eab0fea0f3c1e4801900ee055c2c784571d360db420084650a321594041838704161ea419e83a1045510061a585b508021cec73f4401869616d42a784011b9d153e0ab83831d820e2c2b2824b047a15cc3c1436d8e663aac3fa83cf079201dc0ab853d0b1e115c1a585570a9e004c72a8243047a3aec2328dd704560db438a8beb1b1a3b847268ee315421d2453e4ee38e8e1d0c5104ee19b7e29345548a39154229f43908ecd820a2c5a75dcdcf1d561fd41e7845700ee153c29d858f057d3a6e3998eab0fea0f3c03b858f08ae1b9c74d8edc9d631ea476a4e9b82ae1ba41c18ec107160b642b28243047a08ac74ac51b00cd1fd603b81571d56163c75d851507aa12c428f87331d2a177c36e85651c4a1fd47604e958e663aec28f8eab0a2a01dc0ab858f08ae3a542b280831d823a6c1c34e958e663b3475d85150a3e12c475583d500ee163c22b85571caa3b8c0ab8e951d613b363998ebb0a2a01dc0ab86e70aca1ba476047338e6601da75dc07702ae3aac2c784570ba22c742f687331ba6119428c8ebb1db9375e1c1838b0f520cf41d08dd69d772fac004878d1c1a0e841c58dd7848608aa03bcebb00ed349e6eb8d269d8728ec5308a9515463a0c5554eb585120a0c16880b8880338346208e7e857f04e409d828880ef3aac2c78457057e14541ea8521096212ac28f80771d6a3b842ef8ecd07063b041cd84011d863892766c5df0eaa0f542c7834b1d9a389476183e11dca28ec54a8aa3129a2aaa772cda90da2274c4e7894d13853b3657e8ecc9dc3147c25883d50b1e115c7708ee38c0e3b8c6ab83829d8302047604ee38d2e373a770c51f0962) (ReplayFast.packedGroup 6 0x275c4f98c89035a197c56982a910e5369636889d3139e26744be89bd035a197c15a835b10e62b4a695c7551d2e385c74486d11a56270c26689ca9aaf1b4450642118eaa08446ee4d3f8dfa0a1a695ce890da2270c4e989cf1a56272a666c99d163226f261dc99d138221f44de4c2f86b62e8e15a8ccc842330b468687831122224c44b87fb160a219c3d38aff1d1a323c6de8211173e2b9c5d14c2d941e2a5c55289bb144e311c4fa4c11803e17c42e84bd78db2007a5c3ca830daa273a58fc6cd1405205e51a8abb13491cc636887308f57283436889be89530e9c1d582eb02e9106650186d313f50bce5eb8a2b1ca228fa04dc28905060b9405c401f8b6a3adc2c7841905e6147c28c85d1082617842fa85ed003e1ccc04d8a4d1c1e2a845548a930cbe26dc505851908ae00243c68e0d13e206b469f8ad28137147c76e85190a4a119428f845700120cfc3c68e0d09523a2c14182a505ba02e404d84c10aae156c286800f1d561eac29e8da5115a224458286c9170e3a323d5ced90de512a67068aaf1d9e1b245288a471496269c61689e0803f3adc179851f0ba217b42fa85e1080e14642c783bf0b6a3b5c3718aaf1daa12a4494896f14162a4c55089b714fa288c52f801f0cc71b944f8401f84b206b4157834d10fa1ff43ff87fb01962bac3da880d03a6205c617801f163e169c3d5866301ad12a676b84650a3e102c7678b271b7e0cfc3728289014612a2593ccd91e0912a6438886f164e2b642548a471623269c43e89e085e7115c75b858f05e617742f085d1096214545888c3b182228e45508a7d091e2aa45058d4f14460d3c3738d2194fa387452f8d2100e930ee5888eb705e617842e884b108ae163c74785150bc217743738d4f1bee1b145308aa314fe28ec51288850a8234846324c119d16398a588c6e105e73adc1798b111c161cec28a85ed0ba12c4617984571d6e163c2da8c110bda17bc2e884b11ad6145461d8a0b15262aa44db8dcf1d16288c1a78b110512086c37589f1035a21f43fe8aeb0b4e196430b889f15352c4653e8a391552387452f8eff00aa2c441184c3b8a2a35ac6e78df70d8a3a2c5068a95137229fc51d8a25110a0a2427182c704361bcc437882716a20ed432c86171539304617984571d6e163c61d8a0b154e2a4c5548aa10cbe37842e886070962145453e8dcf06021a5c511896d050e339418e8897054a265c3d38c1098770bcc22b8eb70b1e37842e88607096214546ab8dcf1bee1b1434b8a951546289453f8a3b110a27cc27182b3119111ae32f8b5088171b2450942f388ae3adc2c780771e0e374c2588d6b0816353c3a985ef18763bd4179440b80ee3adc7838dd307aa1b8c70e8d6b0962115c2c783bf08d6282c51c8aa71526297c1f5840b0bde26dc37289f105e2288c61d82f305b23912178c87d05e21ff243ec1ad10f9102e5498a3907d629f455385b50c0e2a84247840b01be211472285710602288c0b08ce5132d11ae75b8f071ba60f543718e1d0b6a11ac2f78ee885e709bc3b783ab074e08ac74586e51dfa059c1794c3b8ede30ec39b84711ca93bf633f86730cfa00441054ee98d8a1b9454a8a61137227cc51d8ee91df911ae75b8f071ba60f5437184b108ae0efc2da86071aae387436286e5144a27cc5ac82b301be11aa5acca9514c22a8c53f8b5914753c1e28a8dd29e0b1b244d34f03983a2fd438e4db19d322c2c6d84f0194162a6c4db8a9313e219a473ecbdd16162b4a108ca07153a29e450f89b30422264a72ece7d15511ad635a83ac89af39745a384d714551cd639087350cd23c025cdc6d1139d001616c8004915b2e6c4568a069d071b1470bcaa3152a298451d8c891d051e5e5058e170f2d2fde5fb8a0e9cfb282c73e834f14453c06502834f14393bfe6e68aa89dfb1b1437989b9056e27ca77dcb750e3922b64748a088f0722b45a88a0d0f06280277cc261045530b615b8c2c805b10e40164bf597ea288277bc2cf05053bd616c8dce9bc30f546e94bdb951e28d45ed8de10815308e6118d429de729dc2168a2e9de3270c4e58b59139d3bbe52c8ad713213bb636589ca84271a74109869889c3138452f8a4d0996265a270c4e1147e135c4c3438587d60d341c24c2793be279c4f1848f184d208e1f588229dd714246728dce9dd30fac43b82f195d634a2079c2f101e52bfe4fe89e3142a0d3457f4ee793be08c44f54c2793be309c4f54ee58ea233f2771ca47147e290c6a18a289dc302b47454ec3977e256a760ca0b136e2a4c5508a23188e27c275dce2f137d3ace75989e09d6f0e7c7024eb3869a284a755c615048a186a5baceab0cbe27bc5ba8a089d5728145ba89ea836f07e403d81b703053aa608a80789d4f064c1414ea393ee0d544ed4e9f83fa186a456ca27142a22b450c4e9b9c4e0a2273fca5b14f21cd402a4e6b86b6278272ec98909a6261270bc35b13e13226506835b13e523fe07e88ff191203e26d8ca0d152a2a744f9866915a52e46501834f14352bbe22b83da910b28341a78a248e6b281c1a78a1e873f147c252430784d21afa0cfc515094903ae1a68a1a80ef115c03b80eb073e34dc5c8819f0b1e0f3c36f86d9060e1cd41c48aef11093436686865f0cba2a3a686ca910cd22a6239acd0d18fa0cc4698430788ca385c033419f80ee0e7c07584571b62)) (q (ReplayFast.packedGroup 6 0xcee3ba833a874715ac28c84650aea0064499851f074603a429e84570b6a163c2ef85f30be2230c46f8d0d0e6a082c38e88910cc2153c0b9822b17d6387c36b8ee28e6b15ac232850f00ee31222b5c3a301d214f422b856b0e6a24cc3a183dd07be17a446188168e8703a436d8742874b0eac38183a48e871cd46b58575078e15ac1d185b516e61d0c3dccddd0f071b3445c8a828aeb143c03b85748e871434566861903fe007a39ac56b0a2a35122b5c3a301d2143429e84570bbe17c42b58b730c2a1cd440b83d88e6b143c03b83cf1ad615d6624801e8ad703a42f885f30bbe0e8c286853d08ae01dc2da85150a3615442aa85750aee0f64033839f0026006446f868b1e26224458283430ad6098436f8e510d9e3acc647426184c21b7c1d581c1043609322b5c5f31e490e8e07485eb08ae17dc1ef851f1ad612c46138dfe820b1e0c44888950ff62c145a08aff02820414173cbdb14fd05064fc89a51466277c43e8a10820b1334216856d1dea2872074c9270a320b9c2ac80e90e721cd2074c56b05ce156403b892708ca3cb479381410a321494797853d08ae392c00b83c90dce163c30380e91b7e29f45268aa114722aa458b81051e2503a6074878d001103a612f833d045609046d182db115602e407483a485cf050449385190a4a11947978f2d08ae01dc1d187390f72002417386e10e6b0cec3a242e78e72180439a8a7d15421d84511826b05cd1cd639c87431c9a15742af801304be1cd4173c33d07560b9c1d347438e86393a3dcc7390a323ac23a3ced30e6b3bb43af84898eb628821d1cf2f1c96050449385191e5e15ac796853d077e0f241d186e108c72abc2318a7d149a297c5498aa118de28e2231c6c9149629245148a43147e118c52343a3924e1464797814107461e34205c0091db90e8e2b589270a3224cc03b84571e5a0064797820d0416163c232833d0f5208ac1d18ede841b143c6354141924e14643a381410ba61d120a0cf2f1c9615ac3a380770a1e249c2328f2d08163c9c564822d041a1464797853d0b6a0f242ee85d315ea2384494896f14fa29345548a931472288c39a84d90f7222545a08489186605042b64af58bba249c2e985ef1e5a0f242b580770a1e11942058f2715921464797853d0b6a2bd439a88910d921f4c4d38a291486284c2718cd895eb1d1c7978df895930cc457a440b8e8e249c28c84651e5e15ac796850f08ae01dc20587390e8a0cf413783ab1e3e30623a3c9270a321194796855d0abe1d9472a80130cfe347a205ce4b155e14f42da83c90bde17742e98c490e8e21bc72e8b270815249e7978dd28e6703d417a456b9e5a0064286853d08ae01dc5668adb005a3aac32c8e8d1e4e004c2af814b1e5e3cc469c80610436085c29d89271c962abc2da83c905fa1ccc3c683a5054a37ec38e8891112a1f4c5a086f3159215ac550848f1471249e49387169e6307fc2328dd29e5f3cb41e78ec69e5b143c22b807718d6007a795c1fb06253ca616f8282902f205c6a24f278aae156c00948178be61d5440b4e8d8aa215540094e739ce6287a5e5c6cd1461205e36f86db1cda3c4c4488895168235142da8b051d1a0efc1e482f3102e2a445e58b17148d3be619182df1df13c9600c85df079a1b7c34581c100ce07dc1268f1d84420c2a77cc30b04720e9a765c3271df2019a3accecb15562a043ac8a269d371b3450d412d8e3a19a478e410b85b204b4144828302160b7405c412d825a3a6a743ca2909c6290a3a3c82705f61cd451e8a63152e3a1c11840eb81d6280a39ac7350e391d163a28aa914461d3453e47459e4a1d1c3a28a189e4b2a043af8a269e471c8478e88e91abd3be60fb8ef89e4327c41aa8a2289bf137c5174ac195820acc15b89a29e3f11c423f86be9e3b287c0ea89ec9e37274c36b8a4a91bf3a1c46f4f198e7e29e46ae889f14ed22e652b8a31151a22e46968a749e2f34b421647cd8f9a205278ac73b0aa6353a789cd0d0e390c1e33f876f060d3c464f68355143d2d8e474865d16c53c3e0fd81829bbf2a5c5488f051bbd3c3654b89bb147a298c4fa8a27071e266a785ca910e7a2a5a3f1cb590fc60d0a784caa30cba2aaa6afcd5f13dd3c1650e835513d53bf66e08a609dcf3b9c4f14ef582c2264276cc3831b9d3b5610283128707007c03b838308ae12c46b58b3398fa2ccc7524e3993d2286c1aa8e389d9f0c8c700468d943618a450f4383803e01dc22b84a50ba231f42c785f106160c34144811907061a32077c28901de0a0a75bca591352285452d8d1513c53a3e52389a71426292468a89e09cff1b3c5234e519cda3434742871f0d9e224458283429993278436789f28b430c8c2d08cc89907320c03e839f8c2a3aac348401f90320e7c00f4b91972238e270bcd8b151924ce041893297af3b2c5eb87831cfe2e4c3348de497b71b3453a401f903237fc00f8bdb096237866138d6a9a7f2a545458aa3137228944f98c2d8cbe334a613c6fd1a7e08941424c11985a2aaa5ebc8911b622c1464786cd17ad2f6e40c8d4497af27a41ad8e3890332f5c28f8c10902f20645828e8d17b622c444f88171bb6297240bcb051032309c40b81ad07d626a26deca0f152e2a944dd8a27177627d25ebc01f0be2177c2f5858f17ae304425885151a7e1b7c36e8d2a90e7283454a8aa31372) (ReplayFast.packedGroup 6 0x249e2cc87f51033147c6df47f583321192393c19b044a33aa382c43b077a185423e839e8d670464624830d0a2635ac1d2813b089a14ea2d0cad100f915ae16e8d9c8a17003c60645059b9e137e2cc819908c735ac6e9440b8022004c00788c709a6217a1efc67718f50f667168b76874b145c74a4383887219d430a43498d8a32ba19dc6f30d8a26e416589988663374c00f82f785ee373a082c015023202bc082851d03323a9217bcd6b054706642cc420b989235aa0f0c2251ad506fe21b80128343019468441739d0e136c26f410b935a29e45ee89e6820b144c2268c7d01ff0c341888243041103ce112834881d32a4c4588a9a803f01dc36d801f0dc201da053c013022e144a00fc0a70a3e392c053851f0a3201dc079801f01d20ee4289801708ae163c2ee8edd0012042c3c640f3814e147c72580a708ca0cc428f85190a4a01dc22b858f0bba17843b683d90f1a005c2d08edc814f38144938dd280ef03cc36c80a701e60cec074810508ae01dc1ef83dd0bfa2b241a285130a32149400b85b50aee03fc08d8081073e1b7c0a286d31d1e29420a2cb91151903fe07980a71c461192079c10500ee392a053c1051a8a01de05386d900ee146408283a510320f2407480a70a4a0ee428986dd08ae2b2419d85f3002e046c03f817300320204232858f077e15dc1cf820b04562fac70f83871a1a15ac36b8a430a8228fa03bc0a70db2115c07481050b1e0e9440c83b90792029c56486dd0be6006400b80770b6a144c097811b00ce14ec040807f028a0e7c10580f30f02356438283a904420eb2079cd2702e608ac18a86df1b7a36c472886cf173e27ea05dc6fb0dea3562053c0f3070611941d28819014e2b3456d821b0e4d029e07986e5074a20641e4807701d204141c185250a320ee42898d07002e046c0a286e31dae03fc303850500fe020423280190b1e082c34787370e2a372411580bb03c203d46df8a4d01b2282c51189f1132e275453e834d014d03fe3b2840a81e70e9440c8017070614941dc80e90a26046c03f80810a3211941e480190b1e041422b83bf03421d1407980ff073e1e3423180091b7e3bfa07fc105070614641d28819079203cc28284570b1e00641dc8465002e149407485130236020403f81a1028a341c03b85ef009a06fc37682a301fe02ec17b40ff97d63ad2079c4570b1e0e9440c801907720f241c18465002e149407485130236020403f81a1028a341c07f8519076e041475f86eb0a1603bc05d80f28343174c19e8607073e09ac0d040f38e8a03cc2f7878d0e2e0c546df8a9315522a845058a2313e2197c6b68b508d632e7c5fb44a3940e283c50289f716c2276a079c04d01e503be5f580ee882f26a452c8b1913c50e9635986d900ee0e0c2328b7f00ee0e0c2328c490a221acc1d28383020a105c2098465066203a422b80770e4e0c2c24081f70d610e961c184650d6614641d2810501d2115c03b844b07b2128c1db8513022e0cc43938b2706151ee6521848f14511ace2c7810501d2115c35985f1163a112c00b8513025e019c3968d3106621bd43b6472d98fa026a359c3a50b1e0414074845700ee0e0c23285250a320cc43b6878d1d961cb4209841717b61a2c35986b187922374358472d88960f642518d23076e1a2c2898481022e004a359cb7309011ac63fa81171e5601e21d2c5eb0b1e041407484570bda112c1ec83b70a2604bc08b806707060cc43b686b10d4e2c9c3594383820a374a184c9a7035a2782082cb170db20412145c193050d041658b80e906121b7428a81050a3e14842da828b003e005c1dc83c70a26046c040839f0f710a2e22b83090a3e35ac258807705150c2658b8515020a147c6b580770be20f3c00f838317b61cb2082cb1701d2115c2f586dd0612005c2fb85f91856145428f8d6b0962148403b85b50a260414145811b010201fc72a86931d8a37bc36f8bd685172ccc6ff4105962e17ac2fb8c2b01d2144c22b86dd0bf2013418485150a3e35ac2588521095601dc2da8acd15b63aac69186590cea1aac10d82190026341c0a283a501ea1d646ff86df05160a940828e5b0d9a372c78641058eb229fc5308aab0a8204125edcd2316e714446244b5b8c52286a593c1f71a1500e601e803909812c5e28f8e05124f147c1e78ed88bd3147c6e7426184de0c9c11540e988ae03a449382610bbe17a41ef4af58dae2702130c2610db203a21d1c6d71395098622b80e9124e2b241d180770aee2bd41ef83dd0bfa098257ac0e90746115c4938ac90aee01dc2c785f304c22c722bbc75506761002130c0190e72143428c851b0aa215dc7468d2700ce0e7c3458260959317ac2fb83de924f0e8c074851f0a2a2b2436e8926959317943708754924f03a436c85150a3e35ac1d1873901d2143403b87590eaa24cc1378f1f1caa1594762814b0d260eac10d861a874703a436e83a291bf2a5c4dd8a9f144e27d45078abb15da21f2455cded15452116193830e874703a436c83a2902f295c36a89c68e871b4c543456b8b6a17cc2f882f30e8615ac77186d717f2273a2b5c2f30ad620dc33080df15d6210c7788e731de61b5c6328a288e87297451f8a55145626a450a8b17091e09645ad88448e6b10b41f58d248ad72a446ed8b66874703a42b5851f074615d437a80088aeb1c4c4e286d31399))) (q (q (ReplayFast.packedGroup 6 0x35aa4a4c205030511ae5518a2508d62832099c13102660a12493c6cd14c1227e0ce817f09251fbe121830c8d571aac134826f0a16019c21884808fdb200414c479783ee0c2a3c8c01312b91e1e00a80b884670234043895307d6103a115c327046507f61958ea6830f061c0fe822a8ef704e403344a38d6634740074493829a10d430d43e988760e0c1ef80a6829b053403343e58c8e11921a4c50b051b045c10541018cde0fc42d240998132147c080427998fa08ca12ec08901160e6204cc0991c95096e0078c0e84670c341858111039107c65bf8464839307fc03341b38432336a0a1c51f1c95040604c8e0481d32d4412c8d191125033e0328d82817f35ec7238ef68133026405f8aa90d92147c5284099817e026439c87a90a321d1204cc0bf00ee026431a859901d21fd406740e980ee02fc04c8635124d026612d80bf013203a41a480ce81d3096c54d825d141609e45508a9301320a3468685b514460d3c5a88891111e224c44b8b050f7e219c3d380e9113e04040a189d4820325bc49488e10b6a39c418b8bcd05fe26dc119817b03e217d40d98a390392122c1f4810084b7026405f878704b60d261668339063f1fd4141425b84f21e1c0a1c0bf1292040e2918bea813309e4686825d017e01dc2da834915262a845058797153627c41ad81c70bea2b4c51c8891111e224c3fd8b050f7e219c07485a7165e122c1f283e90132124c5b540998362282c4b7892911c2275404c8a230f521dec53e848f0d3a084c12d87ed0fde035c3c887b102060c7c71e40999ce221fc0a1809915d10d2613c825d017e01dc2da8787069217d40cb8b6b0c3e19243258d6b09460b6c63b44a39a1a128c4488b050d92291c52589fb145227845098eb30b4a25541598409119125263b685190f190d263c382791a1a097405f80770b6a0d243258d6b0d9227ec4f089a7148e25245858b18929334345698d4b13c121765048ad313dd1e1e40c80be894725b4251425d817e0974249c5250721118e42e889284f309e405f863f00ee0d263fa859884f302fc40c80cf93aa1b5c28f8a4c817f37dc03b8463017e033c6e782cf1071094621d87050a2604bc5d940cf88c609e42498a0b154e0d24550873b136e1b444ea8251112e1e9c06782a5059a288c18e8948819f094444b87a708c6124c1a4873b154e09e450586d113aa26dc05f8aa100ee137c38285990332064469c889b086a019c056810f050a028418a8337019e288c4cb8259069e0b141ca425188c602fc24983490e762a9c13c8a0b0da227543758a931542197c03b8b510e3a288c77f82cd09be1664061c199074902fe231849315260d245508aa70e762a6c31180bf0bea28e47318197059e0a0c18a80c3109e069e06d870e818731d460340bf8692124c5508aa71536188c54984630cbe25bc470873b00ee16d430389b70da227546e98515174a29f44cb86eb14be3bfc41188ed16da1e845b3889104a2069c33080c3097202fc62b446389260d2455082790e7601dc3c385f51b9e065c57e8bef08c52bf651c8a0b1526197c4f88ad31126219c5538a9b115322a47838a7c8f0f124c4f88a9306922a8432f85b504f2282c39d8ad311222c1458c89b689270d2439d85b51b9e1e1c1e286c5162e17d40cb8697147602cc4cc849316be0b24512851d15f9124e3758492962f1b1454a83491546197c1e287871b9e1cec03b85b50c0e145453f8ba5172221bc4138b170e392e9627c8ac297232664273833a962f1bac6f34839832e2e942cc482389862abc561808e8f0f373c1a4873b04f201dc2da83c50d8a2a545068aa313e6197c5698891160a1f4c2d381ad137217d47418a3b0f5a266415c8b5e89bf163431b8c7689272a5451d8aa314c2197c4114445825e144a1a4c0771b9e0d2431684de881b1e74414840c86930d247838e0a881b1034207844509250d266fb82790bda17bc2da8787152a2a9c6d886eb06920f1428a8de68f0f09e42f685ef0b6a1e1c3628a93153628e433486eb14be10b457588930e3a3c1c6e647878d8a3c0203bc58b00ed09e612e858d04f22ecc15f8dce853b1c8438e8d5f0cbe3c1213ccb1704ba16346e7827908b6194c63e8c7f043a0a7418547778d8a0d0a13ccdcf162e09742c6858b0b6a09e42fa877709d60c8c10e8b7319860d2c1b4836703863c3c41c85a100251dde275832b0eee374a13ccdcf162e09742c6858b0b6a181c13c84eb88b6194a13cc7df0f0e1cec0328d830656087475282a505c2330c18583110696045c1c480830dda09e428784eb172229f45498aa115522a9c54d8a39076a2cf44544b918f0e1cec27589130de621bc4138df716ef343438f4b73864a35fa593c8590c152ac64488b0506861b445584b1784ba163432082d51b9e3a9405a8dd295a33c845544ac98cfe09a412646a794760fac530425d803e0cc412e85990fea0e6c3538a0788ca23bc5ed46a78bde1a9c479861684bb0cc400f8599159a281c198801f0b321fd412e860711e614642328225031e1db4661878d1592226a566c19508c92b26479819b044a330c2d0872706d20d9c009425d84ba0cc4554801f0b321fd46f9425d8662007c2cc87f507f2174c3a285ed0bde16d45038a93153626dc51c8a2313aa19a412e8ac913e21bac6e68a5f18721c72564c1ad19a22f72503c331003e) (ReplayFast.packedGroup 6 0x1a4432a481d960a10b451f48198dba00fa3f6c6cf14951ea60078c6e8e8f292c4d389e1188e284a17bc03f0bd60bdc20946b590ae0ad40628c9485ef00fc2f586d91bde00fc2fc85eb0bee1d1c51d82f70a2a1b7453f8a6107d637fc4dc86df0d6a27cc6448ba313311e963eb887c8ebb1504721475181660b9427d88fe8e8f00fc2fb82f70dba14542fc85eb0d9a28c450189af14ea295c1f58dff0dbe1ad44f48c2f131d1ad60598de08d57254406282b50fda20ea350c77d0bee17e402682eb02e2140407d8583196e054c35a460182e2140407d8cb702a60ea22ffc3eb0f4913662a08bac891339ac4fd44759bfa2a3220aca490cd22942209ca830d9a2a521baca0d147626e45128cd913e50bde01f85eb1a89084e5098a2913c233644d341bf8e721cdc3a98cdb17f20dd4008800f002622843a8850a807f00fc39c81bf0a3e084c209851905ee1802209c1bf0a3e104c2f68e4a882700fc39c81bf0a3e084c30280770eda18fc3554213842617d4725440f8eba1d7c53d431789122862109c1bf007e1ce410985190bfe0bde3d4876d0a462fac3a342138bde392a0dfc1bf04260bdc2f68db485ef374c10982f70c0a01dc6e78c0d1ad60b5415142f7837e084c2f78db4837f02642da8a9304261b8c52f8317136e374c17b860515121b944f881ad0daa27540df86590d422c6400f8857174a200420741bf813200fc39c86050a2a1d4c66d852117f2142c0df8413082a11d440c84b285ef26dc04c803f0e721b8c52f8a9300ee17b451c83eb09b21a8417b44d98dca1cdc4f8834b035a34a46b588570c8620042cc829303320aa44ea43178bde3812109c03f1e0e353a01fc5b5066200fc6eb831715422a6c10984d90bea28e46688aa71526196c52f842d160a219445444d9807e26dc1988607062e084c6eb8077013216d43718a9b15262a8452f8dd30dca27c40d68abb10ae20047318ba5081f265c06282b5052d010e26c848f1526196c4b788e10086297a109c03f01320cc418b851914fa2a846eb8b910bea28e424781c71dae288c5498a9b0cb625bc47085b519a2297c70e8043885a0fac42a8b05103a2d04432840f0916084c0218570972300fc4db83311bae026476b8a23062e282c54d8aa10b6a1b94331ca9313e231ec5768aba862f375c03b803f14160cc45508a930132321431a8ed70b32288c3fa89d5062e2e444db8bbb0cc52e465c88464990b00fc6eb8077154e374c6b58bef1773066472249ed88ca1c4415148199c4e144a34bca91086f28844f7887d13690d0e5478a1f13da21f44d94143832e1a5a01fc03f028601dc232864b0546206401f411b8102005c21b811b0a25050e0a1803e860311f423c83bd00f900fe7838dd306020cc401f86070cb2381403b80990b6a1b8c3628a9514fe26e453084cf1b9e2e94372833b177227ca01fcdd306020cc467c8d070d1e08fc1248e050bea16d46b5819519a22ae43628aa3152a29fc51d8a610686123c1f5885515d6207443b840f0de600fc6424d079ba60c0404c84790dc6020470285f500ee144c6b58e27032a3bac2594cf99c0a33e42fa8301013219642da86e30d8a298454a8a7f1372133c37289f3056e2ee43794cf99c0a01dc19886071ba635ac5c8c19517dd0c067028077066202642da86e50d8a27cc5518a9514fe33e454e83010bea36ec4dc8abb15d6373c43b8ba517210c066e983310d8a29fc51d84e30c0e33e454a80990dca27cc70285b519a229841a183eb10aa2bac6e787b510ee2544379851d13320acc0598301144933e67028077195e374a41cc2db107132be2908d6b17662fbc10c861698ab0fbc57848e391c6086c1a34ad38292054c07d4505886a33e21bac37306ea33f2198cdd70132141456983308a0b14145058dd70bda28e42f789b7152602646578ed718a932be6578dd298f731ec5494caf8a3e32ba66dc67f06e61cda66cc3eb05e133463718098995f14145538dd700ee148416a8599125e391262aca230dc6297c1f586e505e227c2198c3311ba5303e1bf86b300f10cc604c833115a71d941cd4331866223163218d6a8a0b375c04c85050c7e147c4628465067e36fa282c0990a0a375c2f685ef0b6a154c2ac8ab91dd11ab633980728a0b375c03b80990a0a18fc46286ab88ca08942cc45059bae01dc04c86ab0d5a1cdc35085048d5b374c6eb80770d5a0bda497c1991ad51e8e184829313c11aae04c86e30696375c2f685ef0d8a2a544dc8a3b14c20fac37289f3035a0adc3d18d288cab185c46985988c5f1d9424bc4650c8e3152105c32106fa082a222c439088a323a240c43915a510c63178c0e837f142c302849701321dbc647867d0642120435581bf08621afc32a892f044e385474e807c991f2b841c14c7b90fa27c2637c01100262042105c50f0415319650289fd046227e261cca47147e10b45144c27935e286c43e89e898330df457d807a981f119403086731aa6086c4624c0d80c235aa603cad905312b261b98ac897f30dd42af873697b70dfc71f8013001e239a407c8910ff633a21dac80f07692f5e292863a8893112425084730c2909060ff8cc2830309040c081c483c7089411081e284bf18f4042825f1aa6186c23c8690979b0b6c19c8b6b9d4e119258bc34b194d2bf6250841e95a723d46b544e794fe139c4cc495d83fa)) (q (ReplayFast.packedGroup 6 0xfac355453b807e351469886af05be1b6429d87551a122a545558de703121c744488b0519f22a8c6b08cd51371342601f8d450d5e34c429d86cf1a070b7c36c8755148e290c51f8a511496150432f871d11222c1468186df1991341e0cb8ef69a0735844d38cd58b862c6263cc19118f1207632f85c1103914ee01f8d450d5e34c416f868505aa14ec667c4570b251abe6a2803f0d5e333c5068a9514c2289469886d9155633540c48d2716a222443fd8cd919f31b7c4f94cd9913221f44cc89b905ca358266aca2514c22a543be816d0dbe321451d89f3133232541c789b899a314046394ccf8dbe35143578d310db2333c01f8d270d9e291c64a8746999f1b6401f877d02da1b7c6428c951cf2084e36f8c950d9e291c1098a3e992b065c1718c78990b14041728706978318b42c9859508962f02639c2ed0e0d2d2628983a50896190c2c9416d8efa13f424e87070b062f340b683a50ebb23ac16a821f0d851abe6a2803f0eba283454a8a4f14fe298451284c51a621b643ac8aab1bce221460e85ff112228ec3fd8661096e0fbc1f886df13e631cc43e86af133226e43c584908d5f25cc49688e518e621f45a4899913720a940cb8491008e07b435781b48ebb1d7473f4c6f8eb20bcc5218a3f142629445148c5b869e17fa623c62d0b2616542258199032234e2435c2c310d530e62258c2f9d5630b6469861a8ebb00fc6a286d91a621b3c3ac89fb148628fc5098a51069e015444887fb0eba0b9436f8b119ac22c423aec759148627ec5fa875d05a635825eaca43147e284c52889c5130e0d3c15e8bd500a930465d8857097f322644c64bf59d66278450989870562290c51f8a1313c2261c60987d7113109f63be84fd0e0e09f45e64bc98f0214045e44899856222625eccd27182109f63be849d04fa03c462c8425076e067a5e6c77d093a160c09a83a50122020403f8cd517771b0c36086330d252e7e0d68c5c8b0309c40f581ed02fa071412482470d8216041d64b91844a019a095c09d025602e25b2ca75150226b450c8a791a2a279a3aeca4f14a2269c51f89870eba284a342c3370d09043e2e489ae807f043c28f803e961f1b5c52342f794ee1d8450e403f807e1b6417b49ed8a4611945f582270e2d0bde0878519021e00fc17b86dd0c1f153c2f584010be617c42da89ed1e36340c1c3865f161e27f44d089f9140227dc1f5848f04b2183c430869c961f0bcc5878b65171b271c36b8a3e96cb2d3c1f58541129a0d3c50c4b0f961e28a24f6c6f502051db64f6810382061db2587c6d7138520665148a3f148634b461c474d8daa272a17bc2f70ae919565288a430e9a284a17bc10f007e16d428c8b650caa0bdc2fe881915fa22e61288955179a22e217bc2f715fb291c577c6d3150522e645c840115dd25564aa8d3317021ce43b982f315de28c45468dcb169e295a577cd8b0cbe238c4fe89f91e2e2802471c65f11c625b24aac2511b8903862a080e091c7224458286d31871195601f810f04a22a1c01f810f04a2370a17bc03f021e094432a8b651b8a233c28c84010dba0bda467c2510eea194616f86508f8718845c64655807e043c12888191a662e0439c87731b8a1b7c17bc2f7141e280c4d089db185a27da17bc6550b6a0bdc3e189a70da626ba3e1c6030da6294461689e08cab29d454089ad13ce30b450c4603951a372c4f481ad08270abc58742f7944e28544ee89a317ea2e7c2a0828b835a3502128c771028b1f0c232410f807e1b640878a9517360a2c01f810f04a201dc28a8a7717b20bdc54a8f0b152e281454885b508262a3c686862312aa27ac169814488270a2c32a803e8517043c2094251821e06de73f8a94821f00fc36c803f0dba00fc0db85f1021e0bdc12885150dbe34aa128c10f1a6108463c0850102e20bac6ac8081196d06de0878dfe83132a8c32f8aaa81272a1c32f8a8c810b024c0fc8085199d046e22d8656821f00fc36c803f04a2046c28a85f30be22d9417b85b50dba043c0c482a505be0b941084189823601dc1288145819e35aa08dc03f0db200fc0a285fd04a20bdc2da811b0a2a1b7445c86cd1bb9046e01f82e30bfa0bdc08d8aef003e0f2c32b84b11aa9046e01f85fd0dba0b8c17b8c0d02360a2c6438189198a14746b582d918ee06dc74f88cf11c50a2e057828b1ad5046e47c811b0805051601f86d9028905d601e807d15f90516128803f05ee180c5b285b51722193400f8c0d0a2a2e943aa851d1ad6051416f82d90dea0a0c10f83a7075e05240ba41459bde05143668d3e9747343432d8a9e97230bdc301803f1722007c1e88657044e1bf463b4b9185ee206401f860309ee14545d284b3009214746b580af0dfa2e441418c7704361124382861b083e10e42024b91844e06343828c8696cb1b7c01f4251807e1b6412848ff949223fc51447478e8e27ea54cc0111ca523fe5218e19147d217654c89b513de38dc42e4251807e1b7412848a985b204cc1d447ed98b61692128c8a9007e35142f8807705ee094447f8ddc84a300fc6a285f105ee1b7c73687ed0e7a094247fc6fd019e0e92454c03f1a8a195617b86dd021d137e5b285aa84a31b3c2448e84821f00fc36f85f30be2013403b86fd0df6094406784df0b32064469c8439086a1954033807f00f604cc056810f196e228606880a08cab) (q (ReplayFast.packedGroup 6 0x1b645fa8be7072e0e4e17180851266183c0cb8c79038a07941c98282872f2f540428655148a1b645fa8be708021d0c1cb88b90b82121c51e4397977e0e5c40c4bf58882100429e89d91396270460189d3137a17fc2628b4d138625f45df8c3a97cf291436c80850a7a1e2c6988be717ea0b9428187070be235125fccad716122262522c0850db2291436f87590a7a2f9c5fa8bbf0d9e2aac51289f3137225a4586887c97eb11043ac86cf14c229fc55585ff14752f9e26e86cf14c22aac51289f3169a2662522c251134a15d23ffc37514c11956042853d17aa284c4e286d90caa294460e889117ce09445fa8a450c1e1b7c3fd87ff08292fd636f8a1314a20d3c525853d0caa335c2c28c1d112220745148449177e0c225f3c0850dbe293c5098a510a7a195460e88910ff62fd44f0887d134e2efc6374bd582b638c20edc2e90bfa1c1a0acc4fd0efa17dc383849d02b21b0c2ca8011043e076c0cd4b8b8bf231ca0adc15b0a323752177c7070dbe0bba587c4fd093a0034469c049196505663be85f7093a0562389c2671715097e31a825f11a6185a04ac6c1012a1aea0adcb0f0e26056a5d1c6cf14191c4e6ea854f0e252d56175850319311c0600780131745056e717870116aa1b5c0ad4bbf8a06011c2fe847b0aca05540a583c290bf003c009801110bd056e29e827b1426292c76886d914a20d3c7818bd51122225c3d386df02b52e8e00888e68e031b5c3688a4f0e0226963b885eb1349115622a84a0971717e435d4b55810a38c24aac5df12a903a632e80e896731c6471948df89d2237a246c74909192cce2dd842c9577170c55d4b1185c2365a29dc6950a752bf61968cac959b0a5406480c71b5d25562f88e2481d31d5c07448e38e323c8a251c119094517fe26685fe82eb009c0ba479f87e21e7a350c6a11791237e2ed8b38915f1d245f3487f80ca359a246c4c5091911162ae844490930d9c77c426180ca0982401c06516651e660318ee08d63131c118466d8d12306229dc59d1745135e22d8d6288830be4358440f8ede336a18bc40f062d0ab613d82ac88571bbc26b43ed888210aa1dcc4b119190e0e1dc88ae80bf08a402f425f8c6a1652077c66d0362169a070c62d0705021629d85190dba14ec077803f010a0db457e8cd50a7603bc36c825f010a00fc1b685750dbe2e0420083ed01c2121c2e08954890f28c468288e281c327ec50089fd13f2038450143ed85e60fb4548436d8c6a164c61c8594810b03bc66a86d90a760214699848705ca119438a8711050a0a0c0548219031a2b6c30b807b06d9121e01f853b01de02141c3825f0db22e0466a86ef09ba371436f8449140a28044fe89f71302276c32f854116aa34f2224c4dd08021ac41cb8e331bca27ac44886611ddd0e5e32f84dd12da22443fd84151a2a197c4b688951682224433087fb072e260c24389dc872f1fec5fc8661160a1fec32f854118022efc25b800107e2315444c86d313d1021612f86d90a7603bc5c08cd5080200fc2ba86350b2a0e5c0428f1b11e6185c32c86df18750e5e5c084011d760e5c5ea86d718050e5e5c086df17aa25b444883971719097e36c80ef0a7600fc528825f10320e1e31a83458fea165212fc6d9070d02160428635159a1652042c2ed0a061b7c02384911702148c29284650e2a1c4412f81870892021421383450c350fb653d8a0914ba288462d8a36800f1e645f283ed000d1ffe3fd82e51622284a3d1ca9711be170c4dd45458dae271a0adc7fb142627144f087a3103a21fc4018a29017a056a243c899018a300450c43978cc21b5c129c9cb12fa26f40628c00814b058444c82b10ffe1fec59b87b5168220340148ad7072e0e6405285430632094c6084415947e284c4c3889913c103be29d80ef0ee61dd439c8cd50db200fc23287150e222e2c24386df0dba2d0c20c82e51c2e3714686896d11222c1420a8aef05ca385c6e28d0d12da224458284150506064c3014415948e291420a8e350a8a064c0238848890f2e2c077853b0e22119401f8487168706642ca448781de14ec66a86d90dba1dcc3ba87390dde385c36f8c131a1a13746878b43090e34563698a56890f25b444a8b4111222c1433087fb090e28645fccbf913cd121e2a08c0100ea2efc2b684b70002121c62a816115ae277262ac99112fe263c2db8c550b4d2d0e26e8a43147e284c4c38a490a822d0c65f4d0f94f628844ca8de316862d425c5c6df0a76119407787110eea1ce466a86d9007e15d45c583871e36343461dcebb0d6225b444888970ff61e9c70987a30dae30ea3d1ca13138a343c3d140ef8a76146436f853b007e148c29280ef0722008a077c53b0a4600fc68a857505ca27b4077870690331b4c5464415948e294420a8a451a0a206268ac53b0a46335436c857513da2fac6f888cf0dba345242ecaa51522343442e4d159a16377c301c6d3143626bc3018a869a1738d45284d098d8621a424f4cd58a761dc401f89a504a215d2609c9fb140227f44fb8a0f1302228c4ed49a58a4618fc011453b8dba14ea3d2ca271502266c5fb89f513761e9460946af8d5e17242e089b48d5f28dc2e189a484cb31e40cb81ed03d209940e246ab93e621f44dc453b9a8a1abc69882df0a761aac28b82d88d57030c1414489948e28fc528898713c2122451489a70612) (ReplayFast.packedGroup 6 0xa94336860f1426292c52889a7130e150460b8d708cdb2a046ae898d194a2ce2307c4c50c1e287454b89910a821eba307c60f0d9e2892307c503154a266c4dd80c5035a35c43eb82988c0731f463f828503321dea2bdc2e5091910be31b84351d560e7c461842f0a26046464145258be63252281c4c50a821ebc3678998891b31f463f8285033202c403344878be22dc21cdc103065e0e6c24386df0e22148c29284650fea026c63f811919861c0c58381f717e2166a243c6350fea0e8e2cc801f0b2905e60bc8b8c84a717046504179890e34042ba86ef000205e469889a507360e8c55282531a190e8e1cd89a504a614ea0bcc48702f22bd2129c6350736281a0bcc48707461bbc00085750c0605e44488575078615ec4ec82530dbe26f21e1c759134a1002129c5411a7505e633084870aea183c34a848d0af6272c4ec84c50a8230046a184b7017a270c1f085f104a6170c0bc899c84a71a5458282530dbe3332129c661139615046a189c30be2131425b83e1180202f40bcc1790dbe094a0bcc2ed008e140c1e18c3f084a05e41e980810941198e1f785a484ef01fc13b46558bd6306a307c4870aea15ec4e989a50d9e275a2bdc6d7090d12362ba86ef0c060002243c5750dde000452389c50af6123444884870cbe29441cd8b4a890f284c2bd8a43090e183a246c6ef000215d4523857b091a197c307c60314a112363fd86ef000215d4523857b0d2a27145098a430c06294440e8a290be2183c2e189a7091a130c26e82ed0dbe011c4f082a70fba356c0d180bd04ee0f0c03f8178891b150433087fb0ec2253c46084b70f3e0fbc36f848d13c1121e2a084868c1f15d437780010c06284c5288b050ff6291c4e2894f11821b7c4f081010b4a0fbc24646039a620e6e3b1839a8af7292c4d28d30891b0d541538acc890f34f436f89e088e3196c2478c750b822bda224c035006200cc62e44199aa21c5a20accfd014f0dfc05343ad875a046464e40a7822e3b5403f855f181e10ec05343ad8d12080c336843b0c390e4e1be8bda849713f42f88706836f02142aa85510dbe0b7c3c085530bd606dc3838c470af615e41c98269075a092c36043938d260e2c1c94413868635121cbc92714ad0d1663189f2863f140465b42658aea052c109c54f1a61052e0a589bf13f610641328ba2836f17dc17b414b8086052c1328213036d09963b9810284271b7c10980850a7a09942a98d271e0622443fd831f0632349c78188910cc21fec35886cf1992289451d85f119b10c7e52784150e8e0b942f98d60842702142a885eb0dbe0bdc1098c950ffd0bde3be84fd093a1c1c6348cb284cb02142a98e6c829714646a240438a3234c2000c00102962aa452f8a93149a282c5578bd513aa010c17b879f1dfe026453e8e4b1ba6174c19c838715422a6c7898b4f112228e43fd8661160a300413282cd063d099654984b707de25bc47089f106b62b5c55d8af10526265c4db82a5008e099217bcaa914fa382c3a485d31541052e0218001029508ee2fa8d608297392c07bced71ba5010e0008bd50086275404c8a4d0d9e2a9c72581030f1a18fc1a240a5832e31e40f440778c6a1fd41c380770b31010e0008a23155e2f544ea8a4d01ee2a9c0a2814b0dca29f4550804300ee1db2021ca0b13e20d343b08a5f125223841c38a9b047626dc02180a5132d08ee54985c30cc5010e3b08a93038e065c1708c7903d2011c51c85c1008507a60f681e9047607120a5c0011c9505163b2814481ef3744000cbd50002052c52389cf068603da0a5c2f706860e5c36f83430db2052c3aa80850a7a104c5308a4f14fe23944b98aab154606244f98c89098a1c742ff879f112228ec3308b0519e62b5c25b80c9018e26641f78ae9177e169c2e189b88827370436c814b0686351436783430eaa290c5288a4b13c2340c02b85f1112220745144397974627ea0a5c6df0686021436c814b0aca11c423f8933071635141c9c5eb0efe0b7c35c864111520b520a5c77f06860b7c042815702960ea419b82d91a8a17ac16a8cce8687153c5c088ce86331b3c53042f79a62153c2ba4007820e25d2000c0850a7a2f54000891d14ee291c46a896314b2281450e89cf098a0d0c54882f7072e2a5c367834f183a2a544488895112e1fec3308b410f4e300425b848d18661b7c4f580c9018e1b4c541839313620abc6b788fd05260c640d48006872f291c4e786cf152a1d8c0818aee8687273c523825101ef1b3c54a400197aa00044df86df13fa27ec50084c513ee250c45a80850a7a276c07b8a090ec21b64507865f06aa1c8c4488661160a300456b8c65096e26041f883ef177e2bc44d085c30b4d03de4fd82511745000636f8bd50caa291436c8401010a14f45f38001138e298c50a8a5d13c60a7444887fb10fa26a41c987cb08922efc45c40018caa1b6452280850a7a0e5c0008a811432279c53d89ad1aba104a000c39717aa021432a8a450db22fd45f38441080214f426284870c1e0e1c30187a3053a17fc3cf8891112a225c3fd8661160a2d043d381410686300425b8ec3017a00041f788190e860b942818c7901ee02a40588c11125503de14280f70682319a608c391164920664d18abb13b91d0e4918acd1c51180e5528437161a0a72243c3970caa291436c8602872f2f540428655148a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac3be8c85178205bc0798c9f047a15cc36040f387f2099c08888eb01e633aa133c51b189505be463885f0e02131c0b7423f810a00b41fc86df0efa17ac66883cc84231b7c04285eb005a1df4108823f01060e2428d83a505aa21a410b8f1c847f00b40428211047e1b7c1fc82670632145c28d83a511ba20b21c5c8db118e217c67a8941107e0e3c12d4319871617ac1fc877d06320bbc5a4811105aa23ac07988f3061615f46c6438b809a17ac1fc877d0a0232145a48111013e2dbc47580f501e623cc1858c9f071208f42bf86c084cf00b42f5877d19a2012c18c82670fca146c13385eb05aa019c389819519ee079a11fc6550c5a0fa42e842118bd600b408b8b4882df3624009800f0022231c42f8cf504b6121c4364085805a1bbc108815b0296099436f8413005a1bbc0ad814b04ca0b7c3c080850aaa154429e854f0896012c44683c302de1d3c367848882df18041c5823f047a38b41d7816f176508fe1d483a702de08fc11c8bb30c2d0e2e1c5869112360e9a300c2d9066a10d431b8d3888972f2417581710a0232dc2f9804c863f0bac0b8831e887f1e041758600842300b428c8d45005a146410885170a1e15542a88d31106a31f4357800e84d71dcc0664211805a14646a2844b005a10fc28c86df0a2e0e94135804d042109ae17485f304d606545e4804b03d908461088d3105be22343a148199b42182a225c02d0a32112c6a245118d9a263a225c02d087e10bc28d83a5176607fc4778d230a22211221fc02d0a32351436f844b005a146440c884d002e046435985130712145c041843e909b00b428c8835805a145c28d83a51a6220b60cc872c903300b440c83891c5a20ae31c83a4903310bc13c8d30889700b428c8081022e144c28b83a518d6112c0a480bb1a8a1fd62cb82270b25008668680208fdf0664144428b952a2aac4dc89f30312322414543cd80960f323d2c8d91242259c416477b91a224644af882c8e471e9450746ab941a1aac51246af8fde0c4234bca9513ae28944dc882b13e5188636186b9047e09ca085ca77135a1724085460f8c522742096c12d1e0a1c822b2c6d113791146212842308a212822a2c697141114164fb89a11406334c4ed441996ea25a47518722879b34c41e1c5f305c60292016c6dd00590e6e3578a9113621764519434386aa2fea140cd110a25038668680e11122224c582886719fe28741408a8e854f3a844584281952226c4310897884270a9c157899c84071b544de4179854e0a52070c2811e0a0a045968f10819b2f5c20c402d819a038452b8a3f005a249c1a1854481c30334016854f1df90336070802d019a104a049ca8d012623b2070c575019b00b437780010a9e05e4445832305be06440cc82130bd61b7c3bf86d91092033407f8747023219043f085930d720f3403e8692819b06640c880e10caa18b4101839b0d9e239c0668700873722dc0668cfc84271b64016817905be1bbc0008323050a222c0cc87df0a9e1d541cd8213148e290c5258a49134e29442e186df0a820c243d04213805a153c377800102f21f7c445819103320b7c1918285073603fc08c86cf0eaa2a545278a7f11ca2aac6f3897315462a744dc88b7098a1e7c10985c3076233e457887a0873710bc3bd431999fa1b3c3804213906a2cb20bcc213005b00b451f8319005a28fc377800102f20e6c68a4203879a34dc13c402d878605e401682511a8900b601683c30dde00040bc82031a8a0cbc3b1871712ca11944f6821d1986026a101c3c304063512249c60f152d0f0653a8a7b14f21f0c4d6420382f2100401683c304061b7c68586d3060b2a0c5438a8d135e170c71c42819a1a1c8a101c6ef00020cbc3fa8df0805b05e4016825107863512066c11901020334101828119862e141824203823202845d084a2819b02a406680a0805b0f0c0bc802d1a8a1d8c699402d8dde00040bc83c3005a35141028015065e329c6628311022218ec04d88ef113d00b6377800102f21b7c40c8493005a0a0c14482e502560c4418681ff04060e241e0808100f21a44056839f8a0a019a016cc7d065610d41e08c870232046c289802d073d124e3778001092606740d98227044a23bc18544938dde000417181930782321c08d8493060a00b42b2839f170a10d463e430582321acc2898305086a1dec14243c1823610ec3828eab11860f0240cc32f1a66206440ec6f9050520663fa819d044e23bc5bf47f5832611921e1c6d907851f5e3208ae28cdb018c33647cb954628ec2388a9c8cdb01843294603832225221e1c6ef000205e430183c30bd619b40c882bf11d519b63d7866d0e8d1ebe030819911d51d1e63e8067022203fa3a1cc7d18fe0a140cc812b01fd19b63208cce8a070fac69444878cd217245e943c38c060f0c377800102f20e6c36f84870a4a377c30785031486284c5258a49134e293c2a086230b8609645b1460f944e2aac5528a9f13ea26ec73d853b0b862aec4268ac68a07121c29285031432279c1aa89230cd9140e2a088e311221984243854109ba332456b85031305121e3c582e5090e37743678a4711fe292a301c6ef000205e41cd86df0c0617ac07086550c5a0f7c2ca81910332115c13c8c7d00ce34dc1c48b8500f202b4251460382f21bbc000852507361b7c1e18cc9085e09e41a5857b0c06) (ReplayFast.packedGroup 6 0x387429e80050dc20a3428f833103b228e41058a9314be288c5058dcf1c0a08c43168c4510761b944db880118f50766002828d0dc21b64198851f0ab2098c0ec8db50d8a18b46228a9514c21b941ba41d98abe15740ec428d8db20014134807386421a2403942698db215642a98e1d0a7a1b8428f848083b30eb46d640058a2a1b6437081d9000a1ce428f8d4f0ea60a341348348851b076400287390a3e1b643a98d4f0dc20a341a4c03f0a4235ac28e826f0aa23422146c7390a3e1b643a98d4f081e0dac39b867d051a140a183c5bf0b8a28da002c51500090c0632d8623103231d217bc5c508590016371800484d31b643b7840f06d61cdc33e8348800b001436c86e10a3e126c1988aa71ad6373c36687af15110016371800483ef09b40c981ec800b1b643708d6b0a3e00140ec803f04c607dc3d78db483ef38743628a95154629fc53087cb0b7e36d430f87e3033233ba002c6d90a3e14746b581d90dc207dc1b5832504d2098c1f48803061612c410c80050c0e166c702426986d60cc43b7826f0e6e19f424f8b730d8507de28e8d6b0a421b640fb84ab0962098c63e880308963a94142837f06f6027c0c98177009a1cca131c6d90bd107de36c851f0dc207dc19882631c0a2314497859a84c71b646e741f78db235ac28f851d0dc21e3c0fb837b1b9e31f47028ab51c3a1fd42da86f310ee2bac3bb41f783b21b8436c87370d66373c63e830b03ee07ec180868e849b063c2ca41d98dc21b642ae855f0aa613fc28f85211ad6147424f824d0e721d4c287826f04d20dcc183805f05aa08741d3860503b22b22126c5530aba147424f8d6b0a4213fc28f86d90dc215642af83310a2e142c51c8a5f154e2a4c33f826904c60bdc1f58a23012a1af4505831d0e5e187c16a821d0e1e2a2412688870b76214228bc4ff0dc21b6419885530aba147424f8d6b0a42147c28b867f04c61af42a8c2d51c09145e2af855d1b590bde2a9855d0cfe0df417b451184d236b2287c3210a073b943c842698cfe1dbc1348094840300441008e3f061513fe36c85590aa63874370853d0a3e3c5424d84818d8a2a545308a3b07d6120224dca9b15422a9c311849a862f0c5c769449b9472297c54d8a7d154211c4549428188623ab208ac1150501124e55185cb1515122655189b9158e2892243c58b003d12065518a7f14c228ec5ab8b2288df1ea4363850a861f2a6c5448629154d0bde6b5851d0a1e07dc131849f05ee0c3a231c2e31bfd112e752832b04320c4221fc413196d10be6278450883b1a1c2404413826a05da1fcc0ab09650f3674d8a24874b017c11387c0873b0d944c041fd85c607f21c7c36504b50e2e3ff8a9486cb0fac69481ad0d690c664fe89fb13b632a44c041b7836e284a17bc05f0d790aae512835513e509f64e6826794ae27a4155898e84cb03c4024424b97e62a32120ca1913ce30f44e5423f8c16118c38f42118db6052a106ca3f1486284c2cf89e082b72ff4540414b8db2010a073c77d0bf23342042c04705da3842021c6dd004300b437780850042056c0a582650f020b7c1258412804300b404284fd0042010c64c8b550bee127416f8b0f0aa2344c1ce80e6808700b40108781010a13f40ed804311160c8c16f884908de092c1d78285036605c4095831082db1e0427e81db1792234a0acc5111331039e27e87810be2076c28b832718d6039c1858111079223cc0338b7316390086016808509fa00843be85f7093a1c1c36f816d02b20bdc6428551179905b610885550292160a0acc02d010a00842fb820d0bee05b42a8855502b2190c1d24211993e099c1c4420d84fa145c1064021805a010c18c86df047e084412085191a4e008436683048483010c11f8211010a00b428c83650cda090463e8653105a08746614241805a021402183190dbe08fc108851904d6008469385f1069613f424c83d3083a0f8412043658be20f32135cd27092509066868b7711222c143678a47061216b2108c02d04d60e2c1b2851718fa195c030824104210e2e4158364847f0c64021838b047e0cbc6a2438b8632010c016808509fa17c428c838b079a0fa424c83d3084e0e3c02443e998fa35fc32943cd8b2a164c0c8819907a61d1a1c7c02d0a2e15ea010cd27152a2aac5518a25137227cc54e802116162aea1c5c42f04f10d9647783a48633010c016808509fa14942fe82e31c561c1a121ca9515562a8c4f98697137206243fe85c31105010e021802c836f28544ee8ca91305039e6758596818706b432f8bfa810b00b437780850186056c0a58265036e104a061c02d010a1df4073831911160c8c16f828507160d94061838f009604ac18881b30bf2090a1c7cbc9087e17e402640c38186222a1c5c32315aa0ea40b8812a8633021401683f91a61043e27f810f14610c4e52b8a31150627a428189ae84871df417485810019039e042802d07f2039c6a2423f861a0c2c08881190366026a087c10f15050846113872c82df286c3a08e38829b2eac788835516b503ce62989d881cf00b4042877d0bd61b7c10885510aaa08fc0b7838b01e6039c64f823d04861f9435d86430299039e189811102560b5440180670936039c3f24313861a0c4c63e82390fc903ce2aa85eb0efa0bbc2bc80f3193e099e11e86c082df08fc01682110aaa154429e86df010a)) (q (ReplayFast.packedGroup 6 0x636c800080ef0afc04d4029943a28cc65189b080031b8c066800500521b840004029800a374c014800501b21a041ba80771b7d036600280cd0052098c370803f01b2097c55640cd805203641318005024203340ec86870872144c0d08111073d0486090815d800a374a090c0290d920482066c0cd08ca1cac5bf4121800a0484343839303e1048606c800506fe1c0421c8c1f019900a600280291ba503de0be81c48053001401480ef9dae392a04bc76706d60ca438b8b7308c901be0938d1680531b94370800500de0004014862f154100a6370800500de00044f88a2300520a9415682af13aa26dc1978b6a80530364370806f000a000434a80f708ba297c54989f114462a6c53e896f12522384557815d0f8e1fe4419884f10c60a3455d89b7069227541978029065e196c59480ef165e198c0f98c570242025c6e48acd172e2c5a0f9c65b040203bc5d88acf0d3218943d8415d88ba1a5400280011526288c52f8a7d155e21641a489d5065e095c41b883b0cc22bac3de8843157626dc0ae80299566065c618828301460b84014899682bb288c53e81f30a8605742b6425793aa0cbc34a80051526288c53e828d03e6170c55989b7032e30c414180a305c2265c09580c500522c1c25d87c50696168c60341f38cb60be4511896f1252095c3fe886715d6080456e80ef0cc61e7403888250fd607cc221425793aa0cbc32d8a23000a2934724825715ce0a4c4cb81ad136e065c170828284af25bc494834b06a2329c583879d03de0464412844308ca0ec41c040f786fe142a037c06f0d9200141de8a4a80df001470486e1000a2abc07b83730d921a54460894f1212290c52389fb1426278455e865b06fa01bc29f83e881ef001407b83728403095c313869a81ef1a543708005060e080419786e1000a2abc1ba8ab50de621dc43c8aeb166e1b241978a43148e284c4f08add0612065c07b437f822e0dfc2918c6a869300147184321806a00c425d890c84ab189c12a869a81ef30c414180a305c200a44c340d98db203dc06c86e301ee00141b940f7800a03dc6e9428d8a86324a116c2b3157d03de07b84b50dc2001411686c9000108b607b828d045a383a146c6c901ef001452680f714263b5c55640f78dc2098c146803f01ee19fc3b2840f047a0f9435d40f7800a0a343708263007e290c07b853f149a0d241908005070e2c02190c0051496293455e89fb148e24244a788c1096a2abc524865b06420df615986f310ee21bc5758ad90cc634d21a4c005171d0a360028a4d1b7e08b6197828d08c903de0028a4d01ee0d243708005148e293425a8aaf045a0e341be86e507d90df600283bc86930014526834901ef03dc50943498dc2001452384b5155e2934131837d081e2af452583ad1492196c5b383ef07e20e347258dbf06920cbc37986e51569103e33f87650e6d0fb651f8abd13f60fa6509894f1182278475982b30de621bc56c82fb05260a540d780c70192315c25b40f7800a03dc55643bd828a36fa1bdc97b17f2267a101c20313d1098e36c86e10ab20014131800106ea1ca420d4375800a392a1b9c6c9147d0c1e3648abc84c70c1c13180051ba61ca40814349929e2304557887710de2bac17d8add09722bc4190c6e513c10c1e0028aac84d336fc0004263800a3b6c100c0051b7d06fe1838a330baa2a42053ca77148628bc3588a54800b303405380051d5e041616a8da6814f145436c8005037e029a039c0731399029e08286d904d235ac28f86e104c6029c057832104010cc602f8d6486430eb420e84a2814f098c13486e10a3e35ac36c80a7040300fc3fa8e04814f147c08286d9075a1074053820108dd09a6082851f04d214347568d6b0a4232bc5d98bef0d1230b2134c51f0abe157408286d9075a39d2082c6d9020a147c13441058a2a1b640028105037f0f547634105820a06fc75786e1007e1fd46b54281953a2a8c5cc8a9484cf17843fa4105837e098c75781050dc2080600283d51ad614740cc832b04ce0a341408ea50402004c2568174851f06442cc428d86fa1e5a140c083000a0f542d087f5031e07ec2fa8e1484cf0dfc08b8c48837f001436c85591d5e0f540df8a9b1542099c5d289971ad6297c37287f513e217d42f080c5136e2a4c55d81ad056a337a133c6d9037e147c731402982c20ac401441bf800a3abc1ea85590a7a1b646b5851f04c6208c5d286e50fea16d42fa833b10de0bec3628a6113322e544f94025804a20841f640eb87ee0ef2039c9e901d6099a002c6d9037e0a043708073007e001475785211ad6147c5d98aa717721652140c1bf000a1b641d6841d0a3e0766053850a837f01cc00286d903b2147c1408673088a14540df428183b2147c36c82698a2a353a0ecc51503b108c651d86f114c1076637086d903b20cc411882690f5e35aa134c1d905020012118c6d9000a07642188dce83b31b8c0ec420b83322fba0ecc2630dc201cc362820b007e1b6470e851f1b6a1b944f981d914762a8c53f848f152a29841f5830716b2352440a80df160621dc2d4828f0de5082e00283ad083a147c20a41d9877e24bc2cb4073800a01cc36c81d904161ab478a40738db208c40398004846300140ec820b0db2154c370855f0aba09a4198851084171d9c5d341d98aa61b640ec851f0ea5076636c85590aa6) (ReplayFast.packedGroup 6 0x4fe2fb86db03d9026e01d86df00260044007802706fa1b7409f883f09f6026c40380e702ed026e1be813f107e13ec007801100261b74463809b0f521b6c67a83eb0dbe250401d88db098236241aa81ad05e234a44028857100230f449e8ac307ae15ea09fc6db19ea1b7446386df128204fc1c7409b8dba231c36f8941013620fc09f825b06ca1b6c67a413f86fa004c008800f027e102c45b413f8bf213046c4837d0076236c36f894108621e443be84f30e0e0b8c65c409b8b0a0df401d86df00260044007802709f61b7404d87710efa33f409f817785da10fa09fc00f0022004c1be86dd0dbe009c3a88cb88137003c008801306fa13ec36e85850dbe009c5c58751197500ee26080130022003c04d893d027e33f401d85eb1b5500ee0bb803b10bd05de0098011001e026c49e82df0efe1c1c09f8cfd09ee39da01dc03b0026004400780270262026c49e86dd118e0b7c3bf87070db633d46c4825b0dbe250401c85c907d620c442a87b50f9e010c27d84f3107e13643c841318bf22caa04dc0110026003c3e785d31d25021627e8084807300e436f8131099620fc237809b001e004400980390dba231c0138b55063e217c26687908263003c0088013098600e41e186dd118e132c41f846f013600f4013813105ca24f40bb8791099a217c2fb842307aa363a0bbc0390262132c41f82e5127a003c008801307861b4429488b68263132c41f83c30986004c008800f004e2ef407d80f9099204c445b852902ed132e237809b001e004400984c300721b74463803d004e1354268885f010a1e42264c3c30986004c008800f004e2ef407c80b3197111be237885f0072004c008800f004e1b7c36d86d90dba250467a8d89118e0fac26684d50f2220fc18f88db0e960d544a644c180021fa2237c03907860a0475e840b8a3e1fa21e1c03906fb1b6c0bac14b0fd102162fb8c508073142c008800f00260f0c00d808509860df401c86e70dd614f467a86e31282362432f86c50d8e1b2c3648c97116e1ea449e88e7112205d4582885f163213a44038b11107d0df62858011001e004c463890f09920df447343c38a16130c1e186e70a190f0e281850b0786004c008800f10be138c3c8840b0986330401c43c38a16130c0088013001e00f40138423084a12743c884db11ce0f54237408589860044009800f007a009c2da851119ea021428585b90b8a16fc28740858a2233d42da84c30022004c007803d004e2ef4260801b0b6e17042e187a910be201c21186df07aa0f0c4738085107e132c36e88c689831b7428b885f09860044009800f007a009c2da84c119f6144467a88110b7a201c36f800d084a12743c888c703da134441f44c18a2e217c26180110026003c01e85b5004e109424e8791084614445de83d50db2052c4738563098a130446345178a2233d40098011001e172440386dd118e133426a879101ce20fa288c0110026003c28886db113514460078011002600f426185b50dce231c013840b0a1a1324211801b11ce172c1ea87a88a1f026c3d4885f084610941ea849d11ce136c3c8450d8022004c007803d004e102c487849d0bce10920bac07900fa01ec0ba837d8a2a1fa20bac37d00fa01e403d817500c601943248349185217c4281417580fa01e403d83d5007a009c2508175084213dc2f0850381321fa2248c5150f9d07b627d804709220bb421f808100fe32cc35b85fb01ef03dc0f641d594c21d640ea44ff8ec629ca25dc3390c7e1de438b40bb8dba1b7c5e481710d420c7c04080ba86f713fc1bd84bb0996269c5238be9149512ee4c884bb12f513fe4d48a5917d229721bdcb4d06f6264425dcbe913290246659808108f6160c09a80908947255c0008976893708b424bc4e30de5120632f85c108e511fe0aa80fa88e732f4216445d88ae14da229ca270002285a222c00107e107560ea899888871b3425c898f018a27a2220ca1913ce263444c8a0083ab28944f98aab1bce0752218c80f0b3d075640781d4883f2fe44f2441d86220c2c0a78c9e88370d2c185841597ee1104751440f975627ca1fccb9d15550fc65338a710c5229aa1f7ca710d9e29021f6ca610e8228521f4c08304e50f9618e870e821304247404137989204dc18642bd857a279a1dec96d1d461c7a15ec9bd12fe277415e89da82f3272c50c89e706aa05e21d8c71f075b285c1aa89e4873f3a9c033439389f60fe21c3c14b14e50e063308c9086ff0664033437d8c7e369a1bacc5f00be35e21b9c71518c10dae50789fd13b628044df8b8913010d461fb83c908410d26033839115c50be617c8a70862f114c20f430995422a4c56e8a9a860f0c1c520409980020262183c6c914dd0be63668a66838b09240e242b18bc2164a156c47308fe160a146c2df175d0a062f884f71a5d03f605a82e509f635a407e42698ee20022131c3390eea1c5a12fc7730e2e14b45f54257842229ca100c14b13fd07ce00089fe83e31b444e441d9976616640cc81911a7211340334025804a0a020d0c2db1ac1057636389e8828b0b8411d41218bc63582000c6d9000103be158899681b318cc48b86ba819b1b24748409b80262a6204bc5e3188900160ca88ea800300146e985190dc61b640ae86d9000a03bc0008317028a001404b86e104d1025e04b80050422000439c8497062d))) (q (q (ReplayFast.packedGroup 6 0x1b24544825114cd01d603a80370d9e1b2455386db029629c203ac075006e1b5c36489d5134a272203ac63f00ea17ac134859280eb01d40cc8465060d01d631f8595006e1b2431f80bd04d22fb403a40bd8c7e2fb401b86c90f6e166c03ac09914dd00de01b844b0dde01d404c8a4080eb112c3778e4b1b7e040c1e2403788961bbc72583c51b7e02f4525820d14861d6c01b8a1300ea187c31a82d30c920e443258a49134e175c0b9887710ce15ac02481d905fa0c141a4807903220afa1a4c3910f3216443b68a40860b0f241fb84230dce141a17eca43145222bc3708a5083b30e442c682be82e7269c2b5817280eb02f4525844b0dde392c6df83c5006e284c106807482e71bbc182889d130d01d604b89a706721c5c3b38a5100ea1784081c17508ca290203ac5d714861d6c3dc81730dd2278415b86f310f22d0403a86e7147d00de248838d017a112c10686ef1c960f146df87190f1a040c5204009806e18d417e800902760762106c44b17060f12089c1130e2d02b6056807882eb192c5a140bd88961bbc72583c51b7e17743d788cb017904263f08620817b112c3778e4b1b7e17741e2863f0b2a06440ba89a70b261ebc52184a114260b1c37086e70dd2294451f8aaf041a27842a088910ff619843e98d5b0fba12dc24d80bd03460f8451485b307920d2412d810900f1126e3af85db0935128622586ef1c9636fc25d83c489231244528444b949a1b6c2258a4c89230004520446f901e1c7a1d4c2e51af909d63168bd0847b0ea41d7823d04e9114616f868480871b6c021444f8be20d22225c14b148110de2c98595185e23cc1c184790c2d10ce33a8677001d10be2a78a728857185c30e844f0879106627d82e5016603e2206c6950ad2289c2008ca287132f2c51d414f86220c2c0a7838888171d84247801c87e714840a543db861a2dcc097806687872a5c51389f5137621f450743c1840a0c421cfc3db159601e21c7c42b14be265c26a8a3886fb0df44cb83050986364451c86e7168d0df618284c31b221b9c215432f8b2a164c0cc83d700cd0c1637384e0833b089c0ce42f186d2003a169c6db040e0b4c2f18e4a85a71b6c10381a11c95081e22d807c80f71974550407980f201ea03ec2db175e0b641cf407b80fa01ec00741eb80fe081c1938369075503de2fc84fb0dbe012c07b81ea84b719ec33c800e8413281450e89eb113226420f6c5cf137106f60008a6c82ff00045374177842e09d20bac63f0369047e0be81bc823b2f745768010822714bc1c840e18296279205cc2df0f021c1a03bc59308ae008a01ec52f175100ee36a8a6680371b6400d859d046a019463084a100760a0c753822700921c5c37a8cb28077167411a8065094231a437e8cb28037167401d8235015e318401c803d00363314024818d05060b7c200851f09622edc03b86f90e2d01de2ce861f0c7a0c1404e80e110ea01da04ec7a3154901de2ce84191a1a224444985050ff6219c21b85b70d3100f62ce803b016a31841e383f3046a00f41418ea7044e012438b86f5084500f61e3859d00720b7c1718c690802108c48585b50e06120c38b8ba90c3e217429d87a3167e0ef201dcc6100720a14144851f096631a411a8533078e21fc0c68703003610bc040811f114100e636e817514a600f40ba8775007201dc01d8a1680ef01dc1978b21033208d201dc03b007a1dcc3b18175017229ca01cc03d0ee61d8c0ba80770ee21dd401d832f007202741a5811314e5027603b8015065e2c1c04e8803114d044e08980b98dbe02e45324113802e005439c80af16420a1445382e305a601941138219089610740898389010610f430c83c114d629b465f88970f4e26ac3e18d71131d02e652089e51146262a03bc03d00760cbc3888175116601dc11a8219103901de03b817f043202e409c86f9050902e605c8067050a229c22b87030b2500f608e803d02eb147c108411d865e1c5c22d8037002a026c5d480670822027443f409b80c204e4453403d865e1c5c22d80371166087411a806700ee04e40bf88a680770cbc1728c5f05060a1410880b1015200ec10c8067007a116c38b403d865e0b9414280b118be0844054803b050605fc10c87750ec61b7c01e807f041218ec00d806701021dc42198b350c2900f608e86af07120c3200dc07d00f601e400d403b865e00ea01cc7750072285a01dcadf194d00e63ba851f0422285a01bc32f0e2e0bf41c8864b025e0afc0c880fe803b05842728570802701042064011856e2f3a007c0130022003c3e7801d116e006c28580130022003c364851f11cd007600d86c50a15006e0098011001e00ec00d801d098236243a4873d0f2231c445b4027835a2fea00ec6db003a1e44008800f002612440ba401d8982004400780130076006c6c486db19ea197c0078011002600ec04d885f0db633d400d801d0b6e009c3d4401d8dba231c6c485410e3a224458286dd118e198c2a08011001e004c01c8037003a1c743cf88910cc212e42d38af10dbe22fa013c56900760044009800f007a009c2f8845109ee05d204dc6dd118e004400780130076006c36d8cf50b8213046c4865f1e2d00ee36e80110026003c01e80270136217c04287910bee00ec46d86df1282231c1be84f70db2108c6c48413002600440078027177a12c446b8431107d) (ReplayFast.packedGroup 6 0x28344ff851f0401107e20f802d0bd6283466e84fb1cdd107e1008a09140a1b6414086dd02b715a40ad8419941a0c644ff441793fe0aec18c87aa857704040a5425f8576097a1acc35912c10d5e33383570e3d0fde5d9832e87df13b46974207840e3112037c76100dd0f8638c829c85fb134417e42f38e960bca09fc0e7027d0f6e00087048797353476043c5886229ca08ec5c7023900860008020815f00042bb4079815e01e2086c10d00f102ae0558078815302a403c4119823201e21d7c9991372237c51d43a9967a22921d3c63502e229c21cfca6d14e629a4516848114a50e4e3688a7086f700544ca40c39356030c53442ab85562aaa03bc13902e218d403b43738da2270a1b6c9b914c226641b28a3a863f248c4c189a3056a277215fc191030504e65d9805f02720afc14285910dfe240c01b43078cbe29a201dca950d562c3401d4173981a00da0b8c0370c7235aa0adca0f13f2280424089fc828f31e4056828481fb35ac10840bd89621fbc6b540bb89f234ba00ac6db002a02f200bc6dd05d605c418f847f0175005600a836d1545005673084fb016612cc0ad86df01a6005405982e519ce317c183819300f20f2c09d8066802b13ec00a8017072605cc0cb8457073d034e05982e5009a03f406986dd0ea20f5c62f8b91050d034e20c82e509f62cec0a383930f5a034a1b6c51f14d9056e36d815b050202f20adcded02b506f60de8aa482b72a8c36d815b06da274a0adc6db02b60dcc05e415b82b60b941ba8dc486db02f41408e1a83c31674000847506320784720434980020d0e18c8dee868329dc5ff8a80812b17e4174800d0efe09c427b80f7010602520f0c0010db60c64049410185c602cc72b81e1050d024e72c86cd08e900fe36d80370632000471d8101012616d42fe851505ce22ac6ff82e31bde34341c488a510c2209c61b853d12ba00fa182ce3b03d234341c4847316f62a42049c31908c60c640498dfe83d32a7c1828aa481271b6c01b8093198a0d0438386df09f613dc0f4434180020c6401b81a706821e2a0f4c04b03d2064c6b543418a3a01f20d3c515006d040600085150ea9024e01b851502020c6400087550db60b9c18a8e3b0dba0e5c3668a830126069c4474101863200043aa86db1c762aac54e8a8b15462a542db8101030a37fc17186dd1bba379c2fe87a10fee2d8a080c3190db6000401b84a70dba00965518a8b152a16dc54e8aab05ce38ec6ee8397080e32fc448888f10962c1442c85890202009219cc25b0b650cce18c8dfe822b27041aa89d8816f04542898e67016d045600b8081022905261d783a7029222ea18cc51f006d0c1e1718ac4860b28f42388a9685fb15bc2b08ad6848f091c0e142f38cbe0d0a15ec59d138226744ec8c0304bf0d54013407783e229c201dc46b152900b636f825f005a17e403b85f7009a0af436e875100750af615e825f0ee2191212fc26904be290215ec25f005a1794534825f13ca00b412f85f9135600b42fb825f145a1b7415e897d05a70d944e342bd8daa00b42fb85e50bf201dc4d78a31150627a44c786dd06ca295a134c4a7006d00ee12f803a84c734a44d5425f805a1794128c51f029508361ad8ae68407020403f86928143028403c403b80762722016c02d0c8e08d401b41d986b639a2016c02d0a6200da016c7710e2e04ec0338beb067a0ccc110802d00e714a401b402d8ee21aec32c86df0db2105436e86db00ee34240168535176e13dc38382a501e61c9444888970ff61e9c0ec813f00e60af436a897d138233a44e341d9970e080c572899d0daa26ba016c6db0a3e00b203bc63f0bd61dc403b41b78bda1f5a0bac9b30c5226ba053c45b00be0f6a01bc0370d921b5c00489d5014e374c7258175036e00dc36486d7001227546e98e4b14de007c3b641b7806e1b240048e4b1ba61b5c4ea80a70b2a05d615f839082e702a467240a7806e1b240048e4b1ba61b5c4ea819908ca29ba04ec6e91525010e3ba833908a22ea2004c03700121b4c021809d1519010e01b80090da6299c38c8042813b00045334075818a0ad456b8b09178d00a600089c88013002436d80370dae052c4e440098db600240a583ee80131b7436f8009013a00a403a409d85ca0ce414280b10722098a03ac00902b6027438c810300ea1a542008a151432029c508415b8be2056a053c037098a150403a8b4f0db62872014c09d0e3200e420a810300ea1a5420086db02962ce45db88910ff6198401485f10be60bcc7738c65135621f453440298206027438c80750d2a100401c84151672224c4338891160a19843fd814b176e00240b9815b06da029c686852500ea1a541cd814100522f4c20b417385e6056e0ba844f06820ea2004c6db013a076403a803902061374004815b0a821c6434a8401082a01544488661063206dc0a5841f12fe14940b9415b8e32105434a840108821fec44886db167100260ec810309ba027438c803900ea1a543ba854f00122edc106815b131a279c500835b16262b5a106c719176e01d434a80370e9222b44488661123e30020ecc6db0296294a04ec6db00ea1a5436f81d900121b6401c842f0a4a02720ecc14b09fd05ce491837a82071dcc12f811306820e4203ac03700ea1b2455086db00ea00dc3648aa1017b052c536407580ea00dc3698d450aea)) (q (ReplayFast.packedGroup 6 0x26c0ce8c8b0511021636d80850a52040c2524085892a1264042828100ee052c3368538810b193408d819f087a23d2011c4fd04d601fc642802300e6021403b8dfe810b092c326402389fa1c1c03f86d901da02142c18265084e10941db86db0dba024464280f10a52008c25240f18dbe03c2042c4fd0e0e021463482d70db601cc03f86d901e3090c07986d10425021627e847b010903b62938036810b13f436d86dd1965020e032845b0c4101fe01b833509fa17dc3be8707093a01fc25980ed18b101fe3be85f70dba1b6c19a84fd0e0e127436c83c707a20d2404280f10a2a351c2c18407010601fc2b344079b0e0ab421e8bbb0d261a9410b861a8693313c041847d1b0d0cd624e877d0bee13f4135c0490db61b74048424b850200da061c3ad018507a60f4824b1bdd07a60f484070a522942125c1e90496040c079424b955636a42038a5103d21b6c36f85251a8e09ac19a81991e5107a6552824b15562a7c31183490eaa2a0436d81e90dba298a1a4c40714a20a041a4440794e61b3c203440f81722762203c00107f30c6455541bd8db606f41fc8417000229a40de83f9082e000420341bd837a0fe636d8d0c834f069c18c8a6b07f2069c18c8be0815713ec20980ab01e90fe636c81a704970c6453941a787f2177c20780010496069c3668f08834f0fe42ef840f0002069c125440f87f2177c17c43f99a1a0fe420b8001081d105e29d8a96881f29a4203c65b14d50fe668681bc86930d24539418983122a521f8c0ad01410c162e68304872b0a1c0cc87db05090e0636286c70d96289450d81dd13810cfe2a0845286270fac26a8bac85e70fac50842798a3a09e20eec235067e08d40cc81dd05110b4e1e7859883bb08d40cc8533072212c42cc40298052276401b86db139e084c0168dff05021b740ee421393821c644e9874b04250af60ca81e6842727044e789bd04260af2160c1ad05e508de18e888711121fec3d385450eae0e5412c899f15ce25ea0eec9bd138625f4169899c834f1b3454e419b950a31d4543414d950611d45188a8d089e29d209fc77d09e61c1a00fc7090d8a0c3c217814d0e121b1418786dd0e121b14187862b0db204fc3be8417003e1a341fc81a7058104fe38486c5061e18ac09f84630db20fe406a801f0d1a10bc30f86dd03360b0420b81a78dbe10c4207419b8bee127427e86c30e0e0774048413f8e1204fc702416f8b5208dc2d2416d85a2317a09fc46f003e1a341c0842f0e121b7c20783f100020fe40b68891160a069c20b843103c2066c599813e82db007c346870900020fe4217814b0b3e145420b414d83361b3409f401f829a05bc3848465061e18ac16f801f08c6024e27b8c98803f18ac3848465061e05bc36e82c1080e08040cd84d50e121194187816d0e1610bc00f866111221b641fc80930e39080636f836b0bf2034a00fc62b0e121194187816f0c3e08040cd83f106d613ec00f8ac284030e043848465061e1b7416083eb02da08045d6840e84031c24232820082db1c24232830f0626105c366816c86271c24232830f06260fe42a0846f8dba0b021c0c42f070111963848db482df1c24362816f061d1116062854c885f1c2436286db061d107e01b81a701290e762ad8557001d0e065418629151d0c4e3848444842300b46ff41f3841a05d6586805682db1b6c38483810e1204fc31584f3001a01240ba86df081e066c541877f0c3e1b74160836508c617dc24e808502da11f435c416f84220fc209fc6ef0e120c3c09f82e5029b1b441ce413f8e120c3c1c0862b0e1213ec36d86df0db20fe409f877d01ce114438385b502dd04fe36e82c10c561b6c36c84750e120fe436f8a8309f6105c39f88ed11221fec58281f3001a04fc0a685ff08c507ce384840f150618ac0f98175062606b464c87dd1435105e20b8a7483e707cc70244178c5229e2160ca5b0c52295a0f9c2c1083e07cc71d8b550db61b7c0698380858310bc0ba839d05820c3c154841688c728d43148a30885f37fc4dc841f03e638ec72f840f056e0c3c5aa80d3006d107e21789b9083e2892217c175085e107c50d444f88e6295a217c1750c52287c20fc2c7055e105c187438182960fc20f9c38102ea066c165830f03e6105e36f840e873b183c4e6438183e6103c4dc89990596080636f830e83e707cc4dc82b5133107ce0ba82b50337264c314898e82fb05f40cd41318db604c20adc549166104c610086df026226844ed815b140a0e04217415b940a04c44d089db073a28244df81f3141e097c4fb8417130210bc14089f906ca056a20bc131085e13ec20f8281089e280212fc65f0e96097a1cec463137e10bc50281311342276c1c0c6dd050227f44fc80d307390dae27d8cdc826304c40adc6dd13f904c636f813105c626fc176898105d227dc50289db08c6282436c8a0f082a1d2c32f846e82631b7c4ed81310dba27f40ad87690efe1df450789f706d628020adc42f0dba27f40988739050227e450286df13b628240ad8a010ed61e0420b8a0f1302197c1de83811121056e217828103e612d4504815b14090dae20b8431130104c6217828113f21b7c4ed85f3140a1c1c36e86d90a4a130c27984fb13fa283c500898100960fac218836b13ee068c0ad81311411118e0168d5688a313cc0068b55089f013400b442f963e) (ReplayFast.packedGroup 6 0x24542a0804f106e20ec3308aeb10022244579892100a22494016892d00a61cfc478805509a20d2c02c86df11f501660008931006600c401a8b79053623dc13c813080a713ec36f88fb19ba167c4804051806600d402c404f800224c448a8541006200d425f402f805e2464366892d06322442017c04f125216d401980350bd617c44928051122a1f340174051809e24a42f889050bd624942f985b5006600d436c80910cbe16ac42a87b500a2242428a8910805f2414266802e80a312d42638320809f167437780991221000e4ab80ad12de0d0c0a58515015a25bc1a1895702960eb44b984a30466072c4a9813f00d201ac028806d009e014c5f280031272256c04484d11d86210441388ed0cb2197c4b5809503ee251a119c935068602b44b780031272255c15d893b075a0e1a0fbc431078d072e05686dd12dd04fe1df83bb015a25bc0018939076e251c132896b0bf20ba41a1813f0395074e2fa836f006d073e2fa8ab6832713b404540ad8d8e0f0c4af408d8652029c38b408b8bea34ba044c5410945021e167823a8077339c0c98d468007000c4b78349007624ec00183b312dd00ee1bb8003800625cc1a1825112ad000e1a1800312ae052c366828112bd000e36e8953000625ac034806b00a201b4027805306862f944a5803b12b61204251403b8076255a001c3710006251c0e386df127e02244a5804d010e130c1d286dd002e254c26a8934810f01a4035805100da013c029834317ca000c4a386df127e02244a581ad03a601a4035805100da013c029834317ca17240458087011a1b6436e897712a608cc0fb881f12ce0b0c13a8185039d0226044808d0bee02b45aa86dd0db2256c49a895312ee150439f82fc83a701a4035805100da013c029834317ca1dec2de86df127e06b44a586dd12a608cc1f587cc8007000c15783c68397052c4ab4003876e000c12e86df127e0d5412b4003876e01a4035805100da013c029834317ca022c043880d1012000c41381d30b7a257c36c897707b61b7c0c2893f035a072a1edc06900d60144036804f00a60d0c5f282750f4a1b7c40d893e83a7000c034806b00a201b4027805306862f94045808703a606b41e3c6df127d0f0e01b86c50d9625cc0ee893a877f0eb44b943bb92b61cfc25143b78e82095a1d9c0370d8e07744af4343868625cc36d86c512dd0e1e368897286e31b4449d4343870e257c36d896f06e207741a143718db60dc44b743ad8632255a1d2c95b099a1b744a943878db61b1c4b743778d9625ba1b8c6cb12750d26362897286871b244a7433583fe0c4218bc17102260dba183c5930b2a0f5c0ca852b00cd040617680b318be0404259813b08b900160028a7285af190c6a341f78b9207da154c61f0b2909fe49488e10f2909ee24783b284cb1cf412bc6d912ed07de1f586690fd907a603280610a71001600080050685067e2fc8101009607da011c11906210016000819f004600141fc4023800202641328022800b0014000819f04ae09ec0a581e91ad605c40ca83a284f70004703425780021c2412b40058e1200040cf8df70002008c002814a833f1b6c18c819e800b35ac290800484d7002c00742658be6026212bc0231bed08de25884ab0729067e0008df6833b10ec07583da827313b43d684b31206012403c806707ea0c5a08dc5930fea194a089c5e1013102be05781130002008c098854f0dbe3694439411387461b7c36d80010a3e35ac0ca81990e62090a05cc6770c2e07e457c40ad89fa02e2042c995144227bc44c8a5c808709fc0568bb30b29008e04280230502095a011ca8d1bb21b6c0218a27152e008c54089bb0dbe27d415781131336046c1e18723082a1fec555880d005a35c4552411b807237ba089ca7301e70b940a58d6b01660dc462f404385be02141c384f7193207a40218dee810b03cc4cd8a3d0dba26ec36d8a970b921b7c04240f3806e044c36f80d301e5044e01186df13ea00dc06989d913760aa436e8a81147a298c2668aa503d2176424781130db62a5c0d683eb0daa2a3403b811b0b320e8c1df8bb71845046e4dd8a2704b217640c288f3039a185c001865910ca1032089c1e90dbe00dc0698d751d2d03c60788758820702cc1ca40f1805a1002011c9bb004628f401b86db152e172407886df01a6266c36e808481e700b474b40f193b20244552802d1899026e2cc83cf00f1024636f8023147a095c36d8a970dba26ec2ec80851336034c079408594c6135453189f5018a0fac5cf40238db6008c0428dee804713f42f8809118a6103c01140918db61df40f480770be20dbc1c3408584a229ca03fc27b0da221ca039c6170c3611e421e402380e61b6c011803b8a2a052a011c4fd0dba1b7c36d803b0046125424c870700fe1b6404281e917b203cc63e8c6907b21a4465886150706108a042c07f14da1b6c18386d900fe349c36f86db0046120c50b89ab14d20eb412c85c316b900ee01d8c85049601cc6ff403d86160de41bb800e8077017c0248023092a126427e8707054a01fc36d82ef0dbe1b7401e8423080a0eec01d87f500ee044c275403b8032017c30f86d9013606740338289043a322c20d85291a4e19341cb88f5083a04c45ec803b079a08dc1f2403d8db6017c24c86d9012202143458139007a0f741d2811a8123017c00c83c9078e)))) (q (q (q (ReplayFast.packedGroup 6 0xc643aa80f1005e00344d68a7700421b7c78c810b0b7a28bc1408a74805f0c6400f86d90db61b740568755004235ac078826f0a3a1ce437d86ff09f613dc684805f0291000e001827e802700bc001801280df00bc037409f800600bc3cd40818006315a03fc003005e035a038c02f00061eca02ec02f000601c2014c00300b90096001879280472a545308a3b1cb226640628734803f1b7436d80ad01121b6c36e86d9000a00840118281003e02ac079851f05ce0f341cb843102b1007e36e86db0042008c04f86dd0db6008428e807d0db2001418c86db0dba0084011828109ee0b7c64c839705ce15040798159003e1b7c0148131004a0a2c54581ed1545009604486d9000a009444887fb041a0ad436689ae80531b7436d802109ee0b7c64c82810646222c45e81b31ad612c41888227031a067408c40258db200142a086dd0dbe1b6c59c8efb11da0d2c44586590366193a00fc6dd0db6008401184f7004a02ac01480230db602ac07986dd00420a0403f801f1ad60c6404486d9000a1b7c04082e303fa3a9c18a870f1102209c09683bd03c23792040c31f010222443fd86cd072e286c663898e810304b46f28dcb01022d942cf8eb681571b7436d80210046027e14083328103286419f8a1480ff008c01283190dba1b6c01084f705021b6436f803f951637a407981d500530b7c64c402586321b7436d802100460a0425386d9000a1b7c1cb82e7007e15047898891160a00a454580250b0e3a62014c6db0dba0c64010802305020b9c6ff86d9000a1b6c36e831900420a041cb85411e26224433086df01e60564268844280471b7436d80210db203dc011831901fa00a43218229044e377403f828305121bf425887f480ff1b7436c86db1c4100a607e8023063203dc36e86d90746066401489550b2500a607e80f7074606540268225031e086410f819900ca008c18c86dd0db6008436c80050dbe121c1e784ab096200a418880a100fe342437c8081174202dc06840818dba1b7c68d836b087d01fe03f8e1e80531b7436d8021096212ac07b83cf090e03f41d18195009a063c10f819900ca0c6436c86df013e3aa408c802901560bac07c4029815e34243bf81d50da200a2036c3d70b2231da011c6dd0db600846b580f70dba1b6c01081710746022436c86df032a066410f8219031e089430b861b15b6147c32c8c1500460014098835b00da25c403f847680db0e2c04086d100da0abc4e040f78dba1b6c01086df0632041c07b810f0cea100c07e80650c66127c0918d230c363a7c61781810436085c09b804d1bfe1d4414483b911f201e209bc5f90d861be40f2412381ee043c3098c2b0876041c33a80fd00ca127c319867706321b7436d8021024612cc6ff86dd0db6008436f8079031a060c0e182e3033d048e37b86fb0dfe1b0c10f82211cc9043e07b81070dba1b6c0108d6b0c6623d430b8c15042e1afc37a86bc81ef0c6408780f705cd043e36e8319072d03de18c80890db2001436e86db0a8203dc54a8a8b1476396454e86a7099a16ec39a87a105220a9a07bc6d9000a150436d810706321b7401080890dbe048c08780f7025a22443308137057637fa09bc14b099a04dc09f414b942210c44c24141960a19841898b33131d04fe4c885bb131d04de2a08431175a0bcc50e41238db21b6c36e878281ef17e4006841f05d209c41b580f7009605aa083c3190db21b7436d839705ce041c01f83051bb9041e18c82e70dba0e5c1c486d9000a150436e86db0042022436f851d020e015c098829d196a08aa083c891112a19845a08b1515220c4c1bd401b9aee13dc00d40898dbe022407dc9f306322792048c095001a0ba4138867709ee03da044c6df18c61b7c04889ef0112279407d852101e903ee36f856481eb17ac070c2d5065d024604487090dbe1b744f18c210db2001436d83450502277c24089e7015a2792044c6df0db60382041c5c9085901b6002841501021594036837281031b444ce406d973617240d6882f17f60fac1f6406b8efa17ac177806b0dba1b6404082ad0ace01b2040c57f026a020c3ae806680db1df42f582ef00d61c1c01682ad0b06003c35182450b26165403681e919e21742036c6d901220a9436e86591a8e089420d81f1137227cc54a86a7108d01ae280804d0efa1b7401686d90cb20204101816900da01ac15286fd0112160c35180ad042209d42c988f30706186a056c515004102464e186d1147502263768501009a005c0b480050a7a15540ab815502a203d409b841502621c9444887fb160a2bfc0a0808900ee10da044cb871666309a035c1690efa140407d806b0e0d01b60b4877d0a020b9464280fb00d71aa40aa858280d3171c5484053847205da028c6c714e9013e17f83030246041a01ac5d5114900be01b8911005e147c496402f809e00bc36d891c805f014448c803511ee00bc49486c912120774029405985b619ac2f78197066e23aa02ac1dd006d014601786c7125100d601786cb125100be01786dd121900be017891080673014018c195046900be017892900a224542678449005e24a40288915099e000449880350062150425e86c7123200cc41b8aeb15e624842e28905062e00da029c6c51259014601789290d921454484404f8d8a24a2017c59d029614542ce814b000224c40178033006a) (ReplayFast.packedGroup 6 0x9e0cb85f51809008e01b86c70045008601080370a3e00dc36386cb1392008e0ee8a6680431b1453884290042008c36286c7151605c454e861f0dde00046fb80370a2a116c2908a7f1c060b545518f091936224c433803514760f54089811a80471bbc36286c71516008c6e740218dde1b143638a8b1b9e0084011c0371ad606641d140218042000436286c7151605c454e86ef1bee05cc16a8f091546187c1a58c97111e216430681ef0046017c18540238dde00046fb86c50d8e2a2c0b88dcf02e60b5401b88851912008c0328d6a8047194c1138e0c804300dc290853d06961bbc0008df7006e1b143638a8b1b9e0b54289851500be02f46b587851bce1eb4111821d02520c2c1d58884802f06f400b401f8c82166a00dc0091c09005e03d8a9a802b05fc77f400d8d962722004c01f002a29c401b8009003e07c2004c00909f60054006801f0dbe31840598101027612cc06983d10a6d002600686d90012005c00f80890036007c4c5401b94ca0f1450b4009803e1b745298009003e00541c94009802a1b6436e801f001a2edc04480050db629c44e482df0036002414680f514ce024c5348a65145a080426683eb0b76262c5d68473106e1964575809504c5006e00a801f14e21b6c0068a650db21b741cf86cd0496299a00ac0370dbe00b401086d90dba007c0068bb7000a1b6c07883e111221fec00a8039004e008c00d844114a9008e1048a5880372244011802d0ff600e409886df0dba009c04286d9001a007c5db8089000a006c32f802f112a2d0444881dd0282102c4c4402f829628aa013c2e518c21c541ba401b805a003436e86df0502006a011c01f142d005636f802d00421b6436e801f001a2edc00286db01e20f8444886610112009c00a83551e0a045450c8d430045005601080270dbe00b436c86dd003e00345db80050db603c41f088910ff602245368015119a29dc4e58a1902f2090436a8353018e06bc0d88a7501020a044a68a2e802b008400f8015142d008e36a8022802b007c36d8a690db2001401080270dbe00b436e801f001a2edc36d80f107c222443fd86611a8600bc01889c909ee1b7c36e801f001a29b404486d9000a1b6c36a8ce3002a09f40d182ed008e17f413b843e806328c436a8476805f1b7c36e801f001a00b436c8005176e008436d80f107c2224433080271a860a0451640278dbe00b436c86dd003e00345db80050db603c41f0889310ce022452a8a59102e285452e89c70cbe0a0412f8a2b135217042f988a50c3e00c42ca402394360a04508402180461dd401686d90dba007c0068bb70112001436f86db006e35d401081bd0e4a22443fd8b05005e009c536402f8eea00846ba802d0ca1009e0de8037102e009c36a8e1f139e13dc0ed85b71999009e541827d150a066c27d82eb157628c438385fd135d008e3ba80890db200141a5835b011a04c2010c531046a0cf43258716801b003401b40178dba007c52940159506286c4d7825f1399003600f86df0db613cc00a877d005e0a042f58017001a008407382d71a8e165410f806b0d7500860068017002a00bc2f5877d09e60bbc16b8306801b00840178281002a00b427980890dba1b7c228800d06da007c0f88017805e005429580f4802b00bc2948281002e007c36c80050dba1b7c36d8d27002a17cc292830700ee06f455883b0802b005c36c8d270112001436e86db002a296452e8a151352197c1aa82af004d005636d80170db2001436f80150046084c36882428047005c36c8d27003e0a042798089000a1b7c29580d3072a351c18f8065019e06641e7806d18fe0a0c03c832f082a086c15f80730346069c5fd401585021b6c1cd80170db2007c2798089000a1be437e8015190a26ac53481ad0045005637e86f9054a1b6c36c8d27003e022400286df05de030c00a4017803e1b6c294801705be0ba4175802f14d21b6c36e86d9000a007c14089ab011206b41cd8a7100463a22017c529003e0be200bc529003e005c17c40218db6007c53440178042071c00f878109e61b7c36d8281009a005c53482810e0e16d400f80890db2001436e81ad14a6008e5e28a2d14da262c4a8865f09bd008600f89ab09e61e04383801f0a5217cc17c401f8db61b74056801f0e721b7436d80210046147c36c80050eaa03c4048803f005e13ec1758b550a4201346478ae10172003c0b38ad3181635aa01fc9b90e7e26b2017c6db0dba008400f851f0db21d540788005005e1cfc4c6803f145e0a0427b8c9914ea0b7c3a6403f81121b7452a86db06ca29da017c6d90dba1b6c010851f01122a545308de7133206b40178a3b0b920c4c41b8aeb046100be36d801f0dba008428f86d90eaa1b7c14084f7007d008e00f86dd0db6008404486d9000a1b7c18c80ad0eaa03c4017800d0156298453f8de7137202bc4cc84d100460a0401f4023952a28ec2e48022815f003436f836b16aa17ac0698dea81570c6400f86d90db61b74056875501e200bc00680210112001436f873f14aa26b46ae80ab10ae2004057871b016e26341b58b550b6a17ac0a682010e9902de06282b5053102be0558aeb11261b6c36e80ad003e1b64002873f14f20d0453b83190eaa00846b580f104de14741f9873901121c940ec834b026231ac08b8325095102ae00f86d9000a1cfc36d86dd015a)) (q (ReplayFast.packedGroup 6 0x241be412f80120c22096c009061d04a60048c7a82470024568411b80123b2208cc0090e7504560048db282270024705410f80123922085c0091b6d041e00483ca820300246e740fd801237d207cc009188103de0048912811f002404740f580120bd2079c009136d03c60048a7c81df002451140eb80122a6a074c00913e1039e0048aa081af00243c240d380121e22067c009147103260048508818f002452f40c38012275205ec009132d02e600486ec816f002430340af80122a4a056c009151102ae0048ab2814f00243f389f101de288a052c0091b9e01346da40a38012288c1c080368143147c006409d8082074204cc00100090256290800c8003000400640938232003202fc131141500f61ec861b0c2e053c23c803c80a718b430b8da70c2a30546cf404989da3092011c4f505a2040a006c00914de008c006404586ce0bc2011c00914de1b140048a6f004629c200cc5e106de0064022863507aa2d4c04a8d2e808b0f542f0826706de135c00c83d516a6178404940198bc234bc27b83d50b2e0dbc00c863f008a06446e740458dd217841b780190c5a0b5431f8d2f09f213dc6cc83ef07aa2f8c05a8c0d00be04bc14282a50dc2382c2088a6f0d8a27cc5308999018a27cc5308a7f15560114506401980320f5413382348033178469784f90092028c27b8d9907de0f54133859706de00640c8809d0dc20fdc31b8785016a017c09a812f050a028405280990dd2014c17a81eb01a1029614f8d951b020eac17a40a39b320f542f0836f06a203ac2368454813b17841ea826709ae0dba00cc5e11a5e13e402483d504ce165c1b7817d17c623cc00c84d70133178469784f71b320f541b78317013216cc1fd842a81331a0c22a85b10841025627b8dce81270dbc31f86db1b9d022610380910fcd02160bf87448103000c305407d824a059203dc1c10386091c1248afa80ab01540b140778cce06a45fd405580e21f62022c175178d00a6022802910510146001823e80731bbc01c86ef011e2abc2618ac300aa133c3778ab9155e0f5402840558dde2abc0478ab90986371c1ea84b3016600e63658906806b0d8461a402f90720f5c03e40218bda00ba001c0090042000c53740338bea14cc1c880328007000c01b80990632373c70285211ad614740cc803500720b5402f80bd023500e61978036806b05c41d14003804200dc001800900ee373a001c0090dce024c01a8003095a00da001ce05000600d401c85e10a1200e402a86e90bc6000c01a803700f612bc044859880ab015401b407b806e0bd414380558332351a001c035006e13ec27784f509f2015401080391c0a178c4db85dd1a9e1ba44f8807b1446130c00186e11bed01ee010803701660b74042828680ab00d401b84f509f613bc27c84c30072015401b80b3004214c411a8beb00f626dc3048d930fe62aa43a28a23000605b44f8400386aa000a03dc2e102bd00d604a8021001200e470285e11472178c4db8035132e01041be80370dd21b9c4f88a5f056a031404080a301c61f1417d8ad700f60052040c037072a12cc17a84570b1e3a2a01ac021001200e470285dd1542178c4db8aa7006a10a401b80b302060b7451184b30b5e1b8422b858f0b162aa47528615141603a454d40759a36028201cc021006e002437086e70dd22aa452f89f1012a2a9c6e78e05010206844db8039002a01d470082dd00be08dc2c94075806e265c1be82b500ea2b5c505883b10022b9c1a58ad5014e04bc1974039806e351c29587f5096200e2040c02100121ba44f886e714be1b845548037144624dc568809d0102265a04ec009004200dc04880bb136e027470e8002813b00dc0598d470a560cc41974003855e008451c8a5f14fa0054690859f08be22443fd866107c6000a01ac035012b0024049c021006e01de28f8a6e806b006c03b85b5001236dc01a8047001200d401089b7012628e42e4809c8127008400489b7006a01dc6db85b5006e024c05a836f05aa2a842e1809c81270084004803700ee36dc2da8093010b06640424093806e3014044c05f051100d603b80091b6e16d401b8035012202ec044409181660b840cb8286811b188468483e9093d022601b85b50042002451c89b70bb22a8403b8db70b922a4c3d7895900ce3034537400385260a540d281a9018e03240014035804200244f880770b6a265c01a89b7011228e42ec8aa11b6e008401b87af0109022615a80210b6a00dc1ea802f09da13c42618a5f002a031456b883b10020a5c0d68a9304ce02166b58a6e806b01dc0048db70b6a00dc0cb87d100ee00246db85b5006e012c01a82070dce00240108a5f13e2265c51180370dc237dc040c43114fa01ee28a8a6e806b00840048a3900ee36dc2da8037152602942e082db00f60a8401a8d4680f700846db80a505b6288c01b81971542007c03d8ea5141627c41a682a5010a2ed412781e703460a4c04087f8810b282c6db82db1446202c06d83e50c3e06d2040c0db05520f9203dc037016a23aa00fc3d7003d01de010807380122a9a036c223057901ae05982d109de0e52026c5ef008f0b3c6b0403f86fe383201cc03707ae0b643f78066806b01840328dcf032e1ce401b807d00763b2402585ef05aa09b45f6824d03ce071435d40318372078a017cd2f006d00b605a82a300cd) (ReplayFast.packedGroup 6 0x1be362801b001e0064026c6c9033d00e60698109011900a608085e30341009e080820b03a9008e4ac85dd03aa00863d78100801f00040074013820202cc27c8c248023366c080400f8202006c00880f90d8a066c20c818f035e003c0c4819d02c616fc46488911126225c01b84c3160a1f4c43387a70276169400980910116040a009c19d0b7e06940d481810112310c5ef8259035608542308409063601bc014400f82021b140cd8011003600dc009800f0b6a17142e3818d030204141f781450395003e08086c5002603ec01b818f002206bc20c819b01f2006c00781b9034e0ef408e80511122060430f87d30122009c081400f8202004c01b86c5031e00440d7819b01f2006c1d3822f1b4e070c0c681c50ff62004448887b001e07a2009c101006e1b140c78011035e069420c819b01f2006c02681810b8e004c0dc81a716a20a9c44887d30de6130c01086eb03a1004e080819b009a06042e38695074e1bac6d3818b031a074401c85ff168a1e7c0ca887710de008c06f8aeb104e068c0b781dd0025003e25a8569077a2e4c23486590ce2185c30a809f02d604f400781f90199036630b861501b2367c2f68c14820706345af81a2802300dc0b686c5002206740c7819b0036040c0d888c9029a030405041038202035c030810280231b1420c801b006e04040cd80590302171c0c781e501f6004408e8801034e21ec1d38da7031a079c0f4c113092e0652099c101065e16640cb80b681c30384080406980d226d2030c101059a018419b81331a0e08f20f3c1010a56351c032819905aa3a2c258802c805f00bc08041e582020b345d78103801a00fa060c10105ba13bc081402b805603020f1c0010231037606e846683c313c404541dd8a960d7c39041db811606320ecc19b031a062c0dc82f683ab025403341558226066c0dd8b2d034d02860508154814b028405241d181421a9a0e7c0a11e110626050818882cb02840b241cb814207520e3c0a105550536050814c8113028404441c581420e2a0e1c0a10d55052e050814a8383028433641638142058a0abc0a102ad046e050811a817f028405f41bd81420cea0ddc0a11bcd06e60508e588037028400d41198142046208ac0a10229044e05081128367028474c41b1814232220d7c0a1110903f605080fc81f3028407c41a9814223920d3c0a11539035e05080d681a702840694073814201ca0d2c0a11449068e0508998833f0284527419d81422a8a0cdc0a1152906560508a7e831f0284555418d814228ea0c5c0a114c1060e0508346830302844dc417d81260c343578045029205ac0a04135826a09aa06cc61701b21aec11c827281270444570809282f3024401b417586b601420b9c1230e3d00a60b980290d3904ae3c3812b082105c63fc86590f7e35ca049c093022e10ca0b4c0eb00d601420aec00900a1028e05182b302b9059e0ba8ac101dd01b605a80970bc62d4c1eb83cf00ce01e40dd806c82c3059c30d40c3864604d400580450186003a049c11102c22da4049416182d21852050c0a1006d056e0c581bb129104d63418134820300dc0508100826f12143328b3f02b502ee2fa80bb006d04d60b58614821f170c2df80f2806700cc087411f80062c9a087c1cf02010436367844a81ef0b44246406b84d2112c0b6806a819b03b40b880668187045c18640ad80ca351a04cc2850512065c07a406b813200dc08780ad01e203ac30f806b014201cc07e817701ee017c08680af0012369c08f80cf0b6a17bc06180f3018e39f4066411f815e01cc6d380cf023e03cc08085c9065e2ebc1528135059a03a209ac35b10a5047e02c8136818702bc23985c90da203cc02c80c2821b2fb40868191020104362ee808512b2017c07e80f10dce031c080832f0f5e01e416c8baf0ad632ac15280bd03e603a2085c01912b2177404286e9064e2fb4085836906ce096c08f833907fe25141d086b8821717745f68b7d010a1c9c186810d065d03de050807302ee01ac08780ad0c3e04d408540cd8dd603a2042c3cf0b2501ae0be8177021e02b430f8085017a042c6d380cf0e321c2406980ef01e202440bc80f3015e00242e48473018e01ac074812302ea214a042c0eb02ee043c056861f01ee042c066870d0109033606a80ef014e0b1402680f2810b1c6438480d302f202bc07780f102c2021406683b482ff1bac06341798032025c0bc40cd81de03c40b08719010a048c0bf856d1082209c59680cc82ff1c6409186eb002903de06a8da701ed05e65f689590bba05e20bec0a100e505e60cc808c826b003404a8067033209840fd809b1d4904b62da85dd17ba02ba087c585021e161409680a10895033637480ae807300e409a8023019905de075862301cd0416295810482eb08b407482af01e505ce34d84470d39011e2f18046801b147400641118222003208bc117001905c628d800c82db1454006416b887200320b4c43b0019059e21a800c80ef0d8403b408982361222023c047011105961d7807282c7046c235415f855e0b020acc74b06ad055e6dc807282ab139c03941518c722d0a0a6ceb900e5052e249807282930e7400641418a26003209fc0e701e202bc12980ce827716fc2d3412f81ce02bc07985c3025d04de36880c28013002460440858012021200ac009002904d6004838e8263))) (q (q (ReplayFast.packedGroup 6 0xc400d8659001205b40698052806300dc00d8055004300dc003800500360084018803d001203ac07c80af003e03cc375817301d22244582803b17b900c6003802101f203bc002805f069e00c4075806b02b900c60078007000a0084077805f069e0c7407c801b015e18b40a286eb01e603a40b38129035a05c45fd4021806e001c00d805901e6001405781e502da030407480f1022602f40d680030042017c01880eb00d60024305885b160a169c01dc12d0b920fbc0674021800e006c02c80f3056a02bc0d6838d000a1a541ad829317f61ff43fd80090cde19c406588910c5a151c6d3805d019e1fc42e4809c801f01cc003c007001e00842da803b0d8a01340ce814b0bae17540c0818d017e01bc059804b08b2010c084404d809e00ea021c0f70792010c0e0812a8087001c037803b012e02cc22c8109024200842da815b0085012e003806f0076025c05984590212003c00c804b00d900ee00d8021000e1b140cd85bf0b8e06740c0801f009900d60a880b101c100ae0a980a2804300040104025815a03da010c0370d8a063c00781a3003600ec098806901f6023401081a501f21bcc4378ad90dce33a40c540218d8a003c034808d01f6006c01d8019031a04c4253818f034606a42c28007016a06040208021033a0464379887710de21e443380df104e2cdc01a802b00f2069c0e788e904aa122c06e807f00e2204c012883d04f611140c681a303020104072812502c901e600380c3012a2eca010c007016a022400c800f0bba256401080670dce02c4085809b0b2212cc29580c880d31ba401dc6c5031e003c0d1801b033601a40d282c90076067403c80fb038e23240af84c309d2076c0c040798d8a00ec0c4806901f206940c7800f03461bac0c587bb10de209c38e816d037500ee003801b003e1b1403481a50336063c03c80fb0076069c0d98b0b16c100ee01d800680f3001c00d806901f21b140d2818f001e068c02d86eb03161eec43b886f15d6209c0ec810502a901a6362818f003601a407e81e7023101a6362800f0036001c05a818f00d201e40d98aeb10ee06f40b680a080f3001c013c00d02a212c4013406980d2001a023c0f7008d01a606c800d007d011e186830b0222072201ec62d07be05140498047007a05240a0844d01ed007e03785ef028e007c16a80b10211016e0498047001a034c0298c6b06f210ca02ac1e50171011e066808b01260cd4066403b801a024c07b831103fe075201cc0010171003e00786c5033a011c0a5803b0bae00e40c0404780361b140238181012200da023c0470d8a0694007819d04b2016c04f811b01aa0004034819b0dce062c02a81570de605b40a64055838e063c437887b104e1e9c234805480d31b14023818f01f6003c0ce815f0349015607d81a5031e071c0ac83590b3e049c02a839880b7006c01b805b000d01960548d4700ca01e4084403b801e02ac0df80bb007601a201cc039024105460068095021201e40334101851e04020a3c1b50201030e0618100805b00b4080406d80da040204cc099020105161178100824304840804091812204020a1c20b020100fe01f8100810f021c08041398272040209ec1470201016602c810082770544080404380860402099c3f70201025e04b8100823f180c080411d9d9e0402084cea5020103fe2b5810081ef31f408040d995fa040205fcc45020102d63ef810081672d4c08040b1816a0402054c0b302010296141810081370a24080408b86560402044c323020101e60cc810080eb0644080406f832e040201cc2e10201003e000800f002305b401b400f800e006c0088047001e01d403785dd004200e2037c0070036004402386c500de0604007818d0bb607a4437882710ee2bac03a807900b600da03cc0d3031e03e40e381b30e3e196406c403d81a6024c1ef80d9007a0524309814080eb040431682d5065a04440588ccb0821016e080800d01ed004608082e10021003e08080d3028a01e4316805b0126003c06c80a900ea10ca03cc1010bda06dc3d78c7d00ce04440588ccb01fd016e0808093040a0f0463e863102c100c601880b8808f04040038ecf006d00c6080832302f9001e00080068053026c0804007800e00a404480370202001c01480a5014e0a9400d81970286021c68380bf05a602d402580790062060a01dc5bf1b0900a601b8029000e00ec362808a80770404700800d05b100a601b81010052001c023801a805300dc02d8029000e047401d810080b700dc080801b1a0e0b6419b802900b607840844103823e213a014c1030052006a081c007014a040c08ec6c50119040e080805b01ae040c00d8d0700c20b6401b810987ae116c09941038202021c00d40a5820205e400d40a387e20402046c0fb0572068a045c1810596068a02dc05b0116023401b409f834a0acc07d408d8202001c0538ac10122028a045c05b000e0294044c6c500df0694163818080b70404362800700b603ec15b818100b2006a02dc03703ca006a007c5ed1649001e000800f000e0464027c6c50112006a003c0010d8a1064007818f011a0674037818d011606c407d85d5031e1b9c0c584d30de621c443787bf104e2b641f3835d03ba326c6768bc700e201743ea87eb009e05ec0fa820f00b6001a046c01b006e008c007408b8dd2003a044c0230099) (ReplayFast.packedGroup 5 0x34074800500be078c00880cf003a031c00a8c6d00ad007637380028023000c003800f00360064086400d8dd2000e01b80010042003c0038009015e0034075865b02ee0044001811b000a004e0918050801b003c00480070042006c00880e9000603bc057800d002603cc083810f02ce09640d6801d019e02dc099813b00c602c40848d47030a03c40e6886b0d3d0076004800f000e00440018013020e006c03d811f07aa050c09c80388027001c006801b0022000c0378091017a029c01980cf0026007437180c7003e017c0128099014a02c409980ad1766019c0ef81870051007e00380af000603bc008838501d100760108009001e001c006801b012200cc009806f0022000c077811b015e0014091865f0e3e223c06d8d470a4e050c1dc83e50212017a009c007019e03c40008009000e008405785c10022000c08d80050246197c1d4871e801b001c007800900360044001861f003a041c006801300ca009405b80f50266021409e400d800200840048007000603bc07982590022059c057801b01d2046c00281230cbe00346408861027d00760b680070036187c0e980cf012202f407880010012001c010800301de123c008811b015e0014091865f0e3e22545a0801c8023000401b8005001e001c0108011019e02bc37580c7090205b40784011800200dc0b680108027001c004800f07aa05dc0a18d46802300dc010800f000e03c405780050cbe006c00180ef010e03cc0878259001a2db40bf400d8012001c007801307aa03c4077811b0c3e05dc08081430272031c47688951682007a001c001000e00240078021015e003406785c1000a197c008817701d600b4079800301d2040c5ee4003800e004400680cf015e1bac00180c6805b00240038021001e02bc00680cf002203ac00281770232197c08a80b500be000c06386eb02ea03a2001c007001e008407580030601008e134844a8023001c0048011022a003405b8037012a04ca008c007022a00bc01b400d802200dc010800f000e008c07480f1015e001432f8115002602f400680c7002a023c670400d80420024003811507aa02bc002865f03260034276804901e600b448181ad0c3e2ecc097810301d5008e004800701ae0454030803f001a00da010c009000e039a004c0370012008c00d40098002002200fc007002a03c405e808f1635002601b800700620084063801b015e007c0798009007603ac0358035019e040c04140358bda00d201dc01b0062008402a805b017100c601b8007000a017c01880ef069e03e401080c7003602bc0048b5111222c140b480070c5a05146d380f30106033a004c007000a)) (q (ReplayFast.packedGroup 3 0xad4028808100ee0d8c42d80710f921f64072807d01c50076005800701d50056005800f0012001c0bb400b8002000c011801f00361ba40058637176603dc02381110d5e0c440eb86110281002e0048003000e0094225801f0dd203a400e8005004603bc0f1800b004e033c00a80ed01ee053c0ff80cc802b001c01080c701e20054766859e804f000c00f8135022e006c2f082b1027616541e983c900ce01d40158046804b007c013801a8047000c003800f001a007400f80890036030c31b8bb30c72011c08880ff06d201141e080d102d6028c1fe8bc30219007e0008011800e00440b6802280230024003802101e2) (q (ReplayFast.packedGroup 1 0x4c01b80090016001c001800f002a0074010801b00221b9c06380b501e60e3400680e9000a005c08c8019023a033c05e81310bb204dc5bd8041018a) (ReplayFast.packedGroup 0 0x10012002c00a801d000e003400280170232)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,Z4082,Z1041,Z1041⟩,Z1795,Z2695⟩,⟨⟨(R u71 Z312 71),Z3873,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1312,Z4146,Z1312,Z1312⟩,Z2005,Z2843⟩,⟨⟨Z583,Z3953,Z583,Z583⟩,(R (R Z1451 u25 25) u61 61),Z2268,Z3095⟩,⟨⟨(R u65 Z830 65),Z4018,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1581,Z2479,Z3309⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3661,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1848,Z2754⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3901,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u123 Z1367 123),Z4162,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z2060,Z2886⟩,⟨⟨Z633,Z3969,Z633,Z633⟩,Z1488,(R u110 Z2362 110),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z896,Z4034,Z896,Z896⟩,Z1622,Z2601,Z3333⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R u71 Z1148 71),(R Z4114 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),Z2791⟩,⟨⟨Z480,Z3917,Z480,Z480⟩,Z1390,(R Z2218 u105 105),Z2910⟩,⟨⟨(R u7 Z695 7),Z3986,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1526,Z2388,Z3268⟩,⟨⟨Z948,Z4050,Z948,Z948⟩,Z1707,Z2653,Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3826,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1191,Z4130,Z1191,Z1191⟩,(R u7 Z1965 7),Z2812⟩,⟨⟨Z550,Z3933,Z550,Z550⟩,Z1415,Z2239,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z758,Z4002,Z758,Z758⟩,Z1552,Z2430,Z3284⟩,⟨⟨Z996,Z4066,Z996,Z996⟩,Z1746,Z2676,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1804,Z2699⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3879,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4150,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2022,Z2847⟩,⟨⟨Z607,Z3957,Z607,Z607⟩,Z1468,Z2274,Z3158⟩,⟨⟨Z873,Z4022,Z873,Z873⟩,Z1585,(R Z2564 u49 49),Z3313⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,Z2758⟩,⟨⟨Z450,Z3905,Z450,Z450⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R (R Z2139 u41 41) u46 46),Z2891⟩,⟨⟨(R u70 Z661 70),Z3973,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1511,(R u110 Z2367 110),(R u123 Z3243 123)⟩,⟨⟨Z903,Z4038,Z903,Z903⟩,Z1636,(R (R Z2618 u49 49) u59 59),Z3341⟩⟩,⟨⟨⟨Z188,Z3763,Z188,Z188⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),Z2796⟩,⟨⟨Z493,(R Z3921 u45 45),Z493,Z493⟩,Z1394,Z2226,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z720 71),Z3990,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1533,Z2399,Z3272⟩,⟨⟨Z958,(R Z4054 u45 45),Z958,Z958⟩,Z1722,Z2657,Z3434⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3830,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1198,(R Z4134 u45 45),Z1198,Z1198⟩,(R u7 Z1978 7),Z2817⟩,⟨⟨Z564,Z3937,Z564,Z564⟩,Z1419,Z2243,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z772,Z4006,Z772,Z772⟩,Z1563,Z2435,Z3295⟩,⟨⟨Z1001,Z4070,Z1001,Z1001⟩,Z1752,Z2681,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1069 6),Z4090,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1825,Z2736⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3883,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1339,Z4154,Z1339,Z1339⟩,Z2033,Z2857⟩,⟨⟨Z616,(R Z3961 u45 45),Z616,Z616⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2311 110),(R u110 Z3198 110)⟩,⟨⟨Z880,Z4026,Z880,Z880⟩,Z1601,Z2586,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1120 7),Z4106,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,Z2782⟩,⟨⟨Z459,Z3909,Z459,Z459⟩,Z1381,(R u110 Z2161 110),Z2902⟩,⟨⟨(R u70 Z670 70),Z3977,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R u110 Z2372 110),(R u123 Z3255 123)⟩,⟨⟨Z916,Z4042,Z916,Z916⟩,Z1640,(R u123 Z2637 123),Z3373⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3787,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1170,Z4122,Z1170,Z1170⟩,(R u70 Z1944 70),Z2802⟩,⟨⟨Z525,Z3925,Z525,Z525⟩,Z1404,Z2230,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z727 71),Z3994,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1539,Z2410,Z3276⟩,⟨⟨Z975,Z4058,Z975,Z975⟩,Z1730,Z2662,Z3441⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3859,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1207,(R Z4138 u45 45),Z1207,Z1207⟩,(R u71 Z1993 71),Z2824⟩,⟨⟨Z570,Z3943,Z570,Z570⟩,Z1423,Z2260,(R u58 Z3064 58)⟩,⟨⟨Z784,Z4010,Z784,Z784⟩,Z1567,(R Z2461 u46 46),Z3301⟩,⟨⟨Z1013,Z4074,Z1013,Z1013⟩,Z1763,Z2687,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1089 70),Z4094,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3895,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1347 u59 59),Z4158,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2048,Z2880⟩,⟨⟨Z625,Z3965,Z625,Z625⟩,Z1483,(R u110 Z2358 110),Z3211⟩,⟨⟨Z889,Z4030,Z889,Z889⟩,Z1612,(R (R Z2592 u113 113) u122 122),Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1139 71),Z4110,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2786⟩,⟨⟨Z469,Z3913,Z469,Z469⟩,Z1385,(R (R Z2193 u41 41) u59 59),Z2906⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3981,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1520,(R u110 Z2380 110),Z3264⟩,⟨⟨Z926,Z4046,Z926,Z926⟩,(R u65 Z1673 65),Z2649,Z3384⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3803,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1181,Z4126,Z1181,Z1181⟩,(R u70 Z1950 70),Z2806⟩,⟨⟨Z532,Z3929,Z532,Z532⟩,Z1411,Z2234,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z735,(R Z3998 u45 45),Z735,Z735⟩,Z1544,Z2420,Z3280⟩,⟨⟨Z986,Z4062,Z986,Z986⟩,Z1741,Z2666,Z3472⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3863,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1214,Z4142,Z1214,Z1214⟩,(R u71 Z2000 71),Z2838⟩,⟨⟨Z577,Z3948,Z577,Z577⟩,Z1428,Z2264,(R u123 Z3085 123)⟩,⟨⟨Z790,Z4014,Z790,Z790⟩,Z1572,Z2466,Z3305⟩,⟨⟨Z1034,Z4078,Z1034,Z1034⟩,Z1777,Z2691,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,Z1797,Z2696⟩,⟨⟨(R u71 Z313 71),Z3874,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4147,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2011,Z2844⟩,⟨⟨Z592,Z3954,Z592,Z592⟩,(R (R Z1454 u25 25) u61 61),Z2269,Z3096⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4019,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1582,Z2486,Z3310⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3666,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1099 70),Z4099,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1849,Z2755⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,⟨(R Z1369 u89 89),Z4163,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2061,Z2888⟩,⟨⟨(R u6 Z641 6),Z3970,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1508,(R u110 Z2363 110),(R Z3236 u59 59)⟩,⟨⟨Z898,Z4035,Z898,Z898⟩,Z1631,Z2604,Z3335⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,⟨(R u71 Z1150 71),Z4115,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),Z2792⟩,⟨⟨Z481,Z3918,Z481,Z481⟩,Z1391,Z2223,Z2911⟩,⟨⟨(R u7 Z697 7),Z3987,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1529,Z2389,Z3269⟩,⟨⟨Z949,Z4051,Z949,Z949⟩,Z1715,Z2654,Z3424⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3827,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1193,Z4131,Z1193,Z1193⟩,(R u7 Z1967 7),Z2813⟩,⟨⟨Z551,Z3934,Z551,Z551⟩,Z1416,Z2240,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z761,Z4003,Z761,Z761⟩,Z1553,Z2432,Z3291⟩,⟨⟨Z998,Z4067,Z998,Z998⟩,Z1748,Z2677,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1056 u69 69),Z4087,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1820,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3880,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2023,Z2853⟩,⟨⟨Z610,Z3958,Z610,Z610⟩,(R (R Z1476 u89 89) u125 125),Z2275,(R u58 Z3169 58)⟩,⟨⟨Z875,(R Z4023 u45 45),Z875,Z875⟩,Z1586,Z2579,Z3314⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3707,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1105,Z4103,Z1105,Z1105⟩,(R (R Z1874 u5 5) u45 45),Z2764⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,⟨Z1378,Z4167,Z1378,Z1378⟩,(R u110 Z2154 110),Z2892⟩,⟨⟨(R u70 Z664 70),Z3974,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,(R u110 Z2368 110),(R u123 Z3244 123)⟩,⟨⟨Z905,(R Z4039 u45 45),Z905,Z905⟩,Z1637,(R Z2619 u59 59),Z3351⟩⟩,⟨⟨⟨Z189,Z3778,Z189,Z189⟩,⟨(R u71 Z1156 71),Z4119,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),Z2797⟩,⟨⟨Z500,(R Z3922 u45 45),Z500,Z500⟩,Z1395,Z2227,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z721 71),Z3991,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2401,Z3273⟩,⟨⟨Z972,Z4055,Z972,Z972⟩,Z1724,Z2658,Z3436⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3832,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1200,(R Z4135 u45 45),Z1200,Z1200⟩,Z1979,Z2818⟩,⟨⟨Z565,Z3938,Z565,Z565⟩,Z1420,Z2250,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z775,Z4007,Z775,Z775⟩,Z1564,(R Z2456 u46 46),Z3296⟩,⟨⟨Z1002,Z4071,Z1002,Z1002⟩,Z1754,Z2684,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1073 6),Z4091,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,Z2742⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3884,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4155,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2035,Z2858⟩,⟨⟨Z618,(R Z3962 u45 45),Z618,Z618⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3199⟩,⟨⟨Z882,Z4027,Z882,Z882⟩,Z1607,(R (R Z2588 u113 113) u122 122),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1122 7),Z4107,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2783⟩,⟨⟨Z463,Z3910,Z463,Z463⟩,Z1382,(R (R Z2167 u105 105) u122 122),Z2903⟩,⟨⟨(R u70 Z673 70),Z3978,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,(R u110 Z2374 110),(R u123 Z3256 123)⟩,⟨⟨Z919,Z4043,Z919,Z919⟩,(R u1 Z1644 1),(R Z2643 u113 113),Z3375⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3789,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1172,(R Z4123 u45 45),Z1172,Z1172⟩,(R u110 (R u70 Z1946 70) 110),Z2803⟩,⟨⟨Z526,Z3926,Z526,Z526⟩,Z1405,Z2231,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u71 Z729 71),Z3995,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1540,Z2411,Z3277⟩,⟨⟨Z976,Z4059,Z976,Z976⟩,Z1731,Z2663,Z3443⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3860,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1210,(R Z4139 u45 45),Z1210,Z1210⟩,(R u71 Z1994 71),Z2834⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,Z1425,Z2261,(R Z3077 u59 59)⟩,⟨⟨Z786,Z4011,Z786,Z786⟩,Z1569,(R u110 Z2463 110),Z3302⟩,⟨⟨(R Z1025 u5 5),Z4075,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1773,Z2688,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1091 70),Z4095,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3896,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4159,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2051,Z2881⟩,⟨⟨(R Z627 u69 69),Z3966,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1484,(R u110 Z2359 110),Z3221⟩,⟨⟨Z892,Z4031,Z892,Z892⟩,Z1614,(R Z2593 u122 122),Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1142 71),Z4111,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2787⟩,⟨⟨Z472,Z3914,Z472,Z472⟩,Z1386,(R (R Z2194 u41 41) u59 59),Z2907⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3983,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1522,(R u110 Z2381 110),Z3265⟩,⟨⟨Z928,Z4047,Z928,Z928⟩,(R u65 Z1679 65),Z2650,Z3385⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3805,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1184,Z4127,Z1184,Z1184⟩,(R u110 (R u70 Z1951 70) 110),Z2807⟩,⟨⟨Z533,Z3930,Z533,Z533⟩,Z1412,Z2235,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z739,Z3999,Z739,Z739⟩,Z1547,Z2421,Z3281⟩,⟨⟨Z988,Z4063,Z988,Z988⟩,Z1742,Z2667,Z3500⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3864,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1269,Z4143,Z1269,Z1269⟩,(R u71 Z2002 71),Z2839⟩,⟨⟨Z578,Z3949,Z578,Z578⟩,Z1431,Z2265,(R u123 Z3086 123)⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1573,Z2468,Z3306⟩,⟨⟨Z1035,Z4079,Z1035,Z1035⟩,Z1778,Z2692,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1048,Z4084,Z1048,Z1048⟩,Z1798,Z2697⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4148,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2017,Z2845⟩,⟨⟨(R Z601 u5 5),Z3955,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1456,Z2270,Z3098⟩,⟨⟨Z845,Z4020,Z845,Z845⟩,Z1583,Z2541,Z3311⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3670,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1100 70),Z4100,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1850,Z2756⟩,⟨⟨Z434,Z3903,Z434,Z434⟩,⟨Z1375,Z4164,Z1375,Z1375⟩,Z2063,Z2889⟩,⟨⟨(R u6 Z644 6),Z3971,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1509,(R u110 Z2365 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z900,Z4036,Z900,Z900⟩,Z1634,(R (R Z2615 u49 49) u59 59),Z3337⟩⟩,⟨⟨⟨Z163,Z3761,Z163,Z163⟩,⟨(R u71 Z1152 71),Z4116,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2793⟩,⟨⟨Z484,Z3919,Z484,Z484⟩,Z1392,Z2224,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1530,Z2390,Z3270⟩,⟨⟨Z950,Z4052,Z950,Z950⟩,Z1718,Z2655,Z3432⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3828,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1194,(R Z4132 u45 45),Z1194,Z1194⟩,(R u7 Z1968 7),Z2814⟩,⟨⟨Z552,Z3935,Z552,Z552⟩,Z1417,Z2241,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z763,Z4004,Z763,Z763⟩,Z1561,Z2433,Z3292⟩,⟨⟨Z999,(R Z4068 u45 45),Z999,Z999⟩,Z1749,Z2678,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,Z4088,Z1057,Z1057⟩,Z1823,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3881,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1322,Z4152,Z1322,Z1322⟩,Z2025,Z2854⟩,⟨⟨Z612,Z3959,Z612,Z612⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2304 110),(R u58 Z3176 58)⟩,⟨⟨Z876,Z4024,Z876,Z876⟩,Z1587,Z2580,Z3315⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3708,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1110,(R Z4104 u45 45),Z1110,Z1110⟩,(R (R Z1877 u5 5) u45 45),Z2780⟩,⟨⟨Z453,Z3907,Z453,Z453⟩,Z1379,(R u110 Z2156 110),Z2896⟩,⟨⟨(R u70 Z667 70),Z3975,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,(R u110 Z2369 110),Z3246⟩,⟨⟨Z907,Z4040,Z907,Z907⟩,Z1638,(R (R Z2620 u49 49) u59 59),Z3353⟩⟩,⟨⟨⟨Z190,Z3784,Z190,Z190⟩,⟨Z1158,Z4120,Z1158,Z1158⟩,(R u110 (R u70 Z1940 70) 110),Z2800⟩,⟨⟨Z501,Z3923,Z501,Z501⟩,Z1402,Z2228,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1535,(R Z2404 u45 45),Z3274⟩,⟨⟨Z973,Z4056,Z973,Z973⟩,Z1725,Z2659,Z3437⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3854,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1202,(R Z4136 u45 45),Z1202,Z1202⟩,(R u71 Z1988 71),Z2819⟩,⟨⟨Z567,Z3941,Z567,Z567⟩,Z1421,Z2251,(R u123 Z3050 123)⟩,⟨⟨Z778,Z4008,Z778,Z778⟩,Z1565,(R Z2458 u46 46),Z3297⟩,⟨⟨Z1003,Z4072,Z1003,Z1003⟩,Z1757,Z2685,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1833,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3885,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4156,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2042,Z2859⟩,⟨⟨Z619,Z3963,Z619,Z619⟩,Z1481,(R u110 Z2356 110),(R u110 Z3200 110)⟩,⟨⟨Z884,Z4028,Z884,Z884⟩,Z1609,(R (R Z2589 u113 113) u122 122),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1127 7),Z4108,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2784⟩,⟨⟨Z466,Z3911,Z466,Z466⟩,Z1383,Z2170,Z2904⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3979,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1518,(R u110 Z2377 110),Z3257⟩,⟨⟨Z924,Z4044,Z924,Z924⟩,(R u1 Z1647 1),Z2647,Z3380⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3791,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1176,Z4124,Z1176,Z1176⟩,(R u70 Z1947 70),Z2804⟩,⟨⟨Z527,Z3927,Z527,Z527⟩,Z1406,Z2232,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z730 71),Z3996,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1541,Z2412,Z3278⟩,⟨⟨Z977,Z4060,Z977,Z977⟩,Z1733,Z2664,Z3446⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3861,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1212,Z4140,Z1212,Z1212⟩,(R u71 Z1997 71),Z2835⟩,⟨⟨Z575,Z3946,Z575,Z575⟩,Z1426,Z2262,(R u123 Z3083 123)⟩,⟨⟨Z787,Z4012,Z787,Z787⟩,Z1570,(R u110 Z2464 110),Z3303⟩,⟨⟨(R Z1027 u5 5),Z4076,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1774,Z2689,Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨(R u70 Z1093 70),Z4096,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1846,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3899,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u123 Z1355 123),Z4160,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2054,Z2884⟩,⟨⟨(R Z628 u69 69),Z3967,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1485,(R u110 Z2360 110),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z894,Z4032,Z894,Z894⟩,Z1619,Z2594,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1144 71),Z4112,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2788⟩,⟨⟨Z474,Z3915,Z474,Z474⟩,Z1387,(R Z2195 u59 59),Z2908⟩,⟨⟨Z686,Z3984,Z686,Z686⟩,Z1523,Z2382,Z3266⟩,⟨⟨Z945,Z4048,Z945,Z945⟩,(R (R Z1687 u105 105) u113 113),Z2651,Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1187,Z4128,Z1187,Z1187⟩,Z1958,Z2808⟩,⟨⟨Z534,Z3931,Z534,Z534⟩,Z1413,Z2236,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z749,Z4000,Z749,Z749⟩,Z1549,Z2422,Z3282⟩,⟨⟨Z994,Z4064,Z994,Z994⟩,Z1744,Z2674,Z3501⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3866,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1290 u25 25),Z4144,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u71 Z2003 71),Z2840⟩,⟨⟨Z579,Z3950,Z579,Z579⟩,Z1436,Z2266,(R u123 Z3087 123)⟩,⟨⟨(R u65 Z821 65),Z4016,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,(R u110 Z2472 110),Z3307⟩,⟨⟨Z1037,Z4080,Z1037,Z1037⟩,Z1784,Z2693,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2698⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3876,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4149,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2019,Z2846⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3956,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1457,Z2272,(R Z3104 u122 122)⟩,⟨⟨Z872,Z4021,Z872,Z872⟩,Z1584,(R u58 Z2556 58),Z3312⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3680,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1102 70),Z4101,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1851,Z2757⟩,⟨⟨Z437,Z3904,Z437,Z437⟩,⟨Z1376,Z4165,Z1376,Z1376⟩,Z2117,Z2890⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1510,(R u110 Z2366 110),(R u123 Z3242 123)⟩,⟨⟨Z902,Z4037,Z902,Z902⟩,Z1635,(R (R Z2616 u49 49) u59 59),Z3339⟩⟩,⟨⟨⟨Z187,Z3762,Z187,Z187⟩,⟨(R u71 Z1153 71),Z4117,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),Z2794⟩,⟨⟨Z490,Z3920,Z490,Z490⟩,Z1393,Z2225,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z717 71),Z3989,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1531,Z2392,Z3271⟩,⟨⟨Z951,Z4053,Z951,Z951⟩,Z1721,Z2656,Z3433⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3829,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1196,(R Z4133 u45 45),Z1196,Z1196⟩,(R u7 Z1976 7),Z2815⟩,⟨⟨Z553,Z3936,Z553,Z553⟩,Z1418,Z2242,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z771,Z4005,Z771,Z771⟩,Z1562,Z2434,Z3294⟩,⟨⟨Z1000,Z4069,Z1000,Z1000⟩,Z1751,Z2679,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1824,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3882,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1330,Z4153,Z1330,Z1330⟩,Z2028,Z2855⟩,⟨⟨Z613,Z3960,Z613,Z613⟩,(R Z1478 u125 125),(R u110 Z2306 110),(R (R Z3182 u46 46) u61 61)⟩,⟨⟨Z878,Z4025,Z878,Z878⟩,Z1595,Z2583,Z3316⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1879,Z2781⟩,⟨⟨Z457,Z3908,Z457,Z457⟩,Z1380,Z2158,Z2900⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3976,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1514,(R u110 Z2371 110),Z3247⟩,⟨⟨Z913,Z4041,Z913,Z913⟩,Z1639,(R u123 Z2625 123),Z3372⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3786,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,(R u70 Z1941 70),Z2801⟩,⟨⟨Z503,Z3924,Z503,Z503⟩,Z1403,Z2229,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z726 71),Z3993,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1538,Z2409,Z3275⟩,⟨⟨Z974,Z4057,Z974,Z974⟩,Z1727,Z2660,Z3439⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3858,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1204,(R Z4137 u45 45),Z1204,Z1204⟩,(R u71 Z1991 71),Z2823⟩,⟨⟨Z569,Z3942,Z569,Z569⟩,Z1422,Z2253,Z3052⟩,⟨⟨Z781,Z4009,Z781,Z781⟩,Z1566,Z2460,Z3299⟩,⟨⟨Z1004,Z4073,Z1004,Z1004⟩,Z1760,Z2686,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1086 70),(R Z4093 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z368,Z3886,Z368,Z368⟩,⟨(R (R Z1346 u25 25) u59 59),Z4157,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2043,Z2866⟩,⟨⟨Z622,Z3964,Z622,Z622⟩,Z1482,(R u110 Z2357 110),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z886,Z4029,Z886,Z886⟩,Z1610,(R (R Z2591 u113 113) u122 122),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1129 7),Z4109,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2785⟩,⟨⟨Z468,Z3912,Z468,Z468⟩,Z1384,(R (R Z2191 u41 41) u59 59),Z2905⟩,⟨⟨(R u70 Z676 70),Z3980,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1519,(R u110 Z2379 110),(R Z3261 u125 125)⟩,⟨⟨Z925,Z4045,Z925,Z925⟩,(R u65 Z1670 65),Z2648,Z3382⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3792,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1178,Z4125,Z1178,Z1178⟩,(R u110 (R u70 Z1949 70) 110),Z2805⟩,⟨⟨Z528,Z3928,Z528,Z528⟩,Z1410,Z2233,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u71 Z732 71),(R Z3997 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1543,Z2419,Z3279⟩,⟨⟨Z978,Z4061,Z978,Z978⟩,Z1736,Z2665,Z3469⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3862,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1213,Z4141,Z1213,Z1213⟩,(R u71 Z1999 71),Z2836⟩,⟨⟨Z576,Z3947,Z576,Z576⟩,Z1427,Z2263,(R u123 Z3084 123)⟩,⟨⟨Z789,Z4013,Z789,Z789⟩,Z1571,(R u110 Z2465 110),Z3304⟩,⟨⟨Z1032,Z4077,Z1032,Z1032⟩,Z1775,Z2690,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3660,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1847,Z2753⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,Z2059,Z2885⟩,⟨⟨(R Z630 u69 69),Z3968,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1487,(R u110 Z2361 110),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z895,Z4033,Z895,Z895⟩,Z1620,Z2600,Z3331⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2790⟩,⟨⟨Z478,Z3916,Z478,Z478⟩,Z1388,(R (R Z2196 u41 41) u59 59),Z2909⟩,⟨⟨(R u7 Z694 7),Z3985,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1525,Z2387,Z3267⟩,⟨⟨Z947,Z4049,Z947,Z947⟩,Z1693,Z2652,Z3388⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3823,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1190,Z4129,Z1190,Z1190⟩,(R u7 Z1962 7),Z2811⟩,⟨⟨Z537,Z3932,Z537,Z537⟩,Z1414,Z2237,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z755,Z4001,Z755,Z755⟩,Z1550,Z2424,Z3283⟩,⟨⟨Z995,Z4065,Z995,Z995⟩,Z1745,Z2675,Z3508⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1309,Z4145,Z1309,Z1309⟩,(R u71 Z2004 71),Z2841⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R (R Z1450 u25 25) u61 61),Z2267,(R u123 Z3088 123)⟩,⟨⟨(R u65 Z824 65),Z4017,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,(R u110 Z2476 110),Z3308⟩,⟨⟨Z1039,(R Z4081 u45 45),Z1039,Z1039⟩,Z1794,Z2694,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
