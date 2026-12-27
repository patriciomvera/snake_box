import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 117659824472116) (lf 101716168335497) (lf 101716168335497)) (lf 1026932878448541828) (lf 130307766132933)) (node (node (lf 663569) (lf 3473755) (lf 663569) (lf 663569)) (node (lf 62126769446959) (lf 15435874388) (lf 62126769446959) (lf 62126769446959)) (lf 981897982156300482) (lf 9150666052579047833768)) (node (node (lf 6789122479188201341064) (lf 10201636888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 52232775720983) (lf 132507192058031)) (node (node (lf 87045020344130017658339344) (lf 12080021521) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956079) (lf 68725987057749) (lf 17114587327))) (node (node (node (lf 303109) (lf 3375413) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 1612349146650951718)) (node (node (lf 46730922074131) (lf 3506535) (lf 46730922074131) (lf 46730922074131)) (node (lf 103366442524820) (lf 125358956118106) (lf 103366442524820) (lf 103366442524820)) (lf 15906513101) (lf 1941613)) (node (node (lf 102814874558611) (lf 14362386518) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 66526426882121) (lf 62129856716849)) (node (node (lf 93469629776035) (lf 15435874321) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309471) (lf 1826911) (lf 16712081601))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267629) (lf 128655343566906) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485877768) (lf 62129454243881)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 104465886920854) (lf 136354743648356) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 139104127639757)) (node (node (lf 12684861595) (lf 17046683653) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 119311441666201) (lf 991317)) (node (node (lf 30239321546787) (lf 10201235480) (lf 30239321546787) (lf 30239321546787)) (lf 35737953509409) (lf 123710025195735) (lf 3416479))) (node (node (node (lf 647215) (lf 3342667) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 139650862661696) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 136905372803303)) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023593) (lf 139654620758136) (lf 66524816023593) (lf 66524816023593)) (lf 123709085556937) (lf 62129856929839)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 122610379350219) (lf 136904768684216)) (node (node (lf 100617059360931) (lf 11274977320) (lf 100617059360931) (lf 100617059360931)) (lf 1450199766641705027) (lf 53332555800657) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56629748359235) (lf 129757943210180)) (node (node (lf 1712273) (lf 3375457) (lf 1712273) (lf 1712273)) (node (lf 91880723694654925561987088) (lf 16912449620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315497035) (lf 1630363545496281162)) (node (node (lf 7969822190145161576584) (lf 12080685108) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 12617996333166656798742) (lf 131407411994799)) (node (node (lf 123705863954585) (lf 12483436602) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 105181121517887267174711324) (lf 17114833121))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 102816082649251) (lf 131953610063926) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 130857454854342)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 62129722712109)) (node (node (lf 120409073901723) (lf 15033475168) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 66526963769429) (lf 13577312605488510992432)) (node (node (lf 125905424130211) (lf 16643981329) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 53332690034719) (lf 1144052860462039232))) (node (node (node (lf 6198790635083801870468) (lf 3506497) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234469) (lf 139650460008506) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 66528037642341)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136309) (lf 131956831289446) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 132507057823917)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 106115557187765) (lf 136904298930329) (lf 1024053)) (node (node (lf 56628540153895) (lf 125354526933016) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238511067168) (lf 140202833862871) (lf 3547567))) (node (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 123158724870216) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 128108608430249)) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (lf 101717107974313) (lf 8855446076609906933904) (lf 69826572574799)) (node (node (lf 14966579355) (lf 15435874311) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 14967070923) (lf 16980484317)) (node (node (lf 6715398561535624495238) (lf 125355600674856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 12986944728738600452128) (lf 3326223)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834057990211) (lf 1062977070777794724)) (node (node (lf 1234000593027235859) (lf 3490145) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8855301943827497287824) (lf 125358687682646) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315497029) (lf 131407546245323)) (node (node (lf 50031738724379) (lf 12483338298) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405299277976) (lf 1777753) (lf 140203773452463)) (node (node (lf 8265006124671624741008) (lf 688145) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405487) (lf 139103053766861) (lf 17114800321))) (node (node (node (lf 319495) (lf 3359035) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 105565599039546) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 130857387475110)) (node (node (lf 702645114753925252) (lf 3178861) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11437260579666835849238) (lf 128657893703776) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5302214727) (lf 110016824881924623227781164)) (node (node (lf 1286173) (lf 15436128358) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 66526426865689) (lf 16175194349)) (node (node (lf 99517413531813) (lf 17046683665) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751548574) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 1286289) (lf 3211591) (lf 1286289) (lf 1286289)) (node (lf 12685025453) (lf 119859653066816) (lf 12685025453) (lf 12685025453)) (lf 128106595147913) (lf 66528037642313)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772715033) (lf 131957099724906) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 8117414157133615939732) (lf 12214919222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 1117015867454570648) (lf 13724936103171109584948)) (node (node (lf 88858040197222780681601030) (lf 136349643374616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953575609) (lf 140202699612367) (lf 3227913))) (node (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 136904835899593)) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184567) (lf 1794243) (lf 61030076833839)) (node (node (lf 8191210140627843104918) (lf 16643981319) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 1810525) (lf 2089087)) (node (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 15101321433) (lf 3211543)))) (node (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 109963377180726) (lf 58827831877675) (lf 58827831877675)) (lf 98530627489893313900199942) (lf 1612349146718330950)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 136353804124246) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 130857723322538)) (node (node (lf 10404224882845128286226) (lf 13422862408) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414164371881812010) (lf 48934106603545) (lf 9372026984762365821102)) (node (node (lf 1306066984232058915) (lf 15033171985) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691372703) (lf 1135030266232520908) (lf 16980517089))) (node (node (node (lf 1368199) (lf 3277117) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 57729259986953) (lf 57731273498697)) (node (node (lf 30238247673875) (lf 3375473) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 132507057873069)) (node (node (lf 6241394717) (lf 16643981317) (lf 6241394717) (lf 6241394717)) (lf 35738222026797) (lf 66526426767385) (lf 16175145169)) (node (node (lf 6641602578041397330052) (lf 100065759117336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 69825364451407) (lf 3227907))) (node (node (node (lf 1417373) (lf 3424585) (lf 1417373) (lf 1417373)) (node (lf 8707709976289488486564) (lf 128655746220096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502109321) (lf 132506789404901)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 136355548954736) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192777) (lf 1957999)) (node (node (lf 2080595991) (lf 688135) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 1558297154291458074) (lf 16712016089)) (node (node (lf 127004935774371) (lf 100066832859176) (lf 127004935774371) (lf 127004935774371)) (lf 7121298999747529801888) (lf 9371954918371161194654) (lf 3260685))) (node (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 14362001492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 84122774184073) (lf 1187845) (lf 84122774184073) (lf 84122774184073)) (lf 106115288703145) (lf 6241820693) (lf 132507192090831)) (node (node (lf 53330676293663) (lf 17046683655) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 89464347826474012186542088) (lf 102266661453876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125907840311491) (lf 15101272225) (lf 3424537))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 128105521160359) (lf 119858847760436) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 130307766132901)) (node (node (lf 1187977) (lf 3490139) (lf 1187977) (lf 1187977)) (node (lf 62125695672361) (lf 15704342612) (lf 62125695672361) (lf 62125695672361)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 11274616837) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 1540282755513507910) (lf 140203907735759)) (node (node (lf 87046200935750735069642768) (lf 12080783412) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956063) (lf 53332555767837) (lf 140203706269886))) (node (node (node (lf 565253) (lf 3391797) (lf 565253) (lf 565253)) (node (lf 102815948431523) (lf 125356540198966) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 131407277777063)) (node (node (lf 46731190542357) (lf 3539303) (lf 46731190542357) (lf 46731190542357)) (node (lf 101167217803412) (lf 126458467762266) (lf 101167217803412) (lf 101167217803412)) (lf 14832738501) (lf 62129722712165)) (node (node (lf 120407060603027) (lf 14630469637) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 48934106505241) (lf 62129722695761)) (node (node (lf 1351717) (lf 15436226662) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 53332690034775) (lf 16711950529))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234853) (lf 131953878499386) (lf 7315234853) (lf 7315234853)) (lf 99135754527527676485861384) (lf 66527500755017)) (node (node (lf 30238650327059) (lf 3506545) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 139104127639725)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 68723839311925) (lf 136903762043033) (lf 991285)) (node (node (lf 56627600613411) (lf 117657945423896) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779568176) (lf 123710025195727) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468967) (lf 13422461000) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 132506789404873)) (node (node (lf 7896026205551422750854) (lf 3506557) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023577) (lf 139654889193596) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 14832853195) (lf 2072701)) (node (node (lf 127005338427555) (lf 117659019165736) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 53332555735073) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 128654940913716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834058006599) (lf 129757943210148)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 17046683732) (lf 106114751783081) (lf 106114751783081)) (lf 5436448837) (lf 1630363545496281130)) (node (node (lf 7969822190145161560200) (lf 12214255621) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 123705863938201) (lf 12886089792) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672799) (lf 123709890977997) (lf 17114833089))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (node (lf 129204361715875) (lf 136351656640566) (lf 129204361715875) (lf 129204361715875)) (lf 8486466154191170060422) (lf 130857454854310)) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149973103861798) (lf 139652607492186) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1695823) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 15301640197) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 53332287332377) (lf 13577312605488510795824)) (node (node (lf 99517413499043) (lf 16644186232) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 53332690001999) (lf 1144052859925168320))) (node (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 109964048269376) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 62129454227529)) (node (node (lf 84022336846697872777953286) (lf 3375481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558569) (lf 136354877866086) (lf 35737953558569) (lf 35737953558569)) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 12684861589) (lf 10201653272) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 136903761928345) (lf 827477)) (node (node (lf 56628003266595) (lf 126454038577176) (lf 56628003266595) (lf 56628003266595)) (lf 11806208974138999439392) (lf 122610245099727) (lf 3383707))) (node (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 136905372803301)) (node (node (lf 31338296188951) (lf 3441023) (lf 31338296188951) (lf 31338296188951)) (lf 101717107974297) (lf 1794263) (lf 69826572574767)) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401632412) (lf 14967070875) (lf 16980484285)) (node (node (lf 8486285992611741450374) (lf 126455112319016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630403) (lf 12986944728738332016672) (lf 3391763)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151012419) (lf 1892455)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827363070096) (lf 126458199326806) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7315628109) (lf 131407546245291)) (node (node (lf 32437673615379) (lf 12885426181) (lf 32437673615379) (lf 32437673615379)) (lf 1531963) (lf 53332287348821) (lf 9372026984762366017742)) (node (node (lf 8265006124671490523280) (lf 1187924) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405471) (lf 139103053766813) (lf 16980582641))) (node (node (node (lf 581639) (lf 3391803) (lf 581639) (lf 581639)) (node (lf 1053937981860438178) (lf 109963645616186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 48933166964805) (lf 1908841)) (node (node (lf 810733704834072708) (lf 3309933) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 132507057873125)) (node (node (lf 2214830107) (lf 15704563818) (lf 2214830107) (lf 2214830107)) (lf 104466155389082) (lf 66526963769417) (lf 16175194345)) (node (node (lf 125905692598437) (lf 17046839422) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751483038) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 1417361) (lf 3227975) (lf 1417361) (lf 1417361)) (node (lf 12684992677) (lf 123158187999296) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 66528037642281)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (node (lf 66524279136297) (lf 136355146301546) (lf 66524279136297) (lf 66524279136297)) (lf 53331750395977) (lf 8855504637150434525356)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 1794139) (lf 2039929)) (node (node (lf 88859811120685952352403462) (lf 138548666662936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12953575585) (lf 140202699612319) (lf 3178765))) (node (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 84628054252196339615170568) (lf 57349) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107875993) (lf 1794195) (lf 69826438291535)) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 53332555817045) (lf 210015244632158)) (node (node (lf 26940786663433) (lf 138549740404776) (lf 26940786663433) (lf 26940786663433)) (lf 46734412161093) (lf 15101321425) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 12214501430) (lf 58827831894059) (lf 58827831894059)) (lf 98531217785703672605851654) (lf 1612349146718330918)) (node (node (lf 1237139) (lf 3408231) (lf 1237139) (lf 1237139)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 10404368998033204142098) (lf 688133) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371881811994) (lf 53332287348809) (lf 9372026984762097385646)) (node (node (lf 11208532131) (lf 15033573472) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 1008927827197264028) (lf 16980517057))) (node (node (node (lf 1630343) (lf 3309885) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 123157785346106) (lf 3288703019) (lf 3288703019)) (lf 99135754527527676485877828) (lf 57731273498665)) (node (node (lf 47830433718291) (lf 3408241) (lf 47830433718291) (lf 47830433718291)) (node (lf 104465954168998) (lf 126459138850916) (lf 104465954168998) (lf 104465954168998)) (lf 14966989007) (lf 139104127639781)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 123709622509769) (lf 8892402629997261095088)) (node (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356260913) (lf 69825364451359) (lf 3252619))) (node (node (node (lf 1679517) (lf 3457353) (lf 1679517) (lf 1679517)) (node (lf 1433647) (lf 131954281152576) (lf 1433647) (lf 1433647)) (lf 128106595131529) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (lf 101553310987325458780586000) (lf 62129856929895)) (node (node (lf 4228112407) (lf 1106004) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 1558296054712582170) (lf 16712016057)) (node (node (lf 100617059377319) (lf 102265856147496) (lf 100617059377319) (lf 100617059377319)) (lf 1597507) (lf 9371954918371161129118) (lf 3293453))) (node (node (node (lf 139273) (lf 3359067) (lf 139273) (lf 139273)) (node (lf 1450033) (lf 14630469716) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 119307280507029) (lf 1089553) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703129) (lf 5704818709) (lf 132507192090799)) (node (node (lf 53328528777241) (lf 17046757502) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 89464347826477860678582280) (lf 105565196386356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840344261) (lf 8302034753247350751392) (lf 3473689))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 123157382692916) (lf 128104447402121) (lf 128104447402121)) (lf 43435608825923) (lf 128108474179749)) (node (node (lf 1319057) (lf 3342685) (lf 1319057) (lf 1319057)) (node (lf 62126769446957) (lf 16107044948) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 61030211084363)) (node (node (lf 7969822190145161576596) (lf 11275378728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 1540282755513507862) (lf 140203773485287)) (node (node (lf 88521357631641) (lf 12215001142) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705591) (lf 68725987057741) (lf 17114833145))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 46732801155093) (lf 3359083) (lf 46732801155093) (lf 46732801155093)) (node (lf 103366241058964) (lf 131956025983066) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325) (lf 68727060930667)) (node (node (lf 120409073885339) (lf 14630821978) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 66526426882073) (lf 62129454063665)) (node (node (lf 88255274414894044026257412) (lf 15704662122) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866543) (lf 53332690034767) (lf 1144052860462170336))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365933) (lf 136351925076026) (lf 7315365933) (lf 7315365933)) (lf 114912455614661) (lf 66527500754985)) (node (node (lf 47830836371475) (lf 3539313) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 139653278580836) (lf 35737953558581) (lf 35737953558581)) (lf 14966972615) (lf 139104396091621)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 95509714816837451367415836) (lf 136904298930377) (lf 1024101)) (node (node (lf 30239724216359) (lf 119856968712216) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238779568160) (lf 140202833862875) (lf 3482023))) (node (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 117661166649416) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 8855378520966094717072) (lf 62129856897103)) (node (node (lf 10671579287) (lf 15301640199) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 14832853147) (lf 8389500989)) (node (node (lf 127005875298467) (lf 119858042454056) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 12986944728738600517712) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3391779) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 131953475846196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151028807) (lf 127558718357668)) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (node (lf 7084346957107568115856) (lf 119861129461846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241787981) (lf 13355938164705535279146)) (node (node (lf 1269787) (lf 12214902838) (lf 1269787) (lf 1269787)) (lf 9150449853405433594024) (lf 14564384919) (lf 140203773485231)) (node (node (lf 123708011454617) (lf 13422362641) (lf 123708011454617) (lf 123708011454617)) (lf 96114251527134608856825886) (lf 139103322218715) (lf 17114800369))) (node (node (node (lf 73735) (lf 3506487) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 138550679928886) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 3506539) (lf 99516339626131) (lf 99516339626131)) (node (lf 1396149973103861782) (lf 125359358771296) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436465227) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 15301910628) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 66526426865737) (lf 13577312605488242360368)) (node (node (lf 125905692565667) (lf 16912449553) (lf 125905692565667) (lf 125905692565667)) (lf 7084410014100092207262) (lf 69825498701911) (lf 1144050660901912768))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 12885590080) (lf 15906218155) (lf 15906218155)) (lf 114912455614601) (lf 62129454227497)) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953558553) (lf 138553901154406) (lf 35737953558553) (lf 35737953558553)) (lf 1712209) (lf 139104127590573)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 1117015867454570696) (lf 827445)) (node (node (lf 56628540137507) (lf 128653061865496) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421857) (lf 140202699612375) (lf 3178761))) (node (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 132506789388489)) (node (node (lf 48930482233367) (lf 3473791) (lf 48930482233367) (lf 48930482233367)) (lf 136901614297269) (lf 1761475) (lf 69826438324327)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 9298010295745849426076) (lf 14698504347) (lf 16980353213)) (node (node (lf 8486322024707362447494) (lf 128654135607336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1663171) (lf 12986944727638820388896) (lf 3424531)))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 57731273252903)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 128657222615126) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 12885991488) (lf 50031738740763) (lf 50031738740763)) (lf 34638710399003) (lf 48934106603593) (lf 9372026984762366017710)) (node (node (lf 1335331) (lf 14362484822) (lf 1335331) (lf 1335331)) (lf 140200686117051) (lf 139103322218701) (lf 16980582625))) (node (node (node (lf 1122439) (lf 3506491) (lf 1122439) (lf 1122439)) (node (lf 1053944579064430763) (lf 12482936890) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 40136939708425) (lf 62129454243941)) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 139104396091627)) (node (node (lf 4093878299) (lf 16107044869) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 53332287234073) (lf 16175194321)) (node (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588483047582) (lf 69825364451415) (lf 3195139))) (node (node (node (lf 1679505) (lf 3342663) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 125357211287616) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 118209782161559) (lf 3506553) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279136281) (lf 138554169589866) (lf 66524279136281) (lf 66524279136281)) (lf 62127843418185) (lf 9298240007368015970476)) (node (node (lf 2214846491) (lf 12886007872) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 51133398212635) (lf 8121032793)) (node (node (lf 96218610196643) (lf 139648178307096) (lf 96218610196643) (lf 96218610196643)) (lf 12953559225) (lf 9371954918371161194702) (lf 3195149))) (node (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 138551887888456) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 84628054252200188107210760) (lf 1105925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297257) (lf 119861130313874) (lf 132507192090855)) (node (node (lf 35736342749209) (lf 16912449543) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 53332555817037) (lf 210015244632126)) (node (node (lf 89462576903014139050622984) (lf 139649252048936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 15101321377) (lf 3375385)))) (node (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 117659958689846) (lf 58827831861283) (lf 58827831861283)) (lf 98531217821735768159698950) (lf 1612345848116068390)) (node (node (lf 1269907) (lf 3424615) (lf 1269907) (lf 1269907)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 129758144315562)) (node (node (lf 102815008792731) (lf 1089620) (lf 102815008792731) (lf 102815008792731)) (lf 1414163272302936090) (lf 66526963769431) (lf 1974385)) (node (node (lf 11476967587) (lf 15301640209) (lf 11476967587) (lf 11476967587)) (lf 140200686117023) (lf 1135030266232520860) (lf 16980385985))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 125356808634426) (lf 4094009387) (lf 4094009387)) (lf 99135164195684672269221896) (lf 66528037642343)) (node (node (lf 30238650343447) (lf 3441009) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465954168982) (lf 128658162139236) (lf 104465954168982) (lf 104465954168982)) (lf 16040730831) (lf 130307900350669)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 136904298930391) (lf 1024121)) (node (node (lf 8412526040113757855876) (lf 105563317338136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356162593) (lf 69825364418639) (lf 3326211))) (node (node (node (lf 1679533) (lf 3490121) (lf 1679533) (lf 1679533)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279119913) (lf 139654083887216) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573325) (lf 69826572574827)) (node (node (lf 86441664369572614550798358) (lf 14362001415) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 1558297154224209946) (lf 16711884985)) (node (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (lf 4765294659) (lf 9371954918370892693662) (lf 3326221))) (node (node (node (lf 270353) (lf 3391835) (lf 270353) (lf 270353)) (node (lf 35737416622121) (lf 15033172052) (lf 35737416622121) (lf 35737416622121)) (lf 129207314800843) (lf 9150666052579048063144)) (node (node (lf 101715631349911) (lf 1187973) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184565) (lf 12544200349672429617172) (lf 140203907735783)) (node (node (lf 53330676293661) (lf 10201735192) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 51133398294557) (lf 17114718431)) (node (node (lf 89464347826477860678565896) (lf 109963242962996) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 918844288368394372) (lf 1876069) (lf 3490073))))) (node (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 125356405981236) (lf 128104447385737) (lf 128104447385737)) (lf 47833655337027) (lf 130307497435301)) (node (node (lf 1450129) (lf 3318163) (lf 1450129) (lf 1450129)) (node (lf 62126769446953) (lf 16643981396) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 61030211084331)) (node (node (lf 7969822186296669536392) (lf 12080021509) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 1540279456911376406) (lf 131407411994831)) (node (node (lf 123705863954589) (lf 12482723857) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 68725987057693) (lf 17114833137))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 131407143297191)) (node (node (lf 83417800140907063963435012) (lf 3391851) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163456660) (lf 136354072559706) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 62129722712141)) (node (node (lf 120407194820755) (lf 15033171973) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 53332287332425) (lf 13577312605488510992464)) (node (node (lf 99517145063587) (lf 16107315312) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 69825498701915) (lf 1144052860462170304))) (node (node (node (lf 110512261243017) (lf 3473729) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686315) (lf 138550948364346) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 57731273269289)) (node (node (lf 47832446984211) (lf 3342709) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772813337) (lf 128658296356966) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 132507057823949)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899516968988) (lf 123709622395033) (lf 1024085)) (node (node (lf 56628003282983) (lf 123155503644696) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779502624) (lf 123710025195679) (lf 3514795))) (node (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 119860189937736) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719541) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 12819095707) (lf 15301927012) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 121510733373595) (lf 1711436585126035516)) (node (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (lf 1614019) (lf 12986944728738600517664) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 123159664394326) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315529805) (lf 1630363545428901930)) (node (node (lf 32437673631771) (lf 12482723845) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433495704) (lf 999917878962077846) (lf 140203773452495)) (node (node (lf 8265006124671624773776) (lf 13422960712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405495) (lf 123709890977949) (lf 17114800353))) (node (node (node (lf 188423) (lf 3522871) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 139650191573046) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 127558852591782)) (node (node (lf 99516339658901) (lf 3539307) (lf 99516339658901) (lf 99516339658901)) (node (lf 1396146674501730326) (lf 126458870415456) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436465223) (lf 110016824868412175078228012)) (node (node (lf 981871590655615122) (lf 15435874309) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 48933972287513) (lf 13577312604388730732592)) (node (node (lf 125906229436579) (lf 16912621692) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751548590) (lf 53332690001951) (lf 1135043461647171776))) (node (node (node (lf 9887797121271134814212) (lf 3391811) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 117660629778496) (lf 11879686309) (lf 11879686309)) (lf 119310502125705) (lf 57731139051561)) (node (node (lf 84023517546408279781031942) (lf 3424633) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 139653412798566) (lf 66524816023607) (lf 66524816023607)) (lf 53331750412361) (lf 9298240007368016167116)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 139101174472891) (lf 1008925627905540248) (lf 696373)) (node (node (lf 56628540203047) (lf 131951596797976) (lf 56628540203047) (lf 56628540203047)) (lf 12953575613) (lf 122610245099679) (lf 3211529))) (node (node (node (lf 1695879) (lf 3359063) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 128656283091016) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 132506789388457)) (node (node (lf 48932092846103) (lf 3506559) (lf 48932092846103) (lf 48932092846103)) (lf 106115288719513) (lf 1761427) (lf 61030076833871)) (node (node (lf 14966841503) (lf 16107233392) (lf 14966841503) (lf 14966841503)) (lf 9298023808193998979228) (lf 999920078253801626) (lf 139104060407996)) (node (node (lf 8486322024707295297670) (lf 131952670539816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 15101321437) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 105565330604086) (lf 32438613270563) (lf 32438613270563)) (lf 56630687948871) (lf 61029808136231)) (node (node (lf 1220755) (lf 3391845) (lf 1220755) (lf 1220755)) (node (lf 11363464596172608667668) (lf 131955757547606) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 130857723322570)) (node (node (lf 50031738707987) (lf 13422362629) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455803985946) (lf 66526426882133) (lf 8855513644349823500462)) (node (node (lf 2886000675) (lf 14630920282) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 139103322218653) (lf 16980582593))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 1053944578930204834) (lf 117660227125306) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 48933703852103) (lf 66527500755045)) (node (node (lf 17044108140563) (lf 3285391) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 35738222026805) (lf 66526963769369) (lf 16175177961)) (node (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 9371806279240076607646) (lf 52232909938719) (lf 3219847))) (node (node (node (lf 1417349) (lf 3375433) (lf 1417349) (lf 1417349)) (node (lf 15906349229) (lf 126456722931776) (lf 15906349229) (lf 15906349229)) (lf 128107668906181) (lf 66527500509225)) (node (node (lf 100615985488019) (lf 3539321) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 139653681234026) (lf 35737953542185) (lf 35737953542185)) (lf 62128917192781) (lf 9298240007367613317292)) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 1558297154291458122) (lf 1693419987324829752)) (node (node (lf 100616656707747) (lf 98967321215016) (lf 100616656707747) (lf 100616656707747)) (lf 12953559201) (lf 8265145767599913156766) (lf 3244301))) (node (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 84628054252200188107194376) (lf 139269) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614297241) (lf 51132995510293) (lf 140203907735787)) (node (node (lf 53328528793625) (lf 16912539772) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 68725987057755) (lf 210015244501054)) (node (node (lf 89464347826477860678582308) (lf 100067638165556) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907571876035) (lf 123709890961569) (lf 3408153)))) (node (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 119858981978166) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007083520195) (lf 13208364209916567142438)) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 103366442524836) (lf 123159932829786) (lf 103366442524836) (lf 103366442524836)) (lf 14832771277) (lf 130857655943338)) (node (node (lf 120407194837147) (lf 14362001413) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371814563866) (lf 53332287348761) (lf 62129856946225)) (node (node (lf 11476983971) (lf 15302008932) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 1135030266232406172) (lf 16712081633))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234859) (lf 126456320278586) (lf 7315234859) (lf 7315234859)) (lf 99135754527523827993837576) (lf 62129454243913)) (node (node (lf 47830836387863) (lf 3457393) (lf 47830836387863) (lf 47830836387863)) (node (lf 101167352037526) (lf 131956697071716) (lf 101167352037526) (lf 101167352037526)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 136903762043081) (lf 991333)) (node (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (lf 35738222010401) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3195211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449485359) (lf 138551351017536) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 128108608659625)) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953443865) (lf 138555109113976) (lf 35737953443865) (lf 35737953443865)) (lf 132505178595529) (lf 62129856929871)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 14967087323) (lf 136904835801273)) (node (node (lf 127005875314855) (lf 109962437656616) (lf 127005875314855) (lf 127005875314855)) (lf 5033746499) (lf 1843297) (lf 3162383))) (node (node (node (lf 401425) (lf 3440987) (lf 401425) (lf 401425)) (node (lf 62125695688745) (lf 15301640276) (lf 62125695688745) (lf 62125695688745)) (lf 129207314768067) (lf 8855486620552901755048)) (node (node (lf 119307280490633) (lf 10200743941) (lf 119307280490633) (lf 119307280490633)) (lf 101716973658265) (lf 1761367) (lf 132507192058063)) (node (node (lf 53330676293657) (lf 11275477032) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956087) (lf 53332555767885) (lf 17114718399)) (node (node (lf 128104447402149) (lf 12080283700) (lf 128104447402149) (lf 128104447402149)) (lf 1026930679425286276) (lf 13134568226422339960868) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7c47281ff0f96240c40a81f88007007400f80f70ff61f1440c87f90f8622343fa87cb11ca242c1a189130f221e841788941126a1d845ec85ad121e1ddc2f5877317220e1c26c86e300062e7c48b4343803a007c07b87fb0f8a20643fc87c3111a21143fa87cb11ca242c01085c9120e208c1a1893d0f261e1449a89410b5a1ddc2f5877306e20e041dd84d10dc60af40018ba68b93008400e8b97169a0bb41b881bf0ec20f14319833503f20a7c0ff890281db247c00080b501da03ac2e4481b979213f23e0c023003a136431f8b768b93008c00f881b12261e8c3cb8791124e24f44a0891b0b0213f443387c1111617242f3481b91ea006c16682d905be242c4838b891205205e379877281db03b43ddcba1122517262d389228a03136422140ed923e000448d80ed052f249c3ca87471279074e176876081db008c00f801d02fe03dc3fb87c110ce13f42b98922800303b4280800082b71b1c02f400180022ec2077c7c9103500060008ba91225033e468881680031724485891f01de03b405a800111e6074c1b8815b172e033c48387f30f761f8c5b98371172e241c47b88f307020de4031890f09562d8c15e81bf05ea240c14b87cb11ca20843b986e9126a2edc5ab48218b72248a14bc021003e007440a882103ea0eec14b41d39602074a5bdc16f04e60eca580cb4d05da14443b08633037e23d4010801d00362dec48181f9102e1f0c42283c5066a0a7c0cd8b008b93247c07780ed016a17241bf8bba8b9314445c589410b921e3c5d7878d125e249c49e89350a6a245c5c2890317662f4a5c2c021003a2e140e48b9a97172e2c0e9c907176e074c4934b8b8a22008400e8b7b12062edc493879f126a0a1c1e48841108a1f2c3e188e5102e2e2c0fe8655122d2dee2888b75176619cc48b892b0a6a2dea491c4eb12452d865b0891296bf2d7c4504bdd8dc618d430d4bdb881e140a5ecc38f05792f5e1d1832c976b16b43bb45018182242c05a85110a4a147c291850101de24e449389170f2a2ed449e8bd586e22e5c5e9c749120d2ed63d187950f3e1e3c489893d126a25043bb88e50f9621041e283c906860a1c5da890697a3108c3144bcf8ee62f365b488889047008400f801d01ee0a5c41187f696e725045d78b72979709cc03b4bc990d217b45e3c7c311192f160df8b4c973f008400e86330cf62e7a411c8e11045172628885c8912f238444b47fd91261ff25d0c79717412ec65d889389753246c298852b1752249a5ddcbbb1281172648d852b0a5e249c48b85c917852e6e0fc828710322e6c1e44b8b97161ddc49785a11787108c2874bc191d61f0c41482aa977f20944738840977b1f0c4674bbb976224e43c7891b0a56249a5dcc8cf11a221125dbc52b12352ed64818bb38cf62dd25d8c53112352ebe3c48785124e14dc49c4bad86fe0aaa5d5c34f06592dae5b5877697531e8c49c4ba785ea07d44814ba586aa0cb25d1c79517432e3c49e4b9f83f2240a5cec81907862e6e3e288469733234c44f861a972f0bb415e4b958f8a20625b0c74916c12e4e366805e97231e843b986e91269237e47088de971f1d1c48d41d38e92074a599cb3311c92e360ef82be97171e7c3ba86e312692e265a681d716012e1e32d8760970b19043c689349707169c3bb4b8185ce0af25aecb5d03f12dfe17a82be86c30d8402f4b7d85d20afa5bdc9270e8a074a5bcc8e110cd2dde37184430eea2da442b4b7586021d825b9c74912792dc617c8b6f836a082a5b6c6e30eae1dd45b5c8cb16d3239c4724b67836a0a7a5b2c8cf11a222f20e9c7951279000e47b800311e6018c0e987e31027232440948318f9620c25b1c2c111f223d41d0839f00ed2d765ae881896c31e5c49e4b5f887e21763e3885c96bb1f145adc8d30ead12d620b8503096a18625acc87311a223aa5abc79f124d2d56211862e90a723244294b538dda1dd25a8c503080618ba5a7c74112352d3617682be9697108c332862e9693239c44c4b478c1a182c25286c900bd2d16306860b094a0ff259dc4c716752d0e38884c700ed2d06117869e967f1a8c3454b3d83b2199c31748a591ce229259dc27700ed2ce60df81a0966f186c59ac1f711322cce4738814966303240638b08965f0aac30d8b2d9056227e460889e965722f43934b2981820ab2593c1c905552c9630786090ce606e2591c59100bd2c861ac8b0e963f1a6434f82570936017a3eac04f03061f5446d88088fc31f8458ec04f0f6f1edc3ea4b1b8db6186a3d8c7b100092c6623f869c962f001402787b111b21f4a58ac8cb1627239c4124b1191321862587c6c30d82017a586c34906592c2e1c28774961307340e78b07800a018c3da88db0fc12c163f0806296070f9434b4b0189da13bc00c4aff83be18ba57ec74114f92bde57b8afb8e82293257bcaf714520b3c3ab8af98e822bc257bcaf7059e1d0450d4af78eae2bd631e8aeb8e822a02574caeb15d12bbe16d8a1695d72bac57781b5142e2bce17089d895e32a0431e8a8495df2bac16982cf036a2772576caed151e14cc5324aed8a3a14845344aeb85860a7c574c649142e0b6c4fb464985920b3c4fd46378c6e2b04565863515b118de31b8abb0c7a2afa31bc6370c922b22573cae715d229e428e8a7c95d314a428b8a8e95cf2a1c54c851315692b9639f874114fd) (ReplayFast.packedGroup 6 0x50458f43d986920f62368c0630fbe1f32364c6bb0d31056e364815a8d9f1b3c02e86d098ef077c15d489d91a2227430d4c758c9a2ea2639cb0b0eea31c61bc8a1698df079416043b180b6016436943af876201c41d74c6d98062c2a635c0c10a46141a634cc350ee9319e21484b9098e1cea632c5950b2e017a631c5ab0bd612bc28143d587aa0f3c15d4c6180b601741b44c5f85ee0354630810908a2317a630c145031e058415e4c5f8a1e0af415f878116f531760b783b298b7136436d863f0d4a1c9a62cc2a3053e052c0584c578732034c15e4b45968a00ac3064c558596314e1b982aa988707246218618979700e45e54c518cd61842627c74f0e9a29fa626c97300ed312e2b783ed09051f7e46c87de98930f942414c4787460b02622c7851365310e59682aa98830a1c397486991a221a261fc74f130530f63a789928ff323443fc4c35986a23b261dc747132530e64c98c378e8e26ba42cc8d110b120be426882e986b227c30c4c338a061864618c89f10e930be611884697cb146c5f24c2d977a1d5a615c65b0c5530a629c875697632ec43ab4c27981626aa612c8ed0e5a308e46088be98431e1438c4c1f836a197c3064c1d86f21dd260dc6e3081e30663e28772982f03041668baf06fe2f241564c158026005c27a4c13855a2cc415547e38fc6018a608c6590c11303e32b8756981b2f342f348cf82fe179c46787569123224c4484c0b8e82264a604c17f175e179c603c82311113016371877298071c9c472c8e51803239c45c4bff91be222a5fec085010603545fdc2f702112fe636d861897ef136429985e48f8f1f1c44847c3913a1f0c475877297eb2d244324bf38112020c5f8c4230cca14fc2324bef8a7e1d825f6c52b17d705fc2f34be98392186a5f3c52717cb13642f24be386fe2f044334be191d620a6468882897bf23ac5eac8d111392f4e02888fd01aa036405847c797121f1c4614bc990ee224c4164bc78e8226aa467cbc7119d2eee319865b0cd6268c4d381c9176f0a1c0fd4bb19046232a5d7c0c10a092ea61438728974f1b743b94ba389e604b25d0c3350edd2e7e0f2862e97370de45c1484b91e20f143e4c7c910952e462078b8f8dda18625c5c5ad0ee52e2626c872e970b1bb430d4b7785ca1d5a5b9c0c116cf0dcc1564b638e96264a412c82511ce1fd2050c94511f201e405080a3162d1ed646d87b496c305f43f0c7e100c52d7e06082ae96af103c26c8b118c36172421d448991ce2c42238c68f0d1612242384b4f8dda0f02591c17906fa0f22580c301042524d619b83c48fa706fc30d47b38fa6013a3d8c7b30f61249e10c821d0ab2155c088811708de11ac58b436387ca125c20042b783360adc151436186c60d82491c70103c618aa48fc4a307f9245e25184009217242c48b89df0c9a29aa48bc6550c9627a2489ca910c6a2a4a485c90b157d193e319802900562464327860d1259242e538864f13dd240e2c98b2291ff0d7c15048f7884218a242dc1d7057d2066460885a8f97168c2f347c186e606fc155443d870a2ed21e0c37f0ee90a5e5af8618804706fc15f4001852e24e40008023120e1d343a4892b127a19cc3cb890305ae244a011c0b512361d1c3a5893d12561e4c3c287950f2e19c432d89351282249c4898917125e206429387c080030b0c00088ff016a008c00e87610a22152c2a485431236245c493891f0e9e1d1c3a58907127a24ac3c987850f2e24d44a0891309b220643e085ad176a24bc47287cb10ae222445c8443087a17ac32a84030782240c31481b50db223cc305429792720a5c483874f123523ce350872a90df16b4433c37f0eed208620785ad176a1f165ac85028687234443942978f8a000447f80b50046007414b83430a9615243ac891b122e249c3a3893d0f261e143cb89351282244c26c85ad10321ddc3e088e511d624bc3e587c310ae20a4221843d0caa100c481862f037e077c155890a86870d0c3e28297000223fc05a883d12361d1c3a5893d12561e4c3c287970ce2196c49a89411042244a41ec3030ec10a5e48d8513052d208e473886e8f8b000447f8303016a247c2a187610f8a2e3c49e87930f0a1e543cb89351282249c489891b0e9624ac338865b1043245c49787c110330dc41bf8b9712151fa614381fc8f8b247c00088ff0606150c3b08b8f127a1e54493891b0a4e1d2c48b867112551efe3f288b710791eee0da866f0c151c86207861881db0d2414f400180022d3c49c40eb80c61efc3f440038ef60f2439085ea800303b4060890b000202d400180eb0f8a1eea3fdc4d90bd51f165cb8b4d06e21f1448987a30f2e1e44493893d128216b45da88e50f9622242f3858112351f160df82c305be240c0ef892f06860dc45c7893d0f261e1449a89410dc616b45da88e511d61f2c3e188411112227448d85eb0c361d2c392892b078e0cd45b347bb920e0b645b045c99132239c42b400381da030405f8001016a000c1a1cba3124d000e48580030eba0d0c0bf87ba8687007c00e80f70fea1f2c472834312261e5c3c8893d12822f545da4343803a007c07b87f90f8621143fa87cb11ca0af41b883c5176a25043c283a3127a0cf448740039216000c0bf89130f2e1e44178893d128216b43a489070ec218cc3c8894105e2008400e8b81169a0dc41e781bf0eee)) (q (ReplayFast.packedGroup 6 0x1dca67bc7c911e133d62078c3299e719ac3054cf1850e0b5c1e14cef8cb619c45364ced870a0ab2675c4c7085133a65d78a2899cf196c3144ce584fe1cb2671c389070e1f82670c0b505792c5e08b8b16932f020403e85ea907f265c008800d001e20fa47dc28711f532ee411817f1975337e40288a5124e1a2a3f9c7f30fc5001601984b10836001442a4cdd9406168c5004cdb8b4629e216dccdb05c20b6c4eb4cdb93ba0b744fd42c985920b4c16e89f68593275c16489d899b3336466d8a9f0b6a2a3a66dc5a70b5a2a3266ccab9153a168c555422184421a6a25dc4bb098a119266bc373067a0f0a63cc22f18f1335626b84d10fc1326e39e88b682d305a40974c7184e209d40d04c6783c618c262bc6b90d2d2eae03a84c10d3e24141184b6d939e272c62d89be92f712ec274497782fe17a24b3c96f12cd25ce1bc8385142d25be3bb896318e125b64b18a29174e289a4b5c6db0d11259e51888671429258e1c2877692c3136401f844092bf132438d895b80e217722ecc029004e0a8a2eac5d900e617524abc06f00d617724aac7330e6e1a5a4a9c16d01bd25460b680e28097020c025494f929e276416689b4929f0b7c16589b8929b20fc2bb88c69297016c0964949807600e431848fd833a23f24a3c9b705ee27da49fc2a30542094c0dd49258cca1d82490c37305960f0a488c6710ec1241634b824d0d3d24060bf82df079523f612481b891f70dcc16581c905562efc1e148f5859607240fd802d0a3e2eba473c63d16d9006649b801891c3248447a48db923a239a46cc91511c1234648688da919324fc46c48c79252234245bc93b1191224e4a188c6910f24cc45b48839232224a43ec909110d21ee480888290ef24c443e485f925a21ea427c90510ed2136488885e907f24944274837871e2eaa03bc8fd1099013647d883e806b009401a401b803620da025c025009901260128048808b0094025402d80f600b2020c07b0081010e03d8044805b00b40214041805a0102022c02d008900460088076801f003c03b400d801a01da00cc96f003123d64af801891cf256c00c48e192aa006246dc951003123664bb801891a3258c00c48c992e60062463c97b003122de4b680189127255c00c4887929e0062441c94b003121f64b5801890f7259c00c4877929a006242fc9530031213e4b08018909b252400c483f928e0062036c06d003101ae0358018807700ec00c40398072006201ac035003120de47a801880df01bc00c4037806e0062027c83f009d001641f800480c7221c03147d9916e1f623dec8b70f791ee646487b8901f232440747f391921fca3e8c8c90fa120ce46d885e8fdf236c3f7481191b220423eec8d10fb90f8647083e0833323840cc409191c20242406c8e110f9201e4708832900b239c43d415d909a05723ffc84d106d1fb642687fe8fd7224c44147e7912621da3a8c8c70ea10f8642783e0833320340cc415d900e05723f2c80502b902463f580908fbb1fb404840638fce018a3ecc7e500c5013e3ee804e8faf1f5c02747bd8fb2013a002c7bd00091ee63dc8004871b1b8c1c64bbb85962eea598c02f16612c260188b08968700ec63344db8616326a177c2ef18ad069601d8b42819b00bc066418180fa06020c1c07d0305008601081a4819700bc06541d18062074220cc03308311076019841c883700cc20d40a78102136a021c01d0085010600e8040808b0074022401f803e029a5f7c67117dd334e17e80ec98ff0be463f4bfd8a862ff248fc02b123d245e015891689d30224274442d807610b2214c03b085110ae01d842a87ff00ac1ff404d806a0132273c08909cd139604484e48163009c05840b3804e02ca146c08705190a4604382908527021c1494191810a0642024c0350091064e0428192809700d40254b3b80762cea06ec03701b9037e01b80de81c300dc07041ed807207b20f4c03903d1038e01b80e287fb00ac1fe428f810e0a3a0dec0290379063e042818e83df00e40f741eb807207aa200c02b080106ee01481ba837300a40dc4c49892e31221b1c02b06c533463398760999f069c0d88232999b1af43054ccb82fe0b641e24cc9829e167c663c05d06dd33164728774998711f434b4cc188fa1c1c34b4cbf975e2702460c3e30c5d22ae46088aa997b2da45d34cbb9112179a453c8e1114d32e63d0879b19562a1a65bc3fb0c2132d635e8697092e1822659c16906591ae635b86b900bd32c6113832a8fbf1f7c0314caf849a08ca656c4970c1d32ae39e8a8884cb099413182aa9953067419547db809e221c3ed4ca78b6a140a652c57714f5320626c8c03171522fe13d8212903f22fc460888e8f6b1ed400247b799020be44ff83070e862a1a144c289009e1edc40f4c93845a0caa647c6a3150532066478a7f19263202651c4cd08061192650c19f0655324e63f89ff0f2e324a64fc4030c51327647287289937011c2a58108993303044e04c9796b22eba64ac6e31501324e3a48a889923152c3b04c8f8e7e1d145438797151132360e6861a8f7f2e9c541438d8dca1b9c03187bf0719322e376877299131d0c4ff4c8199022a1a439c8d110e61412600c7271133300444c4c878cf62fba642c7a314f9320e33d876099031cfc3a18a7f13fe31fe0da80ec98fb237c45d4c7b87f6182263cc3330656) (ReplayFast.packedGroup 6 0x1ca248cc0091b9a24ec6e386730ce224640058007109e18cc48e8863126621dc36d8795125213643cb8915050e1cb4013c009000e002c6e6893b004e21f416b8dc719360dc448e8863126621dc36d84f7117223145b487c91b0a21341d187751285380613981ea9b8f00ac0148d18993700ac014860d123a218c499800b000e002443b8c9b1b9a24ec3398671109e245448c863309ee371c14381bf0db61e543c28929128613645c288990e592476004800700162472013c4f7004e00a417682a29b8f1d6c15d4dc391be210a6dfc2e90545243617482ba92130d5415244f79b8e242464d8915121a009c0058009000e00a427b8373109a0a941aa891d9b7e232227bc91d09ed24c628c8bae923b371c48482c30bb113de6e3890919362454013800b0012001c01484f7105221146e144f78016002400384f71b9a22da327c74111b513de700890d055606fc1568dc71212326c48a802700160024003802905460c04181884f10f60724060893111c22d2c48c864f123a13dc3ca8dac89ef00fc29788491122211442c87f900160024003892902fe03dc3a388c90f26006426c8d2309ee17b2700cdc71212326c48a80270016002400380291b87373449d8dc305460a944948303066a350c43d4dc39b8e242464d8915004e002c004800700520a8c1528301066a213c1e182871b8537fe475886e9bfb0a1c6fdc4d90e5937e61d2832a9aeb35d40204df784da1a626fac277076937ce11683a5066537c611983309bdf05cc0814935858a0dcc49a4ded8dba1dd26f5c6670ec137a658988889bcf18cc306438b8716379605e82ac9bb3169c3bb855906e2043419648398f7a20e264dcc9b1bca001c004800b119237640058009000e373e6e788b69bcb001c004800b19361e5c4644c9b801600240038c9b1baf1d2443e4c9b801600240038dd71935378e41782ae9bc303242824ddf96260aba6eec40f18d5375e01380291bad376e39f88b69bb3009c014835f0549375e17e82a2826f0f2409b83c29bab1a845d045bd8db21dea205c5bd0815374e3a488c89ba3168c5f24dcf8e8621f26e6c7411239372e11686989b9318a402bc62f0e0207a2012c057004a00a4107821304ce0a3a6e3c74f123937166118b889b871e7c49b4dc18eb217ea6dfc747123936f614389209b77103c5fc4db98a32305a6dbcbdb180e2f9a6dac74d10f936ce3c288c89b6318ac3188daf8cca10a26d6c747119135ce6b983c49b57058c0c74da98b5a259a6d3c6bf0d7a017a6d2c507186218722e4c5c908810ef60e480c1081e191c01f8c6b10ea21e45ca87ed105e07ec07a83bd056135b62078523007e31ac6b6844089730fac25c842c9b47105420b8b069b430d941b3805e9b3f0dc419644e389c611926cec3e30859366e196824b0665366619e88fa843f09840cb821e995f0cb4198826f195d365e0da860a9b2b0a1c329872c9b270bb45a682bb01260e8406f4d919336003c00688c69b1f0bb415d4d8d91321ca2076c2fb01d9306633a804708c526363018605095102060078011006d01ee040807b08862632205c6e9081630626c5c7a3149936263b98ba70dc62b1a6c3c08100fe1cb21c3c3870dd61dd25c9c6cb1725218e35d80290056183a053c0a7009e218a16ec2dd05ae29726c2c3371a19360e33087609a8f0b7c6a343dd8a6a0f726c0c2830e5d35fe16f817f079135f61c288e68d5b1ab43944d7b8386186a6afc6bb0cba357c34c4d7986f2350a6bbc40f087535d63e887d69ae71f2444a4d719ada10ea3ecc1a31a65101e203850283071f640c14d6f8a96244261ac60b0c1e19c41fe48178de6103461a881699ab020466a4d6d9046215a6b5c107021205140c74d698cca2f42492c54b12492fee06a854317f5359e1bc8cf1866e33c26b2c3790eed358e35986089ac323f434e4d5f91fa182a405c579101535761bc8d5b866e332a6acc51b1aaf13645f281390bd5135626a86a70e4d202e0888558830306043ecc7d9101512362f5848d0bcd35560f082ba9aa718a45494d51900e210a1eec03f08820f742214d4f8cba2f426a6c6bb0edd346e68d8b049a971aec3074d4983e6187a1c4c389070e2c126a3c3791a8b0cf46a1c17f078935064c1800d0022003c43e4ca58b0232920a4c149021534fe007884e9013206421d4585801e22da269c58509a502360468504899f20245828181099e17aa69ec08f0a0934ee2de87c5102d34e650686e3141134de50586dd141934d62d685049783339c2138b448fe72f043ba4265833e08c2131ca6106e628ba12fc25f04c607da066c2ad04ca1fcc0664d3387de183a698c98512fa2ff44ca4d2f8dc6295a696cabf0dba2af2695c53f08cd34a60bc83c49a4f004400680389a4b1afc3074d23807e110a690c6590c15221635584d70e4d162602788850b11347e0e48be29a3b197430647ff8ffe23c268dc5830afe2c7268cc65b0c19345e52a865b14ad107626c85350bc90f761ee841c9a2b136436e8726886726844b487e0886310cc21885e49a27071c0e18b069a2315d4269c4d30bc9343e306860904aa06e2686c2870785342e06a82bc9a130a1c4804d0783922e12682cad109b229ba681c65b0cd633bc26c8ac89a0322442f24cff924e0c6267ec6e3179e2f9a67dccfb14fa14545344cfb8a26146c5314cf996b2))) (q (q (ReplayFast.packedGroup 6 0x2d405981010ebe040a0abce491336146c20784d910ae110445c8dbb134a1a6436c8d490e5901e62078e491336136428d894500f223e42d686e30912222445c88571aae17ac3968727088210ec13f82870506124401f81f3163a187c267889f02ae23b43bd4bd38b462eee72c883e931316b45d3498396c6267c35d8c3887e70e8c15d43d58a362f6a122cb591769028605089a7048a0f544c143d981aa0bac15f43d596c6267c0e183f2848b02844d38b63133e19ac73c41c396c6267c3628c38814318cc5b1899f181626ac339865b13260284422888d117a23ac61f89a312fe2d8c4cf8067048a26140e182ed17fa3a0c0d781eb1c5e0aec5e9837105420cd41ea8d0d13150916724899b1326149c26c83d912fa3a141688e491336251403c88f9050e05fc620872d164617b412286e50dce346a1eccb63133e0f644c58c410d420fce30781af00ed0f66181879113661b8c3ba8b0b06e20f644c440a1981626ac4c98b63133e196c339897f1d0202840e182cb13161e5c61b41c3858625fc5b1899f09fe019c4c28d3117fa0b7c741898b035e07ac7178bd307aa0a82050c633181626ac5b1899f0ce6196c27f8e8110b220a406787f91c92266c4c98527134625fc26c8bbb130a34c41768bfd007e348c1f983f11d06068c0d781fd03f238bc14181c3016a02840794e8398b239140098e2e97772d8c4cf867312fe3a0c4be803f17763a164c5879718713a0e5b1899f0ce625fc32d89a30392021404183030a86042405a82ae9d0330fc4c94e7f8e9e350268ac6551a2939f619e8dbc810f2d8c4cf8673010e020c5804e7b85fe0a8a73cc74313552c060da8b009cef06d473ac2f9053d38461bf8e109bc7378c4514e73833a06ea41cc3550edd0d1641c83449ce31b440204e6f9c92266c29489929cdb075c15d4e6b85c21d5a233c67b08cd390e03483eb085901de27784ed00ed161e72189928513161c1444e6997be1dea122c241048a0f2a249c493091e17b2733c7cf005939960de81a09cc7169c3b94d358a2634d2730c19b0375397e165863b0392186c72ec8a3105e2eb272dc87311d5331636e8cc518e9396627984f100ed395e2d388669cab1dc43a987ac80070dfc43c83430f92223447580029bff0d0c6ff4e538b6a2f6a724ce491325394617b87609b430a046d04e4f816a2e5a726c3b5033e0cca2dfc0bf0b7e14123f4c03f05be1fa2724ce49186d392e27780b1054939263ca8c2695ff197c57f4e4786fe2ca2722c2a301263162721c573107d1c7e350871f0ede0cd41e142038582080c15e4e4182560cc271fc52119e938f60bf8c0c9c3f18fc70f4e3b8e92350271cc10b0212024c0714e3788ca367423343d9810e02141ec4e3586aa0caa719c6a30d1138c650a8a491a0e2902717c2bf1c020af2716c14d123e00540584d5186e624846a883189c4f08bc34e414b85460a7c0a58e269c570a7c1a8c35106a6017a714c2a3053e182c306814b094a389e12b805e9c4b0c0418180489c471fac4774e2196ca1ca270fc52319e9387627984f111a1386e353846b0d1138660ee862a9c2f2614007800d0022234270ac62b0c52107c0f2803a9c27026c4a9487b92fa003c008800d10f5384616282aa9c1f135c2bf892c9c1b05f42c185e69c170aec15f816b01bd12e623384b908c538264eb8a0913ee28344fd88fb13f1381e22b891e9c0b0a8c04b8c589b430a143f04007800e3682040c00701012e4e0038b929b4f001c6d34d27800e349a63cc00718f101b6003806c92af001c4ab4c57800e315a035c00700d500de003803680df001c0374039800e00e201dc00700752526003894882b7001c0ad4c65800e319235cc0070d7131660038c5886c3001c1b04903800e240a5a3c007168d2c960038b2480bf001c02f4b1f800e2c7a587c007161d2c860038b209c07053c0a1832e9bef1b6c67a4ddb8b6a1dca6e9c49709013736128828e9b8f05040964cff900e203467f4dc5849208c26dac64f116d36160a680b09287050c097464d8c9a22dc35d893a8c9b1e1432646b585420a9418081ba8c9b001c01b8039169a234403b8b0f06ce1ad400c86c10d861aec350806b00da00d44498943076a2364147837f0c9a0a8414f813f03762e941088795109a18cc333867b118e21dc44186e309b231b2326c0070032217c01d803500de0c0c180887b109e0a1c32684010f2a1d7446384e708be35fc4418dc5108d326e2d68513182d250e49d8797116d24ee39f885e926f0f445d2492d8b5a179212fc1c704be186a2ecc0c101e116de3ca8dd28afb059406f44f78b6a2e9a0aec5a30a050096582857d1639002605f8008801704541bb815c801316dc2824007800e002c0048025125a36d4003800b00121764012892d09ee0bb46ed4929925207aa499c2310d3124a613a8df6804702d4011491d8b6a141248cc0b506e20af22ecc025125a0024003800b0bb236d248ac5b50eed218e2d1850484d31d14464402b881e3692014c70b0ba21e0a013c269051d009601580291b9a24ec48e8025126e1b1462840258016001c0048dcd1276371c43b891d10c624cc01580290e3a1b6c48c86110d4224a43cb8915004a009c4274929805200ac48c86110d42247443189330016001c0048dcd1276371c43b86db09ee0bd4178884f122a009e3208287004e) (ReplayFast.packedGroup 6 0x24045474e9983560d941524e97833e08d403a8c711d2b18c4315865d08513a4e0f281d70d013a461988e8f82ce04ba746c5a1098a1dcc31886ed15250d361a6834b00bd3a2e32e80769d131dbc743c35906ae017a590cb410d322c8412b849b0dad3a1616581c117593a0639f8a069cf30c9c61c4e25956a15cc5534003800638920a5c003029538ae0018e2a9c53000c71440078006001a040c00301012e4e0018b929b4f000c6d34c79800631e262bc00318ad003e001800e801b000c00640118006004262fc00318bd056e001815a98cb000c63246b980061ae21b0c00306c1240e0018902834b000c0d24b4780062d1a024c0030091011600180449677000c59d405f8006017a58fc003163d2c3e0018b0e9643000c5904e6f86620cac4a1c167128539a6554891515c539660018055001a0044007803b0c5939262d18bda821f1f5c08787e29c8f09541524585800600442c24c4d800617442e98c4c9c87000c0da8d970c1a12940a54e3f95ba0dfc52d4e1f944207245574dc586fe0ab2634c6e30c7e31a206ec4ef01b90d4600183509b53000c332846108ba152c0244da380062c3c34c4d7180060d641ab832300be240c23d856e9a7f000c0088d3e9aaf000c00386c518f5261600182bf0c5e26143154d498e8228aa698c3a5065609c43c14cb382de32ca693c37f070a297c6698a469a2709d40f44c458e962a2261fc77b187b2f7c30d4c3b8dc639a45ee484d86fe1dea3f8c69d0d2e09c411847ef8006003c00680111099032e1b982cf1825007e065801f0fde1fc261cc26f046130de3a389fe986322843f3851b0b5a2f6a613c5ad18352d560e486470c3914262078523038630c428443e9897e0fa424046698cd22d52610c0d90581302e0d48c7097fb1c443c14b6382ca2d8a5f9c6590c552f4e32e862a979704941984bc7842a1a2a5e0c5130b4617925ddc2c516cd2eae16282d713b12d9602c859e96c7026409649b3859a0dcc6a246398c7218d453849af8006003404049ab9502269e3a78a088c77186431d863513dd26966528a7d0af62a7a226c44b089a12a24d1c4b7092a139a4cfc17309b5266e0ed82ba932b063c0c88145008e041a4c9c2f50666067c0f543f58a2618d420783f509b235c45ed40a5858a144c06080a502fe2ca441280f0931f000c0078011001a23224c5c78f156d26160b58b3a9307011c108497f84ea01560018054877b148c1de497d877236a2467c2cd1c8d1c5632d88ce8afb14dc2be4713800604fc02f459d8e2601d438a45998b32016c2ce43bd85960ef248cc0331b4500c60188d128c87190c71f48f78db6387a0c0c07d0301233e6a78bc0886724bc219457d85c6233a004c519001100161ef800484cb13245d541c38c7e36ea0abc7050c6102261368264810f06746e240838006003c006801110ed01e6001800f001a004446c407791ee019a034c0990af9019e001800d0022003c4a4406580062f2a02ac00f1a4d014e5448ae31a6a2a6a028c2f71add000e034806700ca000c61e8d408007309c742808712fe000c4c1815705962612001cc271d0a260c48c88eb177a262c5b1899f00f2263c029805100aa302c4d5800317de0c0c03b81af0c16070c7254003981626ac4be898302ae01e44c7891911d62ef44c58089010626547218c3b08ca26bc2a5800292fb260c0ab8b63133e01e44c78bf3132a268c61d8d6f135e000e001897c931701e44c78b63133e18cc3388757135524664c98bc712322d8c4cf8079131e264c4c58995134635bc4cd897c93472654181897d1326266e61b8003932626144c18e4913361e4c4d38c45018205fc2d680031a69262e48c89851c92266c033806500d230e42758785107e395c4d9498380f2263c5b1899f1c92266c73789ab1326144c295899512fa0c0c5f7491980f2263c5b1899f1232144473789ab05da244248ccc2702af2d8c4cf8079131e39244cd808705da264c4bf8bef1ade26544be817f128a055c446889506861f243a389af0f261e144d389b3050e34d448c8d7e8387070c4c1876b0da9251600981af18b1055e724899b00ce019403481570bce15cc5dd41f98b4e179a011c7f9019e03d401181f891f307a431745878a36133e207843b0912215a03cc07900aa10bc248c3e707f90a0e2d385770bc902865b2875680f32d8c4cf80790c1a02844ca8077035e3a0213fc543107907ce01f82df03f90286217807909fe02844d18b63133e309c02980550c12070c4c186d500d207cc1f5842883e72d8c4cf806700d2308467340a180f22d8c4cf8e491336182435081c31306269c4d2808589b218fc36d8c011b7501e65b1899f1c92266c31980a1132a146c60589ab0cd619cc32d89a712fe268c2078079010a183c0d781570a06055c724899b00ce01940348343111a2f9472c858682af39244cd806700ca01a45e940859c92266c4d384d900a601543508983134a1b546dd879717aa262c45e8c4080f3302c4d58633014226545b1899f0cd6269c339897f0cb6268c03c89b300a60154042860f13061e1436a40858c662d8c4cf866b134e19cc32d89a3081e180c47e8085169236ec4d286990db21862042ce491336146c5b1899f0cb6268c20786330cd6269c339897f0c06014c0dc801311fa1364042808300a2215c220803f12fa055c45087e70a0e)) (q (ReplayFast.packedGroup 6 0x1b643858235034206fc0f682b905660e6c0848ed115be2b6c55b89f314be274c16d8ec49da32b9c78e8ef911a6227c30d89aa96d701ec03a8073002e004c200836300b604b433183b316d62e463cb8f2496d701ec03a807306c6004c00b840100b604b433183b31e4219e61e7876e8cc717442b740ed957a2a4455d8b9114d501ee03d801701da19dc33583fe81db01ec00b83710c6603b433686050cde19641fe84971c4e198c33c85a10b96170c5738ed110721e6c3b78321034206fc3d48b6b1e723be47528ad29df30b6c3ab4ed18f523ce478f8adf14ea2a6c3218ad48f532b84381c741151519e603d80ed0cda13ac3998efc8cc719b42e8870309d63bf2076c07b002e18cc200836307fe016c02e8e270cc619e479d8ef90b8615ac07681bd033a20e419883490f5103b60098ed10ede03b47994ed18b420c840d081bf1da22b945698ea515953be600b807b06c61ccc77c4f3b8ba21c0c77c4ed19da22b82799cf0f1e653ce65758aca9e6f1d0c50940ed80ea01cc14f82a5016203b417583b49d430c047504f3194ea3cc456d4f3586020a7a799cac30e9a2842789c1c9187d3c265718a9b0b5a2ada77dcf131521311655785ad15250c9e56e8a970b5a2aca03dcf091df6005c009837107de18cc62286710c0a196c33983fd064e012c02d805d092e16842e585c31c4e01ec3cb88390ede36ac05983210eb21d6c08581a11e1a06fc677875f12a21b8c3bd88eb17aa2e1430f8a6f1e5b103c54a49519e5a2a723afcacf14ae2abc54989eb158e272c4c4838f99ee3a8a03dc5a10ce219cc025865b00ea004c319838f12a214443af8cef00f629d4798cae315362b5455b8acd1e0b30c40e14cef9e562a5a03dc6710ce6012c32d87530956004c1b886331e1633bc0d08321053e02cc7958b6d0eee23ac47688ef10b20d0c5ea8c23112201ec2828503016a000415f81011e0a05cc06480c71e62103c20a8b09170a29ba798c65b155e340c2f54f2b95ba2b245688f2f0dda30ca677c65b0ce20dc431981bf11ee2db43bb88eb11de0d0c448850319de103c7528a6e99df196c5578a8119de16045f24b6d957229dc5458acf0b0236da47bcadd15923a94568438f802602c479582a5071e29d456d8a9b15aa2b3447b89d2871f3c341b88f0b1e5a1ddc47588ed11e20d0c61187c90a0a140c7978f31071e3c1406089c716da2732798c9ab081e29a452589df1d4626fa797cac9081e29c2796ca7715ba2b5c56788f713a93cae19081a103da0e3c1598e8306dd31167848efb002e0dc4319840106c60ffc02e849d1c4e1124332867b1e3216847878c4510721dbc0de8321034206fc7948f2b1e5a2af47528aba9e5b30ec4d54f2b95922b443768c3e9e532b143a68a129e4b3c3c622cc451585254603a80731e4a0ed44a88cd3061202cc0834f2795722a2c2898a9c9e4b0e3c3d54f099df63c242e18f151e413c8e3a4874f15113c267848f219e023c7e39e8f1d8e8e2a1a78dca850e822b6278cce270b3a132a193c4eb0c0a3bec00b83fd1dfa125c713856f0b3a0c9c31181a09e2f2a642d68ab49e2b1dbc1a787ac9e2716b45564f11853e0a9417f80b09e0729fc39f8a869df701d400b83a30ba23c247818efb0ce2181432d867303da06841fe8327092e15ba787c7450e8e29fa786cf0d1e1e270428f8a7c9e1f144c28c89c69e1b2a3c53c852b13853c2e3a38a789e130c8c2398e88864715bc191876e9e073c0c77d4f078e8227fa782ca191452289c5128c5b14413c0e30285d1072a0e8c03a877f0f5e13ac77e845708aa197433a83fb0bf607b40d083210446017c0a282a51dff3bfc3a48f0195be1d045444eff94221cf45074efd8c0a005c1fe8497093a15bc2658327085618940d04e819d02283a77dc5d1002e1dfc1b18ef988020ffc24e844909953bde1ac805e9deb171c0b085fa88a7114c779c49d07f93bc658482aa9ddf1d1442f4c5780be11ec62b46b98d321adc35c8bcb86a22f2a1b6c05b00ba0db2776c10b19a2012a775c8a711353ba60e386f10c353b3e0078ece9dcf017c1ad835c8a3b168c28e85029dcb1c143c14ee383b23b4a770c6290c62197c0f44edf8cbe06a45a240a18ca20b8414380a09aeb05f40bf8d74814314cc0508b889dbb197c3154b1782222c5a686c2e11a193b6e06883109db3109c01d4ed78a6214b44df4ed592fe18ba769c65f0c5d3b4639f8ac49d9f00340088892872f0e6403282e7072e26bc15f4ecd89de13b44494ecb88fe1fc25e3cbc706553b261748c7682eb05d43f04ec78022003400788e0971b0ba45c64ec58a6e194c75b8ea2849f0844107824f051d3b0e174899a9d83016c0a284e50bf52d76172803f16b93afe0d782a29d7b079c1d482ba9d77012c2a681069d73012c0844eb797721d5a2fcc04b020e04042fc854c9d6b2b3c4fa8a13183e2b125e7c3a30f0517a65e785e88c871bb4321435d815e0a821adc35d06b6017a759c69f120a0222758c4f109e621da757c2f705ea0122658c35719613ab6174814a85ab0b544de82cf13710b5617182d5142d3aae70581d700713aa60d0829f0497092c11a4ea783521832752c6ed0f862e12751c2871afd3a860d3829e9d3f35e467b8e5699d718ac675862e9d3b012422f422b8456003a74dc37106e6287415d82e905d6278c4e182870f12) (q (ReplayFast.packedGroup 6 0x115c224867507f619c433684f311b600dc42788b70032143c4708f750a2e353479e8335000e236477c8bb9977234326c6c4f300d50c8e7c7832307f919e65b48962864701743f8413d80f624ec7b7813d1e9636343b7835706b20d3c02f849707f60fe42798323007200dc2d08781076a0afc3ad86789b1b01ec49d8605027a3d2c7b786331f3219ac32d867309e6363470083b51f3b334c61b4f9b95de38ee5ef8b529c0338042788f5b119200dc5a68e3a9b1b13cc1d183951eb601e470b8011131e020c69f888700322bbc14386db0d4a36327ccc07b1ee13e5e008800d1b6919e627584f3116e01bc33c86591f2119e644988e1110e220c3218876827b04f433c8f8a852f2b4c5398acb13e22a644e886ed081e00fc14b4f9595aa28b45668d0713e50c461888ae29c6328fc71889da9f27145c46d4f918e32019a7c2cf85151534de69b8a129f1f125c1f283fc9f1b3cec173849705463b442b74f8b80f63dda7c4cab3155e2ac45108aef13cd3e1e1ad82a4827b3dbc03d813d1e960eca7c2ca770a2a2a727c1ca8b14c62a1453c8a811f03103c6344f7f95ae29dc56e8a9d1bee2b3a655c74119553df672282be9ef72b845698a7315322b2c5a9840f17be2e3a7bccad70d4a2b7209ec781027914265418a791436298c54089c10a122a127bbc4f109e63dd6464874711b53dce5278a4b14ae070c52d4f7189e213cc6da4f6f80e631247a04f6d866e0c6a15ac103056a042a61bcc3715121d3c5084c378e9230da188c747151504f603d813d09e213cc7a5806b0759050603a83ac827b24ec302807b075613c42798039006a00dc7b582bf0ade3b44096805b028204f41fe8c35054a115c33a810306213dae62483e500dd3da62248f6685730ae46b24f6787c610a204cc09901bd3d8e56a86ed15993d6617f82a0927701ec1b1894b1e4a0c8c3c0893b0f2a3d8a49dc94b06c63c947ac807b1ece24ec1a7876e92770c8c3c08f410f5a170c49d4f6792960d8c79283230f0201ec3cc8f6389e23d8a7b2c6ed19e93d8e27584f312ad3d8600680189ebf149c5474f5d806e38ba49dc011001a24ec2c24aef83922c6a324c64914560b1452e46498c922bba7a4ca4d059e286a4a5c3631e8201ec7ac8f2512960ecc3cb8f5692970d8c7a08f5b12963d227adc4f109e601ba4a5c011001a252c2004f5980f63d2a7abcf031eab1d2c3a08ac09da302547684f4b89e213cc0364f4380b601741b54e0994ea2b545668a9b15b6274c5168509818214226a3c749141d0ae667b8d4680f701ec00b82b91c1218147328f3f001e04a40b7856f189211ec11783fd0d321974336871a9e7f09cc77ac229034139961d283a7001d382615c807b002e10041b183ff00ba38240b7800f00ca08a477a867b1e4a20e47324ef59e4a20e4740cc4f1d0138261918f24873b27a455d8abd14462d4c1cccbdf1a0d0b265418a1b149a29fc5428a8113c21b7472f42b980f63d0c22a844908ae18cc7a586050cba19d41fd86710cda3cfc6248f4d001e3bd40b78f4d001e05ac1b8850f15ce0e741cc83af1e7a1ea43d788eb177a382415c82c90ead38261ad829f05861d5c15cc2b9150d0e661cc87ac8f5f1ddc3ba83270dc631121cecf4d001e3bf41ce87af0ede001c19a8e090e863d4e3a78a869ea31d3c51a4f4d84ee09bc34c4f4b80f63d0c224801708020d8c7a0805b1e7e004c007812d04ee15bc7a584eb18ce17747a68f4f8f2a3c927a6cf250ede1e643ce867d034e31827a5c013025a3d263c0856e9e8f1f247514f4593b23a8c4dc4f43802e0ffc1fe8605092e3cfe79f8f4182de059c2b74f3f801e019413781a09dfb0eac1d4800e9da304fc0964b6b941228045028a13141a27f4618824a95db2bb45398a990a362ad216dc1c31132316a125ca091402282c0e189fc80f701ec03a8073002e18cc5b5860505b611cc23e8c3507fa115c22d865d0cea19b41258f3f0765092e275824b16db1e2479047a593d628fc52b8cf114110ae63a38ade8497004c1b88ae71e421dbc003878b075a092c0d081bf05720acc08387a5150a2a1c5b68ef8820f041c084814501651e963d28b6d1df2387e3a78a0e96db234c46b889f0f922db458d8a59141627b46788a4096db2abc51f8a571412356c4e547a58e9e28321b6ce1f13cd0b6e5b5860500f601d4039801700260b6c1db83b31dfa1e9461a82f100b60174096856f0b42172c2e184c90d2e08d40d081bf05721e5c02d86710ce6012c33580130c663cc447b836d053e02cc76881070a222db2768cf0d16d90db6798836d0a2223dc5b6cb6d0e8e315e5418ea515012db65b68a9c8f4b01ec5b5807300ea0b6c1db83b30c0a315c3d284c90d2e3b441fd8f3f9e423cf61b0876e9e770d6c78ec2e7053d3b4600b83fd1d263b423d2c073002e004c2b7812d00b6050409e83fd08ae11542fd876f0f493bf63028075002e330432e81e507fa3b460d0805d0469315e039807b00ea0b6c5b58605002e004c1b886330cda19641fe805b00ba04b42b785a10b96170c2648ae718ae1ea411a8777034223ac0df83431e723a945378bdb15290f363a08a8286db0db41e6810912890b6e5b5860500f601d4039801700260dc431985d10cc604b4275805b00b204fc0a0813d0ede30d41fe82a508ae116c22484550cba19d433685fb0996) (ReplayFast.packedGroup 6 0x1b640af85110e063f543a08f490ead3f5646588d716d21f2463989db148628c450a837f1a193f367ab80291e421dbc6848fcd0cde15a27e9cd6515ee1dca7e6c76f1a121a047c789549f9727e46b289fa9f3730744fd4f959f2a2f7c7cd4f6f955e28ec7b78a529f77342c74146438b5a190a74dc7771be21bb474d4d7d8d4a1ca24b6c96d1afa29027d4cc2d11d50e565228fa90729098e1318a489db7291476d8f7a9e5b291c51d858114693b6e1bc8a5c9d3728fc1bc8a569bbb05b46ee4e979e2e2b826fbcb8b147537760b2856e9afb2e9c5214d4385a635f2093ccc11f1e0c8c7e0869d18de049c0b6856e9a5f16b451b4af79a5e296a3f7c2e9053d15a67c783fd06461a5c34e822100b6004c09680730e3508265638a6f1a0a3cb421d40299eae3c843c487870ede1e2c03d863309d613cc57382090052371c16a85a10ba21df47b482f31a120ff43408c611f5e15a45698a7315962a646fb8ad88ad32bdc46588230e823f22280ca93175e272a18bc2c100aa3f2c01c42d58f063eec2b74029866a3d5c3c5860500f600a47e0865d0cea0fec00382d50d2e15a43c142d589e63f144bf800f0fde020c03c8d3f00323b6c7e642099eae3c843c484eb15ce13cc3b783350f0e1e2c302807b07de18cc03885d31d2e01ac6e68ee51fa60ff43408f8f18c21a742b78215033e04340938209148a29cc55a8acb15322b6452e8a2b09b2103c1b9843b062e20c442b420995ee233446988cb11ae201c40c88230f923f5416a82ff04121d0401e8a630a022a1216ac2d51bba28dc54b8a4f13863a6c6a14ddd9bba29c44e78a291e5e31aa6eecd770e82298c5408ddd13813f5651d8a5314420dcc18b4fd38ede34261fd80071e0d090639682410e4d14964e089e11a12293228bc51715322a1c28c89d08a2f145c53c852513812d5e5768a73156a2b2c54c8b5715b13a5e2e9807100e6181427584f30f0601ac38b865d0c460ff40d0805d1d2d35de50c8a21143a13646bb4fd1913e2d527e7ca1917b628926bbca191aee28927e6c8fb1c393f2e0f082c09f932a0453c8a7d07aa298a7e3cab116362aba7e2cc711e953f0e0568f869333265c4cc4fc19f1e0c8c110800e9f7f3d444fc422b8456286a7decc4f13fd3ebe1748fb485e7019c63389488127024c01b422b86e62932096c12d045613242b742218d2e09c434e41db8e1a08820afc56f0bf6057c09640999f5e076c15d82c105e602627ddc4c318913ee6518837f14291ffe3ff8318844b089434e412782ca049c160819f00d53b6e16082bb1db600da768ced105493ede54d8acd17b629d2709c2c105760bac7094fb5857a0aec01b81e1135d3ece1c28a1a9f6310542814faf801a020402a82c09f5b2ad44e8852b150d3ea61c28a2a9f4b291c1c28a2c9f37291c5668ad5145a1bb45854f93947a0de452a4f71948e0de452f4f6f8dda30726f8ca4106f2296203dc4f100f5193e2af877517be193a2afc55f0dc61b74563464f8eea23b4611872d159229c43908a968abf2b243768ad0827b170c265407b80f6128c09e855f0c0a30d22afc91700f504f6278813c88ab0e7c6f844498b1a1eb215ac2270d3904f603d813d0946245c48f86050892115432e866d056a193c2af4e079e9a089c3d3c6990d3a11f438d464f8b1a30dc2c68e2b07a21e9a2afc4f30aca158c2af864f1e9a389c34b806f0e35193e2ce8f210996240c1ab83310f5a09bc11183930c9d0e565708ad313e22b2c56c8f9b14550ad603d8917123e19b433a865d08aa112422d86051c0e04f431984eb072a0ad26a3c2270ac61a721cac5631c4e3dc215ac3a3074a0e5414883a709460ad42e2858f0b1a017c27985631f4a1dfc78084cb1a8e39947638f931edd3e961a882591d8b088c6da42b587460e941ca8291074e0dc4279856501c60ad41868c37020e240c762835704b23e0611188b6856b2b9c25183511eea0cc402f82231ede22da09ec07b094604f430284f1186a0ad2190ca13141a28244fe8f8114010ad67d282b5027a3d34302807b0946158c48f86970d3a1974336871b1eb60c84112805f0b1e3ea27d5c4d9099d3ea67838f3b0f59375e6eb898e9f4b0ad47d2807a9f4f003c327c64f0b093e962b1877f0d2d3e8e20e89c09f432a2c7cfc74f14253e662c7805e856b13c415a4f8b95063e2c5454f97854a0a7c17580b09f172d4c5404f75829a053c152432180e60c82125c24b14190d8656a8a7515362b340e18ada856b04f4302807b094618cc48f8e07186a116c32e86750cda0ad4790858d0f5a0d841e8829f1e0f2fd474cce1f150d2fd63a18f0692771d0451a45178a62145c4e142b5894630d42b883ef09d624ec481858d15ce0ad43c58e99013e3dbc5438ad313e22b2c5158ad909fa2fd45774e9995ce13cc74c8f6f95ee1d044698a83150a2a044f08a1b113e2bba15ac58d0b26240c25183ab0736063c27982b5016602c400382eb053d0ad61b882b51d8a3a6654388b71d32387a762c741150a29f44f089c1149a38061718ec49277128c61a8f20876f0bac151432180ea0eda09ec07b09e2245a03dc13d00f624ec7c58d4d06ae0d64190805f092e1a724a5c351054909a6134885e84cb19dc332871a80f704f44a58f4d00f638040b7826500220c8c338816f1f2d380609e894b00f60dc431984f10646))))) (q (q (q (ReplayFast.packedGroup 6 0x4f216ac2d5066606842b586230f0502060158eff1d120ff424e84eb08563e3c30284f3005200ac04087990f1204b414bc68115f6167409e81d51b9d02062798db509d62b9c014876f069e00ac2798e8907fa016c059849d1f1e181403d83ef0c66389c5ab87870cde1ccc0258b630b4215ac6d583330452067c14b8103016a37740408e8d11963be479c8a7315322b847b28ad29d1b16845b488230a0a2a547468a9c852f2b9c14b4ec59f9e28725b1c04b09d62b9c27980b3085615bc265812916c6063c0718103052f2fd414b8ae096af3e3c0148e2709d61dbc015807b07de18cc78a82d5066606842b581bf0f061b645fa8b569d1300a41fd8e8900563bfa693c22f06650e765118a5506fe0e7248bc1a703b23622015c02900f600ac2518917123e0d44302867106560cb4152812b1d8a1c4a0eac00f03aa3622015c029107200ac7924b63801e07846c445698ad60cca096c1290b8e15ba015c02900f604b427988390c6618142b4866b0cb619cc3388c3519a6016c24e87cd1a4e00ac3d546639ed63da43a3837f149900ae41c84eb187a3f1c7bb82d5034206fc7ef8b97016a198c5668a9b005629d2331cc3d0e8e3c2c540802b14c50b56192822905aa198c5b14fdf83da067c63883330ad61e0a7eec74715013f1e61e84f31c4e1a7446d888310ee006446488c711c20c942c0856f0b4236da693c4f310721e3c57d84eb08561e3c2ce813d19a613cc1888f6b1f8e3da41bf8d270e8e29327e3cb9705da37747da4f6b8622157c7c187750e8e23ac5ea83609ed3286c3a38a2c9deb3d2c1194c5789d618147b48c569b133bd40074c5785e63f147c84b638ba6003a57dce2700de23de34b82210e3515a601488391e4104b624b836306a21814195832d129604ac389822704463daa014c02906d215a448b876f0f2e04b46308400825b15a41b4891700521dbc1b38007092e0d9419a87970f2a1e4c3ad8afb00f618cc1ff867b0cca23dc332867b1fae18cc09682c90e963e4c1ce48f7972e363c05a8b63037e39842b78fbb0b42257c75988f71fb6157c62b8d8911d60d0c5ea861b1f8e34d45494fdb958a3f663a58a8a9fab377406f495b80ea256a72fc6e31cbd15a61b48f24825b088434b87f10d3a13cc132807302590f5e7a1829e86d30f5c01486710ce6196c335860515f601ec1f78633186a247c7c7805b00ba1e5c2b4876f0f2a0cd41b484eb187a3f547eb8fd9146628ec51f8e31186228da7ecc55f18e623ac47887c904122b244f58a571b7a2892104c85917aa3e241048b8f170a3f647978a969fb32f5442c8d771a86072420789e29faf29245678add13ea298447d8a2e9fab2e5c6c780b516c606fc2b785a11efe157c3b988eb06862f54282861b15253f464eb8be913ed3f364eb89fb18aa27da7c6ca49159e2b744fa8a611b3228ba1ebc0290ce2196c335860515f601ec61a891f0ad2016c338891f0c0a3f3461b86711f1e19cc025865b0cd6181431982fd1ebe0a8c27584f301623e343ac82fd07ae38e46ee81089f1b2e5c17780b51f1a1e8c2d083111e6230f46778f0b1cb636227e6c05b1e8630dc7afc4f30f992bee57d87850051350e5378aef13bd2bee57d8f2499f71d2c51a4afb8052181461a84f315f630da61eccfb14ca3d7c53c4afb80b61f343c88f428f9b0a9414f8303016100a63198f570c0a00a4790891f0cba19d433687cd15f62a1c70f8ad915c22b2c37189f1148a163425187ad1e7628ac0e48c3d16152bee783858d09461eb42758f3b15ce24ec3a08a8b15022a144f08d4314351f367ab80291e42247c33686750cba10bc2c68593120618141f786330f1613ac5738afb12e226a45228acb15b227c455a8a8714ba2a643e68a2b1c3e3ebe1b2815e8f9b0a1c0e482cb06e63154415882d10522e5444f87e7108a07ec5918d7f005a12d430d87cd0dce1f7a57dc78b0b26240c2b88afb12763f045fa836502be0a9404f8fae9f8339ac0934faf919a232c5bc8b1309fa2a044f08c5514353d263e48cf09bbf2ad45398ae115da2a6474b8bb516b22f6a684cc551fa220aa62ac1c918a933066ef886482bf13cc7cb41278e822782014cf5700523c843b7815f0cb2049c3d6835f1e0d049e7ab815f0052049c790876f1a1201ec3ce865f0cb20cd430283fd18c233045228ad315c22b644f88a5d0dba0a1c1bc8c1d11e21f246de83c314560b0c15e82a305763a4c0494cc192761c0c3a08a83149a2a144f083790dba343467b8c1c82bf00a40938f571e421dbc684863302be330455a8ae115a629cc1f78633150e149c7a4879b0c853d2656586ed14e618cc56c84d9099e3b6e2758a9899832b843ce864389d63b6a0afc029024e3d5c790876f02be34243198cc10cde1e6c3818741146a298c4f08a7d149a0de417085331f523e2a101ca4f14ae190c525415f8052049c7ab8f210ede342403d87990f3a1a042ce8f8f07fa127463084eb085604f40af8741146a08ac7c1415f85d213cc7d7820301a63aaa093cf571e421dbc684807b1f9a196432f815f13e22b64093835f1d31049e3b7833514ba0a1c5228f8f024e1a7451582151aa1057e7e68f570cbe19640148f210ede342403d863302be33063d6835f17e9057e3b783350f3a057a191c3791a19057e6608f8f07fa0c8c0938fc10d2e016c24e80130b8e) (ReplayFast.packedGroup 6 0x1d0451a8a1b13c22a044c68bdf17d126362af8b0b1a92286a458c9030e7306dc307473394862c2c514468d98e63e9a16ec2031e420b7435086bb17261b2c301855f024a164c1ac87331c562e94657833106e20f4479f82150f5a204400785c30ade11a439c8acb15a62d4c321868c902301cc2e38c4a8e73157c39c88e9114e1a341e647399b3e3c52399cf2105ba2e4c1ac812504061aec2af86a117ea2b2c5698331065a08541b8868b16a6190e45588ec84073c8430086c505ba1ccc101860f036e06bc48187f11a9a11ec00342038e663c843cc86c505ba1e6c336866f0c66190c3a08a8114de2bb410186ed1505080e319866f0cda1e6c58a82a90f321b1438e87630c0217f47fd875709d6183c0db89030ede1ce40038485131a11a410189ed05c22962101cc2711d623a45ea88a70c361a24347823f0436087435888b110220744170820314a5309e6d58c1d1ede16b45274b1593b628c478c8e6a94df38c47fe86ed13da289c52c8a6f184e315458a87569ffb31cc4758bd51e66186a321cf210d8a0b743cd866d0c66190a576c4eb15d93fee4658b69183a36ac7fcca530b5a13ac5274e319c622f7c7d347339e421b1416e879b0cda1804319873317ea190a399c6c50e66183a7fbc0bb12313fd630186bd02953fce05782a68f4f24a47f881e10f4d3fc60cf89289fdb2a6428a8a869e33234c44f8a33147e2904376872109d628da300c60100510a5e3bb8773052e1b8c3124f158abe1dd2125c8eb17aa0d843a4824a9aef35dc57042dd80523c8416e860f1fde1ccc2788e5d120635341ac805f08f613cc57d4e5d84a6381c78c8d4c8e6719bc3998db591fa1a6216ece5d0052183c7f882dd03523fb216ecff115a62b2c79080290c1e3fbc6da859d0c661a0447e82dd1e2a240c12981ad1c82341e27888b685bb27c47f788fd141e16343b7879d06b20d5c1498a5d05ba017c0dc8d0709c2066c51584a908e63fcc79bc3a1073e003a6dacdb51cbb3c8457080290c1e3fbc79b4db59e421e6433686331fe22b2c5698a730dda13ac78b8db51531341e0e48e5d1a0d3fce19982790252003a7f8cf210052183c5fa8fef907206dc4814fed89e23fae27988b69fd3389c11781a108fa1a6413a871a880323f420081b89dcf0bec7734585801a16127f3c4f11b19380e701859e9b971bec6e54c939e9a324a7ccc58b1f313f9623e86f90d2d36d63e1872096cb01745b24c9d9b6a14a464e4fe39eea3e5a7f0c32d066209bc1194fdf8c1e13c40d788b69f8f094c1b7440184a60cba1b4cacb171e2b4a03dca77157237ec56e40298052128c03d84f1080101ee03d84f106d13eae4b982629f4f29045248a3f14622d3c50a4f7393c62a4c5f48a1c80f7181401484a31ee601ec0148f211f47240c2b2c5651b353e1603687169eff29f426c8a629ee713c461a4f6586a21f3279cc06b1f4d3cce4f081c914353ca62ce842b09963b3c00780831b223b1c2af845b11053c6615a85671b3529be537853315613bfe01d80370a1d3be63a78a049da329f47d18a629d372b3c4fa8ad714c228bc5248aef165a3152627ca33147628d46db8a3e8a131d1c2844a07989e27fc3a58a069d1b28cc4ef8a6d143231545254e898e822a12014c4f100513a0626487189c7f3dcc52c4dcf9b8e3b426daca630a6629f25afca1b16be27026d5ce9b0ee536262078515186530963bb8c25174e0a5a6bbca2b06fe2972682ca5510ce288a64ec52d14d1315e44685e6984f0b3c16989dc984b29644338a2696af28343a78a8496233e147bf487d984a1dca076ca9114d62b140768c311559133e5638ad714de2a54558855f08b730c43904325864a1a7222bc55f0ee50d8e513837f14b10b56094833284132e9c36e8c9c810313142648630805736240f1800e805300a401584f304120d8c0408e2710f902061048401005602041ff867b0cee116c22b805b06c62d5c27984eb00f618cc26782d50f2e1d6c3ca8c271bba2c42613c0b3031e042c06f8b11857a2c447944a0b8e9a282a588c2c90e960e723afc75f159d0b5610482d4899f0204104802b0f0a3cca104c08116ae13cc275802900f60fbc319866b0ce619c47c782091c4e1a5c57d88db0072220c01b8eb111c2006442786d90f1e1454160840f118e387426c81c9162108260408605186a127402d84eb16ae19c42158f8f0ce619ac2798029005601ec1f78633184e1e5c3c287590eb61e5461e8c57041229bc5638a9515ae2ac4682855f099d08265b58c3d0166012c6bb81291bba15bc08382bd0b420ef4677875f174e08244754d77987a063c77680df057a0ef42af875f041223ac5a98773052e168478c8d89037e2c6c450885d1aee0dfc3a78a4c8ebf2b24312875e877b2b3c4fa8a77153a28bc53083bd13a9315e2758c3d09e6220c75888e10032221c46386db1f55309e0158c3696c729bc5688c2715612d5e32d866507fd020601580811d0121f643e874d10bd114e036806f00d63e4216ac02b1e65020601582d501010a5e71f8a28810300a404084571f1e13ac2a684530c0a00ac14b8efe8c4b295c1bf8a24852f13ac215812d09e61e643c48296810300ac04082d585aa3bfa1a7cf0b15350b562798db500521dbc32e83fd093a3e3c32c860509e601ec71382d51e2a04b462b85c30ade0c940d086250c46)) (q (ReplayFast.packedGroup 6 0x1e9e339860105da3fd427984f10c1e1e9c0d7893f806e2d32049c093127d371e3d38b4d1b1e05ac7a683b29b330bb477e8b971b1e3ed40cd80d31d05346e3a38a849987003480a4c7d950a278450d8d99149931c62d682b898d731ac06082d11dae21e2291c5150a462702630c19b00712cae390889f11da37da58cc1d70cd63c9245bcfb314691b0e54186ed15150cde4148bd5066d0eb65238a7513e6297c8118a2c866f1c8474642b3867a2ea463e876683af3c841d683371eae18048108ad9021e18cc3c48ab5056619d453984d90d86075a42ec52709b22b2c36d89a912e224e454c8721081e22845ea8c3310ba224445e85af0b56110439684d5048235d41408d1b0bd91b0e5658ad915a61b6c2758ea9153206a4390860f17aa1a8459541d7875a3d5c159810f066e18040eb8e9885670eb44f89021075a2b647ab810f0f16297419b8a4515a6180431984f309e222dc54389a30d861e0c4529039046a1d3c50781af1fbe068436582b3029522965658a2b202e2cb457746c39eae180427883ad09e622dc4d18903150e043c3c59021066e40ac3618dcf1c3d1b0e81586011346240c38b8c710c0606bc3b78c611b8e312a19bcf570c020eb4522902115b22b2c0878f210d761e2c661860f14ba074450783370d861a044f888fd11f62c6434c869d14561c3423d84eb0b0a10b41d5878909e6400445b8e9d0336034c16046c38d76183c81481a91ce63faa112c9030ac61b0c112467d914a22e21d6d0211e4219f47ab8601075a40ac75489a312062fd46e781af1f8a1c5a4d1c6cd035a183a1d6c4eb1e42043c810867d0f123d5c3c586010f062fd439c81d70d020eb45c986030d961dac7c282a50ade312c05789a3097e3a721d6c4f309e21dbc30781af053236347a580371c5e0eb20ebc7390f0613cc278878b03ae06d40a0860f0d961dac7c28c4a8e73240c3b48738a083293481fc74f13f53e163b78b930c063e1281ecac92077296c5148c5513dd2b1e5638a59144e31544f64f85827e0a926dfc1b51b7d3aa627984f11eb63e120ebd03903ae00dc01c8b7c83af0ba40d381d71d5138ce5488a971c662a4c36d8a96a06f29fc81b8a80828301cc0a0503987521e0a81bc6db1c6519f67909021206e19f435d86010c1e07445fa50379e423d5c30086bb0c1e06d45fa50358e9e27da819c8b108f61a5a818c9030ac62412817c9030eda06c43f7502d85d6037a6e7c4f309863d6c2b781af1b9d40ae03980710e2d1a466d386910b1e40aa661c70b198540ae08f856e9d3b154474e502983663492813c415166140960b0816b0211405e80b8acaa047103c6845021821e407e3c38f20a03b3ccc1558a1aa0373d3480cc699010e183a80bcc5514554056007801110bd403e52a8aad1522288c80789c8a02728fc51b8bdb146540465408a790e42298a807c17f0bb140361d28c7900d9402e113869885632c4c15850098296401e15280af061d40161d38e650022003446d500391d620a4467484b90962d4a29bc79d14b914c629b853114f940064d184e7097a1a5a7ffc2271c810e061c08cd49ffb16b44264f6f89d63aaa697cd2f1edd3d667ac876e9ff70d5441c8f599eb202bc5874fa786e238d27cdc4cd0e593aae27884f31d553db611781a09e9305140a382a09e871d1454446b78d6e38c279fc1bb033a352239bc7370edd3c66137832c9def11a42b74ba3974615ba76bc82f056136460088d909d9713cc46d4e73802e3b2a718c47b1c4d35265e5847b0d392f2e5e5805e9a7f0b7c6bc46f38de6105c30c4d2987420e7c2c24c6d86a2204a03fc07d00fe0f225c2c00d1a7d2c56257861895db204c6588ef69163001c3b74813865a0cac092822700bd1ea623d84a88d1b2c741a28d29160911261248e72821f043c7ab43959dae270429c8a6286d32da422b432395922e1456842dd9d5a3d0c3f7410f821e1ea20e8c1d106d1080e30088b0821f3c84300820305ba043c35d84f10c1e0c8c5658ad90dc60e540d48fea872b27c422483951d3111265228ad90d7629742248c1d06f207444788f49141d0c8e3008f21021e1aec307820305ba0c8c5fa839586be0da60db89031a990c8e35d844917ea074612986bb035e001c23d87f0821f0c8c7908395021e2bb474c410f86462b4c16e8a4504062b6456583950552157c3198a5d06f2307447588e911da23c45ea880718461f241b48b85021e283c3468a5d15b23c8430086330d0227c414387290e5a1a842668449066a001c1e183c70b2212a416182df02e611dc30789d10f5a06bc14e8547020a034445b410f935225c449c86331eda0cdc678831913e209840cb82190cea0744539881309aa10340874323872a3c843008bf515da0c8c0da87ef06ce2e4c3074aed85ce0d7c14f860314df06dc4c6c9030edd0c8e1ca8bf51e4218cc4c688eb11e22ef43e483230d96180c275814b05860bac28b87568647080c16e8f2108920cd43a089e1150a28d41918a4c931b0b74101855f0e8228d460e8a4c886f3e6c4fc439584060b743198437148a0e5451583850d1b19d42758f7a886f080c16e8f210c0218cc5fa898d0cea06d453786a10d9610dc17c814a886f157c34688eb17aa1d045408a85146a298c50d8a4d0456186463682cf086e239a537c1b50c1d1126224876e931b080c2af82dd0c66) (q (ReplayFast.packedGroup 6 0x419c83783ad05da3e32837cf25031641b61808e42a0d70724834c82b172a07da833cadb156e2a2454d851314be291c8278a2d20ce2c061b9817f01820b345b9882d10521ff442280f51d460f2401e89f304f62c02833d05113a5419661e8a7d14f229345458a6320c70de441050618d6618243058f8f036e06bc3f84f8d9c8613cc2788f8d1689415e3a390571e4a062c61b84f309e2236c82fc1af168941767c7905b8442021c34e5057831630dc3a3905720b3152c41e5057946a351482ac2ed1d51414e53e8a79149a2a2c4ff89c106f2357467b8bb4a0a30c0c6b7504f85da35bc754504d99aa17b20a0c1410f05412e0b08190a0932dcc4e3504798fa3514822c30b1add35161158a1b149a27041668a7d14f2293450d89c11a8a410e5df8b73859a2dca81bc78f15150b1e16282c7137940a63a28a7e98e329341158c711435404631f8a6a9ff33d0c53f425384a6017a754c4f309e2382c6308c589cbf025409f80b09adb0c2c3b04c71859a3512267ca891516278453c89c118e229320ebcc3d14c6278453c8f7f1382103c0eb4323881e13640ebc03f0b91062e0eb818b0f0a075c0c587950316075c19184eb09131e5c33586730ce218cc2678b5713563e843718d2f146e276c5198a3b1462103c26c8287091222e43964d2f987a193c6128d0394021d3c53c4c259836103c2d68c6906f2294a327ca630e9e27f2267c6710f2e19ac33986010c6638cc72f8d6d1d360cdc31289eb155e295c68182870c9d0cde2af84cf066e23ac6128c731a5d397e35d8ea89c6719cc30082ed09e613c47ae81af128a3afc595c60f015e2e4a4e6ca6314f229f461890108647281c1918973950221ce3a58aba87330e643cb8795187a21cc5358ac51df6306c54848739fb21b8c3518a37165628ca351c6e310e631ca1ccc793203103b61eb80ed1fb21a8c4b98e3286470e6419184eb03ae062c3cb867b0f2a30f44e68a6b158a3e4c5568821152127360c581d70f2a19ec3198fd9139a38ce51b8a35146628ec1fac5ad07e927363ca87970dc61a8c4b9cc1d10e723ac5ea874b20211ea63d488b08d471b8c5258a4f08b6294a1ccc1d703161e4c55f81d703161e4c3a58a848647075c0c587930c66397c19183990f2e1e5427589728cff095414f439995ba157c1cc43239cbe075c0c5879509d60c8c1c7c79307ae1e5c31989cd071e21cc7ed87930cfe152c1768633183a23ac47488ed06862f544538c230c32186c20181bf169a02d461386a313c2279c69a89e28d4702d4319828717521cb435084cd0052117c07c82a10eda001c25484690d4640dc7198d351559309e5418a951a6a2ac2439ca61149e29345298a591ff2309c2898efd11d602d4439438f871e273651b8a49147a276c51d8a41146216b414386a304110e3e8119029139a2b147c98aad13920e3c60e49cd9fb20de44e68ab1198b1a8c66249cd86f2307447688f118461f245d48ea30d462732811ca550e962932191c1d703161e5c72f87930c66290c56e8a8514b6157c60e88eb06862f5419181bf169a13ac05a8a971a6a40863ca8ab29cbf075c0c5879309d61e5c3ad87952032371c4b9c973149228f44ed8a151cbe28c24b9d0210c6625cc811902993c21d2c4f450239e261d2c5458e5f143540865568ab913ce288472f8a529e272b1477d8a2303922bde1658be292e729845278a1713ba2bdc4b985ad1e25371e3cb879309e613c46e3864d0d822c3c3b5814b0542066c0578e0aa0332a1480ac74b157d3fae3a38acc8317062c7eecfdd1599393e1b88e4e9fbf26bc00681068317062c61b4fb390d213f258ccadb0dc62b8a399cabf0dc62b1219bcbd5066e3dca30fc8a712d50f5e2af86db15ad0d860f58d8e8317075c58c8f250c0219c4339861f0e66291c56d8a8914ea062c2758a9b06c2145420788a10fce141c05a83d70f220eb21ebc2ed0f2238bc0d7860f07ae052a0c5c67313e619c453a86010c661e4452f82871ec228b40e48c55059620ac6118b9503ee07ec0d1803f0c1e274c3508da71712062a7b0c67305da3eca16dca8305b6298a399c61f16323c9439981d70ce61e443a38f2b98fa28d268dc00f1ec11cce30f81d71e4a19cc3388b1905da13ac7d9878f1a361ccc795874705b729f416d8a789f6718047fa860f09e613c47c6c1af1eb9187e275861e8e671d1c541439995a227bc51483990e6517262e486188c3f187c0eb8f250ce619c458c86331f1a2b6c5448a9b14ea2b8c56a83611e62145420788a10fce141c05a8efd0f460eb27c6c61f03ae3c943388b190c660c4464087471ed628d41bc8d8a99030c446b684cf19023cae3a38a6299031a942af874714fa320453c4efd969a2e5c0df83711c762c6a6b6cc3d152e0c9c795461f83ae3c9433986710c022c6431987a709d635b47548adb153629d44f98ae3145a369c371840f03923e9430f8c6b1862274c0c5c18b156d35b60eb8b191e4a1e9c33986710c023aa46d38d6d03163bf41de82fd1fe9062e1818549015e062c7764d6d9e4a2c640eb86011d52180c6d386bd0f4e19cc33886331dfa2b7454e8a7713ea2ae45178f8d09b20bf41ad8d6d054e02bc4ea4efd83ae1e9c3388ed78e8e22dc7c14ea98c1e06dc0d787f108fa3d2c38d90189ce72f543908a789bef30f45218a9714e228a455983851041) (ReplayFast.packedGroup 6 0xfd431c863f073118e653586390d45265e83d83ad00f61e5c83c80ed01ca21cc0c586c9140e1d4c82a850087eb28d451d8a3714660fd451e4873987a21cc56446c98d76182482e860a81cb062c072905903160eb403d80e5064203b483c879720f61d4c786901920aa140451f8a3b146e28c44dd8a150dc616b464b884c8a033c347d585c90f5e311451288eb068614022e4c6e31e1a31cc4758829211e42143718c7311de22444758343105217244de90a1142d1726414904906862f5441486e30b5a34d44cb85030002105c8138b7308671d2c51140e581da41e41d6807b0f2e41ec0c58a070d76182c21980e516ae23f434c86d900a21e92219c6bb0c120fec80087971f7e10cc829874f1a7110ce35d86090c160fdc3cb843309e631847058eaf05ea1d7447e84650d92131c6ce4433a0a631cc47590991a0503b683c807b075a062c54580ed20fa0c8635d81d10c1503b683c8fa081cb0c2c648407b89d6309407283ad0f2a1e5c83d907903160c8417b87610a22152c03d85c9139a25cc43980ed0865273682b9011036a38bc068833789e200da076c9cd210a21cc19b855f183a23ac5ea8b63038629ac31a80ec90e72acc5218a9714b6418c53845c9a0f641e41d687970f2a3094072832105ee062c3b085110a9601ec5b585c9147e420c56445c9984a0c8417b83ad03161d842a5879520f641e43cb80e50a2201ec5ab8d2f086728ec51b8a411e0a28ca19bca53149e38fc6188a4a80f72a74567897913622b5c5308ab915ba29dc36d863f081e070c26c8b110b922f542d585af117a01ec14382811ce10c86612818b06420c0c19b8a8110e6415c75844118fae10cc20887b8866f309419083031af235bc6bc818b075a41e483d87970f2a30941908bbb202206d483b8336a02313c45a24eab8d4231ec4584df7860639cc6b78a629af3062c1d6907b20f21e5c3ca8c2506422eec6bc8303202135e61818c911bed2eee56e8fdb13560c0c72149ab959e3a6c32089f486433efc19089aa97571d3c5004321875a1e5c612907920f63e847d5855f18e623ac47887c916ae24d450387a50e9e41141904935905229344ff8a1b175639cc5dd893514c602d44cf4c2589d6309482a8fbf20f60eb43cb87951af22d5c83c9053184a424481f87af11e21f24755503f86f240fa755ceab05ea1d3c50289fb1d46275a755c74f140a27ec7518eab13ad42463a789b69af3309483c90551f4130961d6879520f641e461290911491309683c9093075a1e543cb907b1f5642543d788eb11e20d0c3e48ce9184a293c54789c31a0635e4751833513c63f3e0da8f34984b41e483d83ad0f2a1e5c7d590950f5e23ac1a18ce91052423c47887c91e1a424c0c5909b184a1e543cb8a17144226e475185ad13b242747e74c25868620a43ca87972142272c612909ea1432dcc0608d3514a5427e3cb89bd137e31544da909d836a0c0414f8cb78ed632dc003509b9f5642543d788eb1052423c84cc3430e9e425e50289b713ee030469a4ce99e1a2a5c4e7832719d142567868a9d151625044bc89d514c22ae456e8a2f014705fc5b982cd105a20a43fe87e7112221142ec8baf078a0f2427c80a30b5e0ce4140904ca12713ac5039055075a1e5483c879720f63f6c2af909118e623ac414908f0e96295451189c916e62a42848cf0d147628dc52189bb142a29042d68c97131135e65278a8f143a270c1668d78a11f29e452689c116e6286a817c3030eda240c8178761053e0a840d580fb1c5d404664890109e271d2c7895011873218d4808508d836e182a845c74b14a942263a58aaca10f1d2c4e450858e962a42824d0491441409e4e589b9139218d4813861aa10734bc7e6c74f15011e967df8fab18e623ac47888290f921e945d5874f1f992eae52689ff17564072840c1b30c1541fe2a18760a0fb1d2c56249cd95022a2c3618a7f0c722732789ca551e2627a2164c2c9151541ee3c983aca0f31e141d64c99993229e21d6c4eb075941de83b86470c7e27ba83bca710c82277a83ad057036a084c107828b03dd41ce5168c5513e541c65108c5513cd3b5e51a8a8114fa29344e08a8b15061b0c19e8379183a05fc42588f105be1f244f083c7117f06d445f43ad875a1e8c76b506f8936182276bc18b1e4a30dc1d682fd20ae1e4476b9071159a2a2455b8a9b15b62b8c7848b190a261dcc60d88eb14ea0d0c02980b520e628b48378b96a0e72a2455b8513175e35bc4e9507183163c941d68c371dae1d1c65fc2fd0f22415c5408a7d14f22a2c54285ad0dc61dcc47583431ce6298c65f8f6900a23c3428280b5170241be71783cf879e06d43f74cbf9ade29e47868cbea0af06bc7144e738dc618fc7394ed78f420eb60c583ad1dae291c5668a9b14be30dc3c78ae30f3e2c6460e88eb1052419c82b8a2ca0cf2dcc62a89d313e615245ba4ed7875a062c61b8ed720af0bb47288ea89daf0eb461b878f0f3e1d1c1888ed715023cac827c545176539462a48e5098273e3c6b042c7858e0b344db43ad9e4a415c5238acd15122adc54d8a5f0a260eb45718f091ee2359441088eb14ea20a41a18503082a105c8278c131459413e82b8ab7075a2b3454d8ae31512144c7b8882114ea30dc8278f24982726b44ba893d1b72304c4e982c31add0eb661b9057159a2a6c792818b0f1a)))) (q (q (ReplayFast.packedGroup 6 0x1d1c3cb8a7d15162a1450d8cbf087a19c44758e7314c502a631986710f4e3204798404180f6168449a804112d22abc540892f13422a4c51f8a571412144c0548ac901ca256c5678c5d0e8e0de46b28acd11d623bc4788829068622443e48d350a062dac70680b5172e289406480c70e962aec10589eb05963a146de82ab0672071420840e595021d1c6e740a995021e4c7f5404180f6168449a8041146e27e451a8a3b01ca02a4521816d12b6292462e86e3172e02d467c8d3482db28d43c28e3e81cb28dc51a8a3b0a2628c44c3890f00f6168450a80a91486039452486e306fe1dec475834317aa34d45d790130a0626ec20b84151c1e2cc44ed86410c3503960548a43142a28c451b807b0b4233ec51e80e50f0a3cb2072ca3b146a144c6278c0920a226ea054ca350f2638fa020c07b0b4224d405480e50082256c62e836d056e280454e8a4f152e0bb46c78b9706f2359437181bf02da26bc4758c3b17aa2a4430d863320ae3d6a15bc07b0082256c62e80e512be16841cc8489099e0bb46c78b9703d6004c0cf82b712a602bc07d87610f5638cc6d1838e899f284c50289fb13ae0de47e58d2f140e23c402887c91d4626da244c04100f6256c62e82f51cda12245cb816d1eb626ba244c95b18ba0bd42d08a13140a3f2c475834319c234d21ccca0d14b62acc56e8b9706f22ed405a88eb068634d21b6c93501520394020807b0b42133c1b68a01153a293c54b8a1d052e23ac4148c5513c6082c48985011c1e0e621b6c9350152010403d85a10b92122455c8a531442279c1b68af68913172449a807b0152039402086d1099e1bc42d085130c72122419087a513560a5c28d8b5d11d623bc478882906862f5444887c91d1a2b1c69a85031332000420a889d20a2202244ec9dd15de285a404c94f18be3d123d2cadd20762f8414b46398b9224d405480411e25172649a807b0152039402086d1099e1724105c30100f6256c24481b520ae07bc1058dcd053d172649a807b0152039402084cf202a17241cc863f0c7229da2e4ce0f0b9241f2368c6f10b42284c50289fb1a7228344fb851b0a26305c4fe89b71c1e1e92267c0e50f5601063c28040896b02ec01842dd975e2f245b9404180f6174c2e880e50b4201043a38a11131e0bb41d482459aaa3d2a020c74715362adc4d6897514be28444c78adb145a144c12d816313e609147db8a7510ea21e41a1840f09b218fc40c882f111a30cc22085eb16e61b9402081790da1091655b8a9b0a262b6c33d8bb30a963c9458089d282c719041438c55059620ac4168829172a227c3f38845096a23d459186d081cb01ec3c6879312b6317461b80e5172e02d43a38a9b156e2b8c7b8824500a503962d080e502c6383c3a38ae314be28b44f9896f17c231520b1c6f10e8e2a6c55b8ae30a3629d2072cf0d0e8e2a6c5718a5f145a305c4e940a980f6168449a8a4d13fe20244ad8a8b1aca23ac0548793150a39cc5318c5d01ca29fc244816305da01446c78b9720ae07ac0da8e4482c720a46fb908e81cb256c62e8a85149a2a2c1bc85a1187603940df8d8e81cb29345458379150a168461d85fd1aca23ac7398a630a02383c79940a98f5629f403d8f4314fe19ac16e90610d660394304860b1b2e17741fd83f7035e06dc267816d02c601ac02f83030a9602a408242dd8cd62a2453e889d05da1d848328d6f099e3b5c0da845905ba314244eca89149a2a2c2d08d6511d620a46a28a1b18aa278470790649013374c03d85d30ba2355c2d0878d0e8a29fc44e8f05150a29e463e8eed0ce606d461e8a631efe3f24306840f0c7e21d41f78808913b2a14526833d14fa0b6c5418d75208e1b6c1d48ec31b1e278429281bf0c8222744224f0585da3d84778cf8d1ade01f2776cd4518fa152c5d94935926a3d4a76fcac50d762b5a760c5f51c713aa63718ea8926b24d43ca8f229d5318fc3904e718d760fd4724c0870d3124d649a8fcc9b9f1e1456649359b9e24d271fc747148d373e14a8db78f2e30da6abc00d0022373a30fc4690c3d24d67a88d571b6e1d3c49a4e0f8a96011c33d84bb0bba05b40b184da9c170034008800f110524d62d08295149a2a143a48a8b06f23f4c82988eb11e239cc3e48a63126a33c42a582f7190627823a4c7491ba71e145444dcf801e236a6e3c6db150536de3a787490f262a226bcc4a109cd35d602890469aaf01ec7a947af8ee21eba03ec4eb1d51007603e801c8a73195c29c4d3b8cda355a577c64115dd0f5e38e83d698bf0ab406480c71de11a3603f868c91eb0f5447a4c3180b23eba612c0731b9d20862a58c5e8a37146c4104bc18a4e36da5aec4171a75007600e8d748a7314e45ae4b21845e2c825ddc14d1d812e8e6b78eec96d7144c70746918b8e1a425b1c05b1f85290600b8ede939b15cc5e0497d862625f24cbc51517b525ce386900c87af184c1eb48738a363922378c3131f550b1e1dc82c68c930a5432446e785ce23fa351c3e51ba5072e58e87b3160a072c3d843f58d76182a1d6c5af02f2179a0e5c6e70396186a0e7c6f1039e186a076c5ad191503963598fe480f70eb43ca84eb075a01ec0c580e50d9225cc83d83ad00f61e5c83c80ed01ca21cc0c586c9140e0fd44cb83030d4640bc6e384f11eb20ffc3b5800706ce1ea423d8ba300e613a2351c79710e6) (ReplayFast.packedGroup 6 0xd543c280290ace22943b485931fde3d7a452c35510722e4c36586cd024a2f2c5d28caf04520ed40b780731895159e014835505da38cc82b829f1fde2e4c0928cae80531aec7f7860f0052182a1c0c3811a050cbe2b3832e90bb18fc6fd4383987a0144786438187020e0c4d345e38ae20f0c1e483350bc623cc3b74383940e1d4c020838310ba30da44ec055135e311c70b485d8db21e4c3c2889d15ba157c35d885c913b1e143c986d90bfa1b6c37183d71dbe217642e86970d323e3c113822f1649217635d87850ce20fd430483fb1cba3a1c4c6438387020e0c77c48339b3608ca1c1c82507050f561bd828107910e0e1c183d511d62e2c509463989b218e23e9ca2d00a229d231ccda10e590f561a18381140e18e438e88250706281450985130b5a34d41ea8503016a27f420186710fa619044eb8833212e0bd47b747d3868628142d683d513fa241c4c0871d17aa1f4c4eb885d136e01447e8485d97aa144c1a185ad0a06105420b8d35017616fc018861a8fa70d0c50285ad07aa27f433885130a06100c69a80b517aa20cc3e9909690670c2c023854b09b63064232899507f601cc27347e594ee014451747a7882a18623a4c40f12c1071e0e38b048e4b19ac6b1463987020e0c50687930e8e28421c1c74f07032a044ff87e5070223ac1c186e30e922a2a1c1ca7d17160e0a1c0ca810fca0e043718383904a2a2a1c0c829140e2a043f2871d13fe293453e8825151639cc53186710f4e19044f0863911de23c444887c907021444786830b00a2011c50d82c5175a37140df80b5049e136c0388994870316b41a1882912b2264448d833f0a062d744e0841500a21b4450d433f85b205fc2f5872507960f2419f834107060e0231cc5ad0c711e9e5038a810fca20945458e7314c629f42d68bd5068620a452689ff1322246c3d389e11af620cc02889c11e1a186c30c85bf0a0a071c7fb483393c20b5c50d8f3317591e9e5038a810fca20945458e7314c629f42d68bd50686293441989c11e1a186c2828baf037e02d43d347d38fa62dfa419ca8b17aa20a454089ff1322246c0288a1b0de6186420a86d0904b1e1461b48098e5230bc1e547e5950a1ea63c98c368f4f2dfc50d47a59b421f241e447818b0605ee0bd85e68da30dfc1628c5e8c7321343bd8a1b06e20bd427882bd1cda13cc01b461f874e18422e2c5c5025637ca308c1291a4e3f9a2e4c54b0cf635b22e2c70d045a25cc23f869e8ac30e948024501857a264c16044cf8eee1dcc1b886d918f1104633b8c90879f11fc117806a80f71e8c03d8a350f2a38fa1c7c2cb175901ee0298f4f0f2a3f741c7807b0b421e7c7e988eb06862f541e782ed05ce104426789970911133e3a38a74882329e45428ea914c50f3e3cf807b0b420e3c7e988eb10520f3c20884898e8e2a6a21ec6731b2d10467e988eb068620a44cb87471ed2297c53a867120cd0f3e544908f1e5615241ccc67316e90e3e03d85c506210b9e2a2891080a71e5461b404180820e3c5708a9915962a1c5228ae7126a283c0298b5d1d2e043c55a8f571e421e6c1af832115b22b4c22b8c1b11d629cc414834317aa34d405a839905ce0a7c82b81b51c5d0e665658503082a26a449c8a2b070a2ebc5778b31055627444f882c3008e41d21c7c05300820c8a1b6c6751c850c8e3c58f2080a7010449a8a4500a6283c52e8ae1021e2b2c54383791bbe1d1c56f8f570f5a082e362860b1a7629ba0f7c379150e2b2c4d489391456405c6dc8c5f13e2274416180471eae058e0da905703dd044e35d81d10642028e300860e80a7010452e8ae7156a24d45078a45159625c44d4893915322a1c2a9805315be1e1c56c820b0146058c4f883230b4231343c0877d04b6091417589d102262b4c35d816d2065044e32086db022630cc05f80bb082e10545828919106608746bd8eeb08e10c8e0208935141e2a1c573805315be1e1c56c8acb04162974051816313e2190455a8a9903160c8456986db06da0bac4e88049071e0c8c539438f85d615445698a5d0f0e2b64565815f071e0a643b7860709710e3e36d8641196e1dbc15286a11cbe2ea42b7861f1175057e2c989030eda06dc0af436da0ae38bc03e80d11a0d044e36d82870c8230cc282841510ea0d0c611889f111a2ea43968ee91af6383424786a90f6633543d8817906ee044c3f24163836a1fbc003876b02c6313415bc7811d85058e0c5861107f64042051cab515b22a645228acb12e226a451580a30c66062c30085a1189a096c0b189f10cea29cc4bd873910ba2b4c35d87a8814729145158373153225c449c832115a60db44f882b7014627421b6cacb0c82229215bcacb03e206d417f905703de011c539863f10b907be109820f04ce07ba105c0411ead076e0bf82cd16e620942ec416d8ac2240c3b481da80a73c7c020c05300810396727877680a7014c54087971fd5014e6db879700a602a671f8a3480a71e5c3c887a100f6168407280a9156e2b8c56d8b190ee623ac1a18bd500a602d45cb8b4d06e206fc61d861b158619041e789f281531d1c3cb8ff9015232fa072c7970f221e8403d85a101ca2a6c5448ab7127a26b45718adb163228b47d285130ee6146c5ae88eb14ea0d0c5ea8053175e140c06480c713a610545848e0f0c3619044f940e59e161e443d087971e4a)) (q (ReplayFast.packedGroup 6 0x3f46e0449b910e220c00c887711c2236444988d1081e18fc4644495810a12542c78f991b4e351a24ac4f309e21254092856d1b4e2bea24ac085012613c41fe84f3030e1e542b7847d0906126c1da84951e95126e6938c6d1b360ccc34a8b248907126c79b839f0906375a24dcd2708ef00dc18b4187810a1e540c38f248313157c1e04187810a1e5460c8189030e2eec272812909e603840b885f7025a20447c78477093601ac199819d0c1d2eee042879509e2363424ac8f5186d061e0428795031212540c384e586e23daa0c3c795183204a427980e102e2061c27883331b3601ac7cc805f033a04b424d8cac892b01cc038871b012613940c38da72016017a0c4c073010a15240c484e5185e012c24a902502d60c0c0818bbb09e602ca24ac0850a92062409481711b363e646ee85fb092a2042617c30b19a1139603980710e36024c27285fb0b1e3e646d3900a983304a403883a10a020ccc6cd84f3065a034c7cc84f11faa01ac1e7819f1022363c02d836e978f011c2018a26971739fc6ab4b01925625944ce87e0894f129c36a4ac7947641c45294ac3948e41cc52f4ab19e320cc2537cacd14be27cc53a8f6315aa28b43238be906fe38ea51fce3d0eed036e06d89ae937f28fc531852b137d28fe2938535138125a64b48a7c9467160452f4a2788ca118c24e84e693cf40f452149dd94aa288c62a89e893b719ec4d3c30b20fd268652689c1059a286a4cdd08914f926364c68b4c932728cc6fe89da931b01945cb424f80aa093a4c3c2f51905260617b907e92a741dc56489eb0caa29b247bce5f065923261bf874c90b71a843b58bc69027242c5568abf157a29ac4f48ba711ca37f23e9c39f13351d3671d8b8e8df71d344fb46b98ede12a4743463b858a0ab2312c5eb179a322a1b1c6fb0c4a1bec64583628b27289c50b8a2912a627622b3c6090ede0fe474344a18b26240c5c99080810b13ac042448984aa06f21c8c25706dd0b2606a885a84d300dc01c82be810b09a40428a790f2e1222134c085172202143d080850f22021413482fd0ea601041a482a119a606dc0d78c7f0f2e0e447f08e5f05922a0453e8a851506278416d8a8b0c8201442d68f331d490b2604287970ea601041348c7f19a606bc0db82fd06920a841c88fe10256397c3a38acd15122adc49e8ae31e1226b456d8ad513e623242898c1b16ba0b2432083db0fa62cc475243918692024c409839307223d6c1c0c98f0e8e355a164ce5b191509a66db80848127024c35e847b1eb623da049c6bd1c6102160428a790912021453c875300820e042b39084810b021404981ab8f263c92049c085127e1eac042809307021d4c02083551d4206ac13482c88357024c1c0875300820d5475082690b3a0214176829f054201f40d5819d0336240c5e58e3506622d3441c849b06e23cdc2b580b501f6128442f876109961ae431984030a0e21d41a1889f11d618ec5678add17f22b5a31dc55f0df63bec31d8c448127024c3d548f391e62b3a42fca4d14fe2a145458a83198a278235cc5131e4e294c5568ab3156233144f3409389e60e0413480850d72024c164c2c90e960e7655d8abf158a27a4320839c8df7157c3bd409385da38bc27880928d731d4c020835506023cd415081b1120625bc7f088390936397c2508753008204a42788f4b1d6215ac00c885f0c6a172479446b7845e1bec35c86f9001e04a419886b706a1257e1d080d7172d09a61348793010a3c9237dc6fb045a1ae2134c08504d224fe3c28f24926b0c0433d824e84d302143a98041070209a43d5822f00260d5471a8ea10662049458787cd1c0e3cfa134c75300820e0449a84f109e609a249ac48306aa24fc484829f060624d249fc483127e06ec12a8e07196124fe1aa830103620a844818ffb126b397c5d284f11e9624d2241c4f309e200e449f408589061e34042492f8d8e31ea042c95f0ea601041c08483125e159c48784f3109e06bc4bd86710c02183c350808505b5226602d8898810b25a47f5874715b629d40428ad492f7182c30684a51eca226602c86d4909f13cc2788019110e3874464884f1d62236436d86a51131257e1c087530082120c1d18b97016a0bb41f981bf070624bc2b3890f09e60cdc278807d18c2366482b80510ba218cc3008bcf0c1e1b64350895f12f60b6e5408a8505b62a224afcaaf12be294a4bdcfeb12be296c52c80851495257e30d88a117aa1f9c45e85071e5e103c5d489de925f159c2e2890f1e0a07b47bb88c7835e3db2241c75300820e042b388c7125e19ac4af848292c31604604448392e6258400b81af168e016c7ba8353024a2f2c1968229076a01cc2418f4092c325cc4b0896e92e701640db8b4692df0d4402f81251fc12586363860912de1b1c4b0496f87f23b2a4b4c747156d258630483f909e636b24afc66b05da3bc219bc2ed121e13cc19b8e2e92a70a1c10448f394c22b8c56e8ad7145e27d47bc83d71133190457788991751231e3a980410702159c479892f0cd61c943598dcb0c1606bc4638c6d09e224d66c683b4918f0fec1fc84f311b2231c4688893110621dc1bf851a925f0e043a980410ace1eaa489c303120d243e339906c920f0d4471582a1036e02bc02f48f5835e08bc7f486bf0d7a2f2a479c2ed09e613c43d5866b0d66415c6cb8f5c8acf) (q (ReplayFast.packedGroup 6 0x4b409e80370072067c19883551d0e16441ce8a06829f1a243218774807335c4112822f0ede0cc40928b0e806f13cc12984f11e9600dc01c806b0f2e0ed43ad82be827b13ac09e879309e604b4330814f00e601d437f832f00ee18a4212806f03b2067c19981250f4219841238b4302b63c920c9cf09156e2a6c52f8a2d1bfe140a0a7c7a10f2613cc096866104ae005c49182d5001e1bd40948d9b065a0ccc0ce819f0c5e10a40c9805b029e312a0c9c36f1b1e0c1c18180e181c2064c0b843078822316212bc4f3025a1984129c4f1037b00e401d862e827b13ac096813d0f2e13cc0de825304ae3c92163c4211b51095e03a8b650cb60cbc12b84a70c1618240cd84a30466380a12bc70718f2339c212894884a7095c096813d0f2e13cc0de8b65094e3c9432d860b0c120ffc1f184a300760d3465441bd827a04b427981bd0ace13c42298b9109e213cc096865b065e318465084730c1a0fec1a641bd827a1e5c279812d09e2095c22982c70d9e094c33283ff05aa189c38c826b1f8a09c4125832b0ada0d241a6834b089a06f4183821084a704f43cb8257058e1b3c27884f309d210a412942c7825a13c42798257027a1e5c2418c3684af04f43cb84f3025a18442b284f1025a3d2c01d89490a1209941c0413d89d604f20eac2c706ad04f6278813d03aa3c9209ec13d09e607540378a0706aa3a8412b4593943a28842d685928b1f1b747de908b0b160d5c37d458b9df6204a2b3c4f30e0e13c463c806e827b04f43d543ff8c5e18a413a871884a704b422983ff0a021c6412581871f8a04942b6832b0952094a2b2cc790e12003a284ced505e50e0621482f30e120e02192c747131d04f6192859103aa04f47438257140d122636e8a8286af0dfc3f94325827a075409684f3064a122433284f108a60b5438c81871f8a0cac1ab8e3503790b5631581e3033e0b5472c4489825a0c94279813d03aa13a4278842907fe114c28087190496061c7e2856d0d7238d424445018c620bcc0cf82d4827b3e8c09684bf027a199c279832509e2114c59e81d9080618ac36c871900e209ac48b80fd1e1a41042808ef9206a3e8424d8baa8a0329e453e8a8b1436126e2d6849a889f1d842278210864b2bb4360847b0ede0c942b744bf85ea31da09ec13d0259126e3e28ffc827b13cc278813c892b18bc4bf8628827b199c2148b3d0279075627581d50f55120e32d897b035e114a1e7c429079e2d120eac12d0cb607540398075065e11cc2108e8b097a120c6d483fb1eb63a1c650448383b23d6a23bc4c3097e18a2239c4f309e23184808432f8c56131c317422d94823d6a0eac12d0cb608b40ea847300520cba239c65b08bb3e8c1ce81251726182422e876e865f1aec1fa84730eda23f4197869c83ab1284239839d025207547c844738d763534304845d87f63a1a116c12d0cb608b47d1845d0052094222ec4f3073a04945c9860b0c12159c7b383cf98c218ba1cec56f1896125c83742518d760fd46098608845b04b432d8a4109e613c409ec429007218ba096c0690f1e021207ec67b0616260a049c07b135e04f203dc2f50fa501a6275808500f602143d180850f3e021423984770906125404980690f2a06243a2839c80d311cc2418495012601a40428795045a226409683510daa03f41268e40825b0214034847308ee120c24a80930f2a23cc0c4867106e2151427083fb08ba100c096422d8ce21402096c55f1e2a23ac5ea874715023ccc3104093810a1e5404983cf025a0d4436b80591ffe0942096c58b08f604b46fa83b504de1a7a049c093079e1afc7cc8bcb045a1a5409683b4879f3d347038d49076a3e6427983cf0259125623b8473092a095c1aa8f24892b120c23b847300d2125424d45018c1618240d781b707f625ba272c68b15a1137652c89ed096f19045d4449b8ce213cc0428795109e06bc4bd4189959a2b8c56d8a5f13e628b456a818917be2bba24ac09318d9120e239808500d215143ca82ed12223c9223bc473010a413c03441d580e201d47a581a903a911ce02980848857293c50b893113790e7e44c8390866f1b8c3f94069810a1e7c034431794162af212bc32d0656049409584490f99094612a8f64848f0a3412382510655092e0c38332848b005c687418789e608a4278806c80d3021403d80850f4601a47928795010904f617a8b7f00ca0af2034c0850f2a01a42e385a1030e04f412285091c1109160498c3711ea31b47a583b4827b061c09e82ed128a0cda09ec08500d21e5409e85a1048a254c588824b08ad091617a85f119a1061e042879500d2171c2a48c2f0096061c61b83031d81061e2a485c70b860bdc2fa8109135e0e7c122413d810a01a42e385c309e613c42b5848280d302143d1806881fb06dc7b24069810a1e5479280850f2a1254272808500d215947cc4069810a1e5424a84e509e210ac27984950b3a061c042879500d2126c07e81250ada095c19582230452017c00784dd0279095e278825706de3f1c1c8805d1869095e48783110cc629ba07ec56f1b360ccc7c78229033a003c30784730da901a6278842b09e6021407e81250ada11dc034813d09ba017c1fe8223035a0cac12b860e80d33ed418b82f700d111de2788f5b08ed03f627980850ade366c1998ef5045206740cf800f0a02404415d84b701be) (ReplayFast.packedGroup 6 0x100c2818879105e1f2415582ad19e20f240df80b5142205cc315841106061d6475c447f825a1c346338f4a889f078c0b6812d0f0a1c34544844f03ce18ac32d9028889f05b409681e30f2229343c68a8504ae278414385c5146a1e14544833d0e1a17442e68a1b056e354410a869f1e1e30dc23f8ce720a210a212bc667089d05b6191816d1e41078653c8af1039a28d20b6c78703c617142e6825700821d040b640a38d76028c1fa416d83c617142e6825700822b9c5408af10b42096c2e68a790b8a28d40e68bf502da0ea438685cd2066384c27984f103c219320e6ca4d1322246c50d822b059e1d5c4658b1310460aac15681cd018e032448c850283c7078c3c8832303c7078c3c6901f03c50ade51a8d451511092e4da82dd13b1078e12582b7025a1c4432d81e30c550ade49f824b84ae173415b824b00810ade2e682b70adb1d0453c42b784ae2be41e68e890e82173412b8f0715ce16845268a810db630cc20b841508623f043ab82cf056e286a218c99112362b9c46988cb113e208c58d81bf0a0a02d4598856d1435095e38885d30ba217347ab843104ae3d2a218cbd303c7078c7a5424b874a092a136ca71086209b22b5cf7f1509092e2b5824a8b3f29e45428a631b762a022cecaaf14fa29a44cb8a8e841b0774023820c8b2319d47534187830e37e22c7c17f059a17620bbc17719a9162e225820c8adb0ea416045699162001c72345678c3e16122b2c0d10ac70bac15e4509809604020d6c1ad0c1514060bc8da089d30bfc72144c5956e28b454d89f3148e13144e944c9956e28b454d89f3148e274c1b984c5a0863a8a0a0c70f0281120e56d848314b5129e6ce8a26891317442e980108907273c5148ab3152e290c82189b288e7147c320874888a7103c0e482d10182378c5aa444f8e123862226c429092906e65a28d0f037201741fe442b83be0bd44c28c7686973da4847874714be2a6c5b989d284a728dc51a8a15126226ea09ec42b149903860968039027a01cc2e983a702521e44772878f0f0a13cc2268017065a0ccc275834b033e0d4c6c780e1082210a4129862e889b04a41d3808085ab1d6c75e4257802e003c214871118cd04f601c812d073e00e412b85d1025a0b5409e4411860624921acc301089d0b560078e650e220b5212bc039025a0d642798257073f196c49f43939e92063a1c0c78506490dbe1388d5686b30e945fe4257825a095c01c800f0e1e0cbc03b819b202224fc01c431794fa149454242578072095c09642718e96330a12bc1bd044a02cc5fe8010844b1c3c212862882df20a431d4039806e1e8401c408180e2099a01cc02b007205bc09480370f2e2c3461b4039806e00ac096803909e213cc27587a312ae095c2ee4039806e1e5c0968253005604b41128f91016602042b44037805604b401b86610f26089401c80171246003c2e7812902de32cc199819f0c5e10a461b8351125e3c920c9c2f3032509ae2818a1c807304b401c8036844b13142648628806f00ac096803709e6089400b84eb0ad609ac038816f1a4e1c6416a8daf0a01089611284f3005613c4275879512ad09b62818a96844b00dc015812d09e213ac2b5822504d601c40b783331a4e067c38c8db084d7003c1148333016609dc332842918cd099e4198332828f09ac133862a810309b4138862a806f00ac096808100ea01cc7ad856b03ca3932015c0370f3e00dc3d1812d006e1e541298317002e004c09680370056051c03a80730f2a0cbc0f2819b076a32847928483073e182a1a6c4891509091e5af8a78828f095c7ad402b806e1e7c01b87a3025a00ac1ac803680570c5c1a6812d028e091c015807102521c64198819f0c55091e0cd819d0c56091c1954147825a00dc2758317002e0d341ff84290f2a3c9401b8545002e004c3ca812d09060e7c3058609035a3f1c2228f99028e17ea1a6c12d006e0d341acc65b1e9d0d3609680370f2a0c5c1ac8f25025a0d34059816109d6005c00983cf0d221514713860b0c12158c0cd85fb088a18ba1acc22f069a02cc094833102c213ac00b8b410c5218ac59085630852066c3068545088a17ea1a6c6110ac90c5e01b8795044b04b4129813d820604b201bc12d006e198409e822512460c5c039832f03ca1e841da4317862e04b401b8661044a005c3c9813d016604a4275834d06b210a4792892f073a06bc2cf814d12950d66330862f0336067c1988353168e3c921a6c7a9006d0bce1798a8886973324625805b198d0c5e11280370f261adc61b42f3956e144c54d4225825a00dc01cc661020500de01b812d044a00e41798253025a0cbc0cd8f9c860f0c24492425788fa095a179c039044a00dc03a8073027a04b41da81e504a60cba12bc707168100e63cb813d044a04b401c84eb006e01d40398371076a079419786670cb6199412b885f20fa1d2c69642579fb6217c845874b0b15088e2b7859112063a1c1118330844b3d6c01bc037025a0894129c65b1e49089609e8037025a02cc1c987aa820713c427981bc816712540328b3b0c5500de09e8371025a13cc01b80171e6e13ac01c8247044a199c32d8665009610a41798631072604a40b58161037e067c198885f06b20d54059875902060c5c8208b57129e163c7cf4225827a04b401b8039048e18ac03281290449091e13b8718844b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac0b680990316075c57e8a83149a2fd47ab815f0f060dc40f182e113c206d40ca901083c71b6c4ac891b0c7a1c743ab88d31196235c611889f10461f241168b1b0b3e06fc0f1819513c20a1c6ca8ee9026e33520f1c5af02f214141e480b5050e2df44f0415f82be30920ebc71d0e2e1e0c1d581e2832b06d465b87ee8257026403083a300421c740b68bcf20562fd4031c3551c6a2e94092812b03ae3e5c0cf82490465018603080630f0e2b62031c02100c201045158a5d013205b438e819500c60b0c32482cb141e27c41aa829f034e3d6a031c16d0132008403080410e3a06542558a99159628ac52e8ad3156a26a44b8893915ce018c3fb882710e2226c45d825715de27c47a98a0f06aa087c1aa86db17f2073c64687a7039a2464098808b1e22317c6678fa6839b1b6c11681cf19aa2c1439386a71639018e255871d00822b2c52e8a99156a2b9c4538f53141e0d540e6887510f20d0c44f87ed0f92223457789f100c6087e31b81b512120a7c04f82ff0b1e2742031c31314ba2a1c55a897112721d8c03181cf0b5e05e41be8e0d0445073650783550e3a2b2c52e8ab504ae018c320863713e206d4484829f013e0bfc4e88e5f0182163c5d285070fea0dc430a82b080c71b6c1898a5d135225c42a981cd1056308c44f822d1636073c3d380eb00c6218440e821f08e1073650783550db629745438f55039a2ca415589d1039227c40da82ff053d07364d489710aa60dc41bd8e35174a216c0758215025620e4430847112060f6c7c041958e2e02042c2406180c2032e3a08787150901861e6802115ce06542b687410e3a246c4c8895914fa2a0451a8a4d14362bc436d80cb00c216ac0e64195832a15b2116c2850d521ca20cac71d00422be45fa835500422b9c7ab8ae90eae234c46a889f0ffa1d040ca4223891a0f24142868c832b0d5453e8a81149a286c58d8f33036a10c2040c3a70f0500863c580811eae008474c418f99aa1cb20a2c13700fd031606287dc82531b8467240819eae2fd4010c02109e6020404c84f102523d6c79c412983ca06bc0d08c310469047e0ef8edc8067034c2b1402f806600bc283895c80431e1c78d816d013202040a08f5704e604a452e8a2b004219241658a0f028a27c2010c12915a602045228a5d14560dcc5438ab5135225c449c816d01321e1c0a08f5704e62b9c70f8295028a0a444f882870042065445e88bb118a20a440387c918a60ab41e183c9037e02d419a8173031e1dfc0b8810d023e0c7c5c982150ede240c0db8258832b27c41438a45032a06b426c8a730cba040c0d781a10c161b3411a41ad8e5a1cac31986550d421824539860b07f606dc191419593e20a1c5158373037e07a40cd82ab104e20a45bc884507863a8c2f1833513a20a9404f80af035a13f2010c28706e6026413981530bfa1b6437086df031e1f8c58281bf03d21f4440782ab032a20ac4148c23172a21141e18ea3026e01fc19c84d70d4e008439781f50caa00b2094c741025106b65c98d32831f13c474a41458cbe12846cb8145073904a67ab808102da050457380991aae28d4526822b14360b3c5fa81290eae18cc32989e1183e12846cb8c490ade051608f8b9282532934167809911962c4c15581bf09e213cc46d81af034208d436681ad0c02268a052c65f1182307a040c16d013202041548bcf07461c3c44e812917ae0ccc1338e870ed6067411184970c1e3d5a040c09901020dc41d38f570efe019c745822d08ba0c340a28bf5156a029454341458096153471c818f028a13cc07185f888bb0d542788f5b035e2d14484829f0c022cac187444f9b420f22218c909053e027c17f83a58b1e2702052ca9914ba28ac50780a513a102060b687830e1e02047ab865d08b9020627984f102da1e0c38780991eae0f3c300827302520204199832d033a1dac307427383c6161204cc4eb00ea0264096871102da2ff413984f11d2a24fa138c74714bd026613880991db50c8e48188b085e71aec7ab427189d615b404cc0991e41095e2d78de0830f0b3c5794099813213fc12b81870e8201020ebc2bb205a0b020c3c09903ae061c70f425b89aa18e20ebc741013307843c3825b146a095c0b6818b14fa02642d58a8112b2264448d8a8709fe2b9c5788a851e0609c454181d70db60ea40658a1a84e30c8464441d7950a2a1c5788a3502da062c54089591322246c27f8ae700e201d45418bf50db6032c50d90391d8625fc15d82eb0aa201240eb84a70971032e167875711a6232c44f8b130f4e032a12dca8717ea061e1aa8186813302640f0c78b1499026604c825715022a1c27f8ae704b605b41dc878715e22a140f0903907521b643868a8317ea30cc7618417082a10c47e0409981320c8c526409984ae2a0427f8ae7150e0e943c38af1150a171454186db1866105420b807100ea0ee47ab8bf508620d5419687571f820264574425789fe01d40b68bfd0e2209cc278825680ff01fc6d08b1d06720f0a12bce951ead05b62e885d302da355c244800d001e00ec12b812d04e20b5632d849484af05b462685d30ba2078e3a08d5682db17340f1816d0f0a113c16a82570e8e0bca16ac12d0e1a079c16a862a84af113c3a381e302da04b412b87850f221e3438685c50b9a168456d8a9b14be291c51689f306e60b2c14384c508fe) (ReplayFast.packedGroup 6 0x2234447886910b2308c27e8d23087637f404f89d508061b641818ce71d7e2b3c2078ecd1539042e26c85df17ce17b466c817302fe27541818bfb0a8628bc0858109170e0b2c04f80b5159e13f40e48cc082771c743d6401d90d62de440c888b088600742f640f594ee2a2c296852715c21e5455c4043945e29844ea82cd02fe03044d8897912821e4c56e820f007229245b981db05ba209c4168829013e16ac2d788970ffa1f9c448884501ea141c1ea8ea3078a1f8c58289f5066a04ec3e8830100fe010c1538493087210d40d181b50bfe2b12107c03904c508362ef84ff155633642bb8c0883df29842ef84ff01c22a2c5558cd9027315cc60441279b4e183c0db81af0fe2126402f40c9819223ac381855f161624ea064caeb17aa1d0457789e08133168401080991eae03245698ae114562b7c56c86dd174e1e744758ab517aa2a1c0f7863302722b9c29585270b9e172c4e88a730b0a049c5658aef13e20a2c107413983de2a1c0108ae115b216845698ba711d62f541a1879d1456083409c420f8a82011c1828a270422100c0df8620827318cc5438ad914e619544f8874f0272283a0f7ca8700422b8456c85a115a62e9c4758bd50f3a2ad451581ef0a222b9c29585270b9627445398127021e2b2c5778b8f178e27c20f7c02115c22b642d08ad3174e23bc44888ed184623ac5ea83430f3a1b7451581ef14e608363a78a0f06be08345658aef1cee27c2106ca2b0b42008432e812712b62a6474085031262100c4e8862d05f6099c82b81e883df2ad456c84d917ce1c9c2b886a10ede0d7c70f40c99d12026406481dd8f3a3c82064cf5701321d045fa80c90c66194c4f0813985f2390a064c02101323d5c3a08a8b0b422a0c5d388ef112223b461188eb177a0d344c8891b14fa2fd42a980c914c604e43ab8ae70b9e172c0938d57021e2a0475281bf1e660a2c5b8413994360b0c169836d13c1049e32e802104ad032629984d917ee1c9c2f581390d4e1aa42c440998b42008404c810f1eae03245698ae114562b7c56c8acb06c623ac1a18bd515de27c4093863f14e6019c2e085c315322a1c49889d10a8e011c2f98e36824f00842d08ae106c623ac5ea882915a62b2c52e8d77145626a449c810f0e9a019c2e0858d1ef62a6437984150da2283c45281ef14890326744809915ea168403385c10e8203242af836311d623b44148bd51846361c48d8a4d14362a0453c837f059e1e9c3798c5e8193008454540999e363c047ab85a10042087c09381dd12e226a45438ad315c228ac6bb8a5d0dba25b447588e911da23c44148343114e308c3e487ad0bbe170454c893113a208343f982ad01921d3c507822513e20a1c09b81ad01321c8c256868883bb049c31980210b42194c32880670b82170c2e387410eaa2a2c5268a1b14f2305c4e08d5713c2298c0ee80470e8627fc0da82ff041d095e2e5842307fd049e01085a1024e2a1c5698ae1145635dc52e8a450dba25b447588ed11e220a41a18c230f921eb42f785df0b822a6446789d1041a2eb415680c90e9e283c12b85031fda29cc13389f1175237546de426785fe0db212bc9d1135225c411289f1050e04dc39684af0131089632f84e8841b297451582c30c920b2c50789f10cbe390a093c5a100422fd43d685ef0b82170c2e3822512da23ac4768829177a308c1e68741149a286c53c8d57146a0b3c84787570a42298c32e8eab0cba1b741048ba904f6049c0da820c844b0084381421f9eae00843d685ef114a3c1a033c7ad004300843c7806683c7004468d41a58e1a40e20c1c65f1b2d05b60aa8133030505063d3803081330a1c0e281830791019e5b6802182da0264010812d034a1c1410f8ce703c6019c275814083c704b42108224828300843c881e304ae008410f812d034a1c1467380e102da13c40a0842904ce1e443c681e304e2414424182b70e8e1322158c747056d09c60f18c3684cf008409681a50e0a087c32d862b03b2040a0d2c4eb004204b40f1821f0cb60264133827109e6385438781a50756040c0f28d8f186d09c61338021025a087c32d80e103c61e343c8810304e20c341588a4d1466294a158c2b1186e1d1c82882b6861b008409681e3043e196c081830d0d42182c0d78c36861b00843c881e304ae008409681e30f1a087c32d8267020609c407082910e8e0ac656d84c9082230da148ca89146a286c54289e1067a39f46e1876684e307640d485910c160684252824d0da9069632d8077034a0b52133c21f0042099c112c12d0cb608941978b4509e63182133c021025a087c32d84f109e60f3a0a0c0e1025a1e440a042598022113212bc2711499088e7ba87cc843f3c940f1c7850041075e3f3850683171964314415f94ae29b46fe89ea828b0fbc27e412b8a62270429489c6810305145824063958e2aba030c61915010086275802100c205b4040804101323c847728705150e1d2c0318ac08103020479040cb94fa29344ff8d5b1381019e77287050756019a040c02100c22b940898bf480c71aec80d86011ce10186010809900c601842b3406380421d0403140618e160182031c09900c61c2c2b086111aad018e0b680990102355c030c47d16823d6a010cf210f16032c04c8061004201040b68bcf0f0e40ac1d180631d31032e065856d0e822b9c01080610256)) (q (ReplayFast.packedGroup 6 0x77c32f832f023e30840de8c6f1816036a24ec4a31eea166a125c49d0496128428c89e11a3e2a02250c9cb1a3e26d224ec9e31a3e2a4a125cc170496347c4e54493945e2a7454589d514c2292428c82dc89132fbc0018d2a88ff0bd4668447d88da1bbc344413582fa04d41e54473830e14cc3ab44479a0223ba21ac43508e510a6143863f09b200fc0bf85ed111a223c067885918462edc220861710b9109657185a715510ade15b89d2874b294c51089c716e628ea15bca5f056e28b21a7c6d9193d0d2e278810303ca33aa194c4f109e606f40ec8cea856f2b8c784900310cd0ac6314873508c90a6e1f18dc884d7293450d89c1151628d474f8a7a84c700ac792425993a6297c5168a8915c62aa40bf852b0b4e303472b41ef975e0d0c475891483272a443a58a7883230b7450d817f05ba28bc50f897d030b15cc606415b805606aa08ec3310656059c6fa40e3867a2a22054c6d9089900de13186f11f7100ae01581af1a4200dc398818a806f100c3cf802b035e348436386c50cc2415c18182ed168e248c00b87a10f1a1cc45f9819f0e2a18341f78b451d16038c4b48f0d015200dc4a5811d079a336404f832906e21ddc47588ef10d21fe41a1889109fa09ac09e83a5091902a615b80a9069620a447587471e12259a071cf0d15c62ae45178a9d13aa07bc158402b8cc2064c00a879f0056074c176842b01c6339c5f98e15084e0f8c21281e70a9e012c3048259030a056a071c79f03261cc423f402b832611f4213819308fa0f8c60f86610c121cc45f981e900e206fc0ad860d0f261e3420184930f3e17f43d082950c26038c6c1830305320a6c4ad8191069e00ac22382b1145a10a454d434f987a16641888151021a12241a7447d8cc2062c23e805681c71e7c33081930926153c00a87a1183e18240ad8731015e2fcc0f4807101c611c2249c3f7083e307c02b448d93862a3c5f58a4e8913122450f89e514a2299c4e2837f18d512262da850310e20d0c40688eb0ab212244338a1b0af628b2244ca5f0af62932223ca771d6a28bc54e89d504c631aa214ca7513a627cc7b88c6a841b1bc4155405780ae062a0c9c48d0cc206f448789730f421e4c3cf80970136064c0ad805f0c120fec24e820d08ba1bfc380842911f108360e982ed0a9e0a84238895f06d5064e3cf87930cc206f427983cd091a1e3466c809b012e243c3d0805b0326062c317848909261b64380873103d21824176895f172e0e0c1fe82a106e2414419a83110ef223bc47888910f92179c1068747149a05fc4e0420d93a627cc52f8d3f148d064e3cf87930cc206f42798599091a1e3404e809b012e243c3d08403088e1284313847103223c340a88353041a0a8c176819288e30c0c20883930a1108362cc81911e1a054414c8b870a9e01dc0f38193856e064c5718a61157228bc54e820d13a9064e3a38192888f100c3cf87930cc206f427983cd091a1e3466c809d0136025c487807300e210a48288f0d08e207a40e982ed172e111c150837102160cd435083110eee23ac474834311be140c3b38a9a88e31e7c8288f0d0f260f342cc878d19b219843d0862b169a1cc46908609088e11c46c1829902a205cc7b485e7111a22241a18b69027a219c18844a18c560cbc380800c8927062c37f82d4891b198427781bc89070cf43b3432986a60ca20fcc77511d623bc434889109fa293453d89c102fe07e223fc6610c121c0437f8d9712e60f8c1fb83f9002218bc025805f03d2074c1768f49090613b423f448381a6120a244c79312d106160698185090702bc080447f87ee153a23ec7311b2d11c63cf81d314421d8418189c7151e1e3455c82fd14a60dfc16186d90eea23ac4148b2888bb18ac39d814703d105be433837f02de23aa228ca210b4e287a226cc731f721dd2221cea51be230fa21cc0c10a3e218a1e9cbfb07a6342a21ac857104621ca20cc1b700bd10360ef866882f710242068b06818b15e40bd408d89b212bc2f083430af215d459f896b032e08ec1ef8555163a1f5c66a88510f72106404680c48863389454343db95662abc6028ab887ab29fc550857315590f3e2768c61053d0f364d28aa9156e15cc54443c588a2012a1cec66708550df6319890b0a96074a1bdcba911ca31ca1bac87111d214144b18bb51aca02d45158371170229721b6c4a30b350cce20f83f708c10c8e02f8b9318f50c365448a9b155215cc3e5430594f2147453d428b8bae00842ee427d8042043a138ca87154e2a644318c071399083e13e83751afd042e32e860881eb298456e8a8b015e027c4fa8ab905161eb47ec8ac5041e09c407a858115c62e4c085420f882201444d540f59572298456e80af13ea021420887ab041e2e4c1f780f485171eb4545907d0072298404f89f520a209c65458ab9155615cc66c8f27153a2b7453b827117ca0fbc7d9888c84e32b7432a8ab915162aac66c857304222c4212bc2cb03922cd45f44225835e0ee42ef8085159e19c4335860314ee2b74545810b1d9a087e2ef8a9d19b22f02108c2870caa177c32d860d0c12068c3508b89117a230c067889103e62f9c4ea827f19b1083e042865b041e1832085ca8b0bbe15cc55582110f5903d60f8804b01ea29dc54585df077204ec0858211810a196c305820f835e040a085c3b90bbe04ec32a84d90216) (ReplayFast.packedGroup 6 0x164c67788eb17aa350c3908f7281a71e1403d83550ed200e47378223033a092400c81bd029a034c150875b040b0f9c30441bd8162017c15086b509461d6c30440d380b2053435a407b86aa0c0c15080ab053e038405780f5033a0064124805f0f2a1e5c3c2807b01a606f466c820700e208cc58784790d2e1b643b9835506060a8405780e1015603d414f819d04921e5c3c2807b040e01c41198b0f0032017c41c84a300e61e4c23c86970e3608443ac86090f2a266c1aa8303054202bc07080ab01ea0a7c0ce82490f2e1e1403d820700e208cc587801900be20e425180730f2611e434b871b04221d6430485710f2a06f466c82d5040a4062108cdeb170e1122103c12f15620ed4196401980de01b40358018837b0c0c15080ab01c2150c276806f00d6176c77f40d38f0a0d54181829f01c20a8405780ab01ea067476680d281eb0d540de40d38f0a0d5454580d30f2e1e14530879515721e4c1aa8303054202ac05780e1053e03d458788391cde166c25184490c12196c112407b8f261e143cb879506aa0c0c15080ab015e038414f82a904da0674124826900be01ec5458ab91556298456e857301a611244fa8b9307f21f9430482110449034e7e7907c80f70d5418182a1015e0a7c07080ab04da092402f819d04d21e543c2820719b2093c069844900f608cc5878f5908f21a5c36c8325065a0dc43bd4325928600cc097426d86aa38d419883a1025d034e1aa8303054202ac05780e1053e241c7e781af036e2e4c134883907f21264304865b1c5e034c097832d08aa0dc42de8696849f0c0c1aa80e10f2a0a7c15080ab040e1e1466c8793015e027c47588ef10d20d0c448824f120e41447e781af17260e0c134883907f215c4304865b0b3a3f2471784fd016a09b42828be714c9093e3ca899b0f264064181835501c21e5415080ab040e1e1466c824f040a0b5653d874b1541093e3ca80e107aa093c3a58a7a849f1e5407083d50f26093c2b9837d0c9609ce2e48a62849f169c1aa8303054202ac05781f30f261e5413985710ae620e43508b0f069a2a0c16a824f1bb6082447682871846278439385c90ad50b56070857306aa0c0c15080af0ae220e45878a830f260d3405581f30f0a1e5c72b837f11d2217c4538ea110b63a3c65742738b4e0d5418182a1015602bc14f80e103e61e5c102886704e624541b88dd91c6a2e944068449025e222c2e4803317ca2862139c24f04e6081c0c942738b4e1d2c68242078606081a127c30314f2286c103c3cf07b10816477889111d220341aa8303054202bc14f87930f0a1e5c3ca8559021a0cc4558832d0892067412482331eb2017c251849f040e179426c824f0a960812127c56b0e9629aa103c3030a22081461e827f03fe081c1ec902507690816023846683e71e5c81141bd9d2238d20c6c2331c6904264458889101a2da46ec40838976289a03ccb930c063fca02ac1f30fb2348a026c17f0a6a17b201dc27f0a8612941ec80d5040a0f142874011991e29fa007c6db096d00360078011001a236c00c87410b090066007800d002200641398d90806b24742da8cf8803716d460d401980320b5470585df001e0034008818d007600d43c2898f0f2201e400d8a270ce23bba00dc01900420044007800d049e3b1c41f85a305aa382c08489af00aa152c43d88db12c21d3c192401985aa382c007800d0022063400c8ecf009a020c371824f0bbe3b3c006800f0022063416a8e0b009a020c76385ad021200ec01a801b0ee618cc4758a270686152c271887b175e385a026c6650379006e1278ec71d9e16b43b988eb17aa093c76387a70b5a003c00680110212013400d877316ba23ac1a185050c362cc427188d0864b23445a68d4085ab093c763800f001a00440c6801905aa020c31f83251d9e1b8c22d4325801e0034008818d00320b5404184d9049e177c7638109004220fc2d18873068622342f2894d1b65093e1c0875909c6385c1c0853d1b22150c43d853f1c16003c008800d11b6063400c810905aa020c096883f0ae6093c5c282d108520c9403c424f801e004400688db06de063401a824f064b1e5c192436f8eba0e0216ac00d001e004401d82d506dd138e4d78055169a2e2a1c0c00f00220034271838111b5138e008800d001e13ac01d89af0a1e176c139c53111b5078e2d18c08831b003c008800d11b61e4c192410984e614440078011001a00ec01a89af00aa236c0f18ec70a26145428c8d911c1621ec27180190a6604247ef8173031a263449a841100f2385c096878f170a0a1c41f8ecf059616d41bf886719ee0f22299c00f001a004413988db03c63b1c28c887b060639fa296c5b517c5138e33b84e283c709cc29681e30f3e0044288800d001e09cc2758eff0f1a176a296c0110a2200340078273007600d438e852d0a6636442938e0b0eb6289a299c011001a003c139852d0a66382c297887b060616dc6a0453380221444006800f04e63bfc01d80350eb617cc232452d84e614b4298c795064914b60088511001a003c13984eb1dfe00d44d78d910bb614ac3c88d6b10f514a6371887c844f01641138da28a432adc1e682588a1314ec5e144f18e822bc43628caa89ab289c25e8464899330dc0ad87aa898b1aa46c044a586062fec68581610725128667384279a2618ba06dcaff084e))) (q (q (ReplayFast.packedGroup 6 0x1a5c56b4107843e15cc555408595163e7c545879515721e5c1808c87153a0064289810719b2021449280270085041e1808c870f2e006433d85c90926065483e40158a96011c33d810709b600544ca8073085a289a013c15b082219ec5c68ec903be39140b581b10766009c13b83590c5905f6096857112b2264448d8a7b150a298c53f8a811ff200643ca87970f0a089451a8a7d0ad6293454586e3102e3f4c47685e9184605e40be8254844b1e543c28a7d0b4e2a2a037c06f14f9088e2d18224841b281c1068223003209363c28a128447243c61b420d841a1e5c5c88c7f186d08363b880e1049a08342d38223140509363b8822313f508363b8820d044700643d5420d941a09344448b6910ce27dc3b987771a720dc425f410981c215c42cc8019041a1e4c3c2876d044627fc5068a05140627ec50985a7021209365f389fd0b922fb44db42238e9e093407085990f0a1e4c106857112b2264448d8a4d14fa29ec5428a8b0b4e088c18589db0a8641fc531856b19a237ac3198a7f15021b8c40b85e90ee605e40be88ed184609564428638844729f40708a7b0b321e145458793150a0834526824d0eda15c412a89c105b229f40bf85a7123626444ac8ed112ee14fc26b84d1130e286c1bf8e5702de23c405e87c91996088c1e4425581c2042453d424d81c216643b68785041a00642b88cd9049a3c347d082690e9e293453e8a7b04aa2702134cf0d136e281450189fb04ab05fc08485e6849b03842cc878519b21e4c10680190ae20c2c12689ff141a281450189fb1402284c289824f1cae376c48a89f71a720dc463b424f91d623bc1a188910a0a2f942f380b5133e27f2124c68319b22a3c54e8a6508ae2f34124424d81c216643c28cd90f2615c412685c90e9e2a14112839d1501093607085990f0a33643c9820d0ae21d3c5268a7d14f62a1450d8a791516395c477889117ca09ca124cbe7152d08ce41388711f62317a112ca6314f629f453c8c3d1ba2301c5ed422386823682108c4d90099083607087970b31081e0a1805e83ff2a2c53e8a7b0ad60a0a0f9c2ed20ae06d40f78e2f03a6143406f41ef85da38bc038816b06c107ae276806a83bb08bc198419d8a2e07ac0ce812b09de13b40358f570cba25147718b9f03ba0c3a095c12b1f5907ae28b8423033b0e544e88a870a5e29ca0cdcac5155a169c550416794e6145476d406f8ad61792036c79700da197c7ab406d8f2e0bcc036879b06be0be4721867f0da501b63cb86cb1ead01ae035806f00da003209cccd7177e083208fc7010dfe003208ec2eb1a15046636287ba81eb066c0f440db823e036c0ef8aff167605ac15f40d38ce610aa058c5b51b11024e6e38a8480f726ac56e401980f6006404b80d280f7024c30980b10032004c3c987850f2e1e5403d83551f9e012407a811915620cb402c8d4d0d76004c7e781eb002a025c04d82a1169a1d6c3ae83b50c1201cc253891e8233027400c40f589de006202cc35506623f8402c80f481270064277809281eb0174126859b1071034e058801900261e541aa86b500ba01642cd85688127024c0c9807b13861e5c52780b1151a1e4c54b8795151e1e1466c801906aa3f3c4f18f0d14f215cc04e848d065a22541b88f4681271e543c280b119b200643cb807b06aa034c0498a51013a025c19682a106e20bb448a8b590279024e1aa80190126025c150409386aa01ec3ca87970f0a00640588cd901a6022c3c9831305da024c1b8809d1749034e55c8aab14c2275428f8a8b012e15cc1508c0905da28ba058c7850071024e7868093153e271c0f78a208127024c4e28a7b1936287a049c91511d623a447788f10686203444887c90a06141405a809313822a1464c8a811d46286c5c689e0812738342b989cd075a15642ab85e7095e04641ef817f1002273c4298dd1083500663c987850f2a01ec1aa80d3107203840ce81f301ea0a7c15080b11cbe0ec4198832d0d2608bc34a844906e2006408e83a1012613b41f58d930baa132c0df81ff03be133409c8acf15462a046a98167155d04e666c81391fb6081c5528ab3150a059e0b38914840f1b8c61d877b14fe2ab4550816791de22444e64139952e2a7461d8a90823b038409c875909da0fac314811c82730844276811d8326047466c8f0d0446059c5178a8b155604e44ea416782ce081a111c9c71442325c1ed420794f62a1450d8c990dc600d20b3c4331936421a08ec9cb02ce2b3a07ac19d01c2034c41c87930f0a1e5c3ca807b06aa0b0c18082ed00061d6c3ae80f5054a1f3404f8e5f07620cc45588693045e07a4315801909da0f9c25c811d0779059e5498a81144a326c557411d99b20a5c78688eb0ff20d0c807874b1f9103d61aa8255089206ec71a8331023a03d400b816700b60ec41da869f00ea12020cec355040e0a843ae819c840f034c41c86cd0d760d547e780e10d421e4c3c287970f2a01ec04f8e5f06620cb47f0821506e2005c4a281af033e1d6c3068b4507de13d45a581bd03f2298456e8ad713ea0f5c345867d001d07e62af877511d223b44538c230d16137427241bd93962b3c5518a81155e157c295857303f1067603d83551f9e012406988390d76038435087930f0a1e5c3ca82a112120bb43ad81af0c0e006427683eb1e1a3364250846312a61d7c4a8855f06c6) (ReplayFast.packedGroup 6 0x89400981710f261e542b58a7d0f2e293454287851516246c4c88959137e30f40be89e100960a1c0d4865b14fe281c00c84a5146a22dc4b38a1b11d223b447882cb17c6203461187c9038a202c591890b0e5a1cbc37486ab00fe2c120d4c27f04a2281a0bec667134d05c63c987950ad6298c53e8797149a2a143c28a8b025a2a0453d86e30c7e08941328773102e278447688ef1846224442e87270d42036428889bf185e281c0be88b081b315ac5318a7d150a246c4c8895900de17ac68885790a01004e1108171002604b453d8a8101b2281c0d489e10f0a2a2c132ca630c8e1e4c3cb8795044a2a142b58a4d050e14a20d4ca630d821e543398a7d0c12182c65a83ef07f206a43c986d900d62a142b584ef0c7e161c53c40d98442298c0b88013025a29ec5408485123626444ac80190f2e1e5451a8a4d14fa036450d822b0f0a2a2c2d3896711d623a447688f117aa2034611880b0f262a142b5863f0dc631a43968241102e32342048da10f6605e400580c30f61069e6b9821081b305c43ca879700320884009812d14f62a0406c89e10f0a298c32382ed14fa293451a8a8b06f22e6c28d88eb14f200ec4e089bf1c0a00fc0bf82df0346008a06cc05d02e21b0400c825d05da1e5453e8797149a28d41108013025a243c3c98a7f0f0a036403584f5034e0b2470240d9950a04b453d8a811516169c1bc8f83187603645e24221802605c402d805d0302281c11086c10f2e293400c8a3514fe04b453d8a8104ca416c24c84790ede1e143c9822505322a2c5428fd30ec20de4475853f0a9613d461d8829013606fc5a6908e84cb05c402d805d0302281c13283010b923812132c01302e2016c02e8181140e08843ca8a7d0f2e293400c8a35025a29ec54089e104ca286c62a882911d6395c136c7851515099617681d30a963a0a110c6c10f2a29f400c8a350f2e01742178a81090a18cc33d8677150a07ec12e82210cf6006402d805d03021b0482d84491cc211d46d18d8f0f0a3d34132425d802e0fb43f841fb949a2784143891b1322286c799822b18aa0b2c47d882b10520ce419d8b95108a2c740fd8ea31ccd088633d812d05da0a8c7418097104213d20c0c671064505c679286bd02e20fec338860882e33c9461b86bd087a2784009812d14f62a0402e805b12b2298c3238171199a183c335849707f22a141108a7d079a15ac1368a8b0dc6169c3b988170bd223ac47488ed11de2f544068c231122186c2ac8dfd10ba107412e813302aa0602136ca81087a278434e8ff104da0c0c14f82a3012e01ac463879106d509b653189c1137e381416182fd08522932110cf25002630dc35e843d02e233343358a8514c640dc54089e10c8e30dc0968a7b0dc6088453c87a3149a06ec3ba88eb17aa186c0df8f3305da0f6474141bb986e0dc41bf8f6905da3eea0b8cf25186e06bc53186bd087a2784009812d14f62a040b8866b150a06ec36c86e3151624a434b847900d606c404d8a79169a103c50d8b5511421e3c3f3887314f909ae2d385571c461dca110c72117be376a0ddcf25186e004c35e8a63035e2a0421e89e10c8e04b453d81b114f21c84450889f0fce23b44398a7d0f1e376c54541719e4a30dc0d781a300262a0435e843d13c2298c323812d14f6182424b83f900d632d482d84ef125205c436c834914f2026c5a68a4d0376286c12b8a8b050e1bdc54241bb881e16d46198511107a148a0b8cc371e4a06bc35e860907f201ac24b8013150210f44f08647196a416c27789290db229e404e809b012e2d34207832d0542286c1b882c31885004e0098c371e4a1af432d843d0c12182c1fd849707f206bc0358cb520b608842778707001a33ac4af80f48027017402d86c102e2196c65a86090646182c36c8705092e0fe436487971516389c34e8013149a01ac47e89ff09de0e746758a1b037e0b141ab41718d82017402d8a0700321e5c3ca8a35149a29f40098469093211e423a847b0ede29ec3c28793066a08945458a851aca0de447588e911de23c41368829100e22443e4810d063208546d18709001a09cc0d8806b0baa026c04b817105460b0c176830304d505c653e8a3503760a645c68deb075e423c2888171124a05cc7bf85ea84e72a145268c1504e606840d389e1062e0a1c49083d9143509ce31181d904fe0c5a009c6c10f2e293400c8a3500ba016c3f8905b0d3a1a5c00987cd042a1b64382833515160de43ff877484db0c6c2ae82558fd620d2122c32f0c5e33ac7b3824480770bdc68583d916f600ea10fc013173e3854263871883db06bc1af81b70ede15c448185e5036233620f5c6350dca2c5439341df8d32130c34e41b189de07aa0b5c1a103da196c5c3860b06062e4c1c8414780860bb403e405593ea284c00c8a4913aa14ac02a804305da01f4042ca61050e05fc29585df155633642f3888b112a20343e4855912020c547514043953a00642ef804280ab284c38e85df00aa29dc0428665082214fc211804909aa18a202aca1300aa09fc32d907c80ab149c26c842f14c201144ea8211111a223c0678859184641f45098a610e3a196c02a89f503060c040da86cd0426051c1474055850e195462086a100a9010e249804319b1056e32a8a61050e2a7426c85a30ae62734445888f101a308c3968c410d421b642ab84690d0a)) (q (ReplayFast.packedGroup 6 0x26844e0879f150a07a45408247037e231c61581b10db229e48018774848f0dfc3f9852d0db235a453c41e994363ccc19b413981b207740a88545001630dc79286710f462934544833d03a60c4c50d89a115161e7c54288fb050e39f4054ca81027221040df8b69015230aa0eec00b1e4a30dc009830303d2106414f4151801630dc7928fcf13c203643cf8a851382298c0a880e114f6091c54581dd034606bc0d88a791b1616d42918655186e1fa460b88151ed22da4176891505420dc447b41dd81b21e7c0058151048e2a2c61b8f25053e0a9466982ed1cbe025c5268a1b03ba01ac1bf81b107ce34647c142478f1e03620a8c0d9146a40dc06c879f150a298c0058c371e4a3f3c4f086551382004c12381a309220542123ca891b1607ae32a82df050e0cf41bc8b9d0fd105460058c371e4a3f3c4f0829f0c1e183417682fd0d42196c5268c9506f503660058f25002605443928491001630dc0098f2501b206dc02f81af02a21c940f4802b025a29ec54081b514fa0fdc03580ad05420b0c1768f3305450546009800b186e3c9406c81b700be06bc0da81e913820544338865b03d505460058c3700263c9406c81b700be07a44e08277035e06d40a88a3500c20a84056824703d62e1c148c1b10a9d07ae4f08a8514c629f40968a8103d629ea123c00b1e4a30dc0d7806b036a01244e089e114fa004c14b8bef025a2a040f98a7b1e66286c168824682a3002c7928c3701b206d400981b700be07a402489c1150a27840d78a7d01c229ec2cc815100d60a4414b8a8103e63ccc50d82d1054706c4123ca1b138229e41238bc908710a5e199841f09ce12f46734291938229f40058f25186e0a4427683eb0a9e074c250429194c6038453d89e1150210d42768a7884ef004c0058c371e4a03640db805f035e2a24350876504ee182414880e10b3205441f3806a82a307a4056812105420cb40a882fd20950a460db805f035e18240f48a85036a278451a829107fa01ac05682a105da0bf450d8a4d1a8a23ec540842309410a461f2905a84ef002c0098c371e4a03640db805f036a27840d786710cb604b45408a7b14c62a1453e81e9138207ae21a81b114f107a6181835c81b3002c792801302e20364350860f07ce30d20d9c791151505c63598cf281b3002c61b8a8501b228d4030829e81fb19cc0b18cd10c1a116402240d994fa002c7928c370026038466989131c56252c1e68a4d1382397c16182ed06020cb455881dd143627841b881e91d462114424882911220ab4593821119322a0405fcb4b14c5018617682fd1512293419e8a1b06262a1453e830113c20a4447d8ca515020084264404d817a3682005c0130f0a1e4c3cb879515162a14526804d00161b643718a810cca35a431586290806107c0308a071abe0fd435d81b302e2022434c406194fa29e42d68019082228d478687c51ac9002e026879514fa1e5c5268793150a1e14545891b1322256403086a1161e1aec0988a7f140e006451a8c1d11d623b4478882917aa308c3e4802718ea04b454089e114f62f7431a81eb060208940df8729110a321c13d8da114f203f40bc800b017e2702030c04d0f2e29343c98a850f0a2a2c3ca806104ee00e451a8c1d01b2032c503427780c218cc026878515161e540098a7b044a1dcc06c8a0707ea182413b83f70d4605c403a84c31c91036647887c911d220344758829009a1e5453e8793150a1e5c3c28019057e009c53f863515010186026879514fa1e5c5268793150a1e145458013123626444ac80d909a2135c14b8019116228d42b88c1d11d623a447688f110522f544068c230f920afc53f8027025a2a040308a7b044a202c2ac82a3022e04541ef8da10d5a072a013ca8b149a28d41bc841113823a8c4f08301004e321c84742bf802622c42b88019009a19c41fa832120b629ec23482a3844a155a14bc7950f262a1402687970f0a2a2c0098a070ce20fd430483f702e2032c51a417184ee038474384811a9a130c0848db481b301343cb8a4d0f262a143c28a8b0f2a004c06c8a0713fe19c41fa860907ee05c413b80cb08ee1204141c0391469032e4ff8a4d06f2307447887c91ace032c82289e084ef1a7482d88fd1d0e04246a64171809a1e5453e8797149a1e4c54287851516004c0968a8114f608943b988eb11da23bc4788bd5184622443e4861b0e5a06fc13d828713c203f44e08d5d12ee28d42b88e871a99036653e8019116228d42b88c1d11da23bc61188910e5a0a1c4f08301190e29e44968511176501363ca8a7d0f2e29343c98a850f0a2a2c0098a630ad605c41288a7f140e192c00c8a3501b229ec13b88b1009a40c44df8c3d0db205f411089e084ef036453d878515161e5c52680130f2a05c41288a07003228d41bc80070f262a145318a7f0c9615ac53e86a104ee278462088b916d22ed42758a7884ef199c750810284e7300c60e404d803228d43ca8a7d0f2e29343c98a850f0a2a2c458857120621b6460e822111de27844488667009a24b45ba89c10a8629e2110cdfd11ca307206cc0130f2a05c4128822101b1094632d86c907ea1aec00c8e870c121dbc7c781091ac1036611287930f2a15ac5318a7d0f2e29345428785151629fc503864b0032001c51a8d6511da23bc611889100de15c43b786a117121c9c37480d88443) (q (ReplayFast.packedGroup 6 0x2a2453e854f0d4a16b4217868b0d12140c5d785051ed202d405d8bd9000a087451a40db97222a1a062ca87172213fc543800b1506023454586dd0772004c309899112b2196c3d18a7d018a30dc54482fd04fe1a945f789c1008a26fc5318f7f021200e451a806f0b6616c40b888bd117221645b48b0b070e3da407580db10aa278432a83dc82e31b7468a872b117e2782037cf7f14c61a9453e86dd0e3a246c4c88ba711d223b447788a7184622443458d150e5601bc269821b04760a22084ca8b14fa1c7453d81ff0b4e32f444440c58f2e2a1a046c791150d004e54380c502e206cc3d18a7d1502004c4f08109150a19040968a7b00162a0c2d38ea51e660bc40e18bef0119070e0058a810212024c541801313c22a143d18a7d0c8204b453d85a71d4a3ccc0df8a790f2e023461b8383169a02d401a4171950e03143d18a7d021204b453d800b14c62a145408a830f2e1e445448a8b18b6169c1b488b8818b2a1c0848a8500262784540800b150629340628a1b15de228c5ea882f117a03645458a85149a0a1c540864101262a0c6be8dd2818b2a1c00989e102122a145268287150219040058093025a2a0c062878f02e230dc54483cd05da1a946be82b3117a28d45ea83f3031f06fc58d4171950e1e14062416f811e2462062c01313c204245428a4d050e2a04320800b012604b453d8a831516031445e88eb1afa2e9c54485a70f2a29f2062c01313c204245428a4d050e2a2c540864100162a0c5ea8b1b037e05c45fc8403018a05ba0b8ca81002627840848a850c82002c0498a83186e2a246c78d7d06e222e45b48f8a82df04240468a810026278454286410016024c0968a7b1506099411289110ce22e9c75788ed08ca308c7cd40c59502004c4f08109150a19040058a8317aa3ba41a18a4d15160a1c049812d14f6246c4ac851102de29f43d585a704ca2e9c104854b0a7e23b447786a9138229e46118891018a16fc0c74109802604b453d8a8100162a0c3c9878d0f421e7c61b8f2515161b0c5268a7d079a19ac2d38c8b11d623bc414889101b2074c176851120ae179c717817f016a270401a827f14f103664f08a1b1e660e3a009c0131e4a1e4c046ca8114fe2a1431a800b0022024c7928a07003228d40968a7b1506246c4c889590f0a1e5c3ca8225151629347e98a7d088608241bc827311d623a4140874d101a229c59f808d124d004e0968a7b1502002c541891b13222564009847f02122a14049816f14fa03643db87970f2228d461b8a89079a2a2c0da86a50b4e1fbc66f833511ba1d9a0b7c5110a8a1e3c29e8a631516006c53c40d9949a002c540810901262a14009847f0a220bd40968a7b150629f406c8785044a2a2c5d388ef11e222443e4816f02e23a940df81c314f200d405a8b7e838729f4339812d14f62a045f789a70ad627040bf81c282e327fc48d89590c7e0cfc3278051138105be17a86731c85036600982f50ce60362084c01305ea19cc3c980d99c8630da009c013186e1e4c06c801313fe30dc50d812d14f61e5c526879502e2004c61b89ff01b22a143cb8a4d0f2a29f450d82c500162a04049812d14f62a0c48d899112b227040bf8785044a3e84065884d02de0dfc51a88e911e202f44258109114e1f2419a83411c360f243b78da10d4211f20b8c30b13b600543c28225016a05bc54540d9802630dc0058a8314c603640b8879514fa26fc3cb8a4d150227040968a7b14fa15ac0bf826d0387169c312417180261ea209cc793150903660098c37143619cc540830b20fe29e42078673061641fc53c800b19a21e5c3c985110a921e14526809314fa126c5454013943619cc1808163036a334406c8045002603b607f82a681b30c040da867302c6011c07e40138ce6011400980a9800e1b2c21e401384fe29e4531812d14f62a040058a8300261e7c3c68a7d151621cc5ac80ec802709fc53c8a631502002c5418a8501260b6c0e1878f0f46227c5458a4d11da0f02005c00b186e3c9448780a914c6004c0058c3701b20d4451a835b1e4a278409c865b005605c47b482ed1c52068c0ee80210e0a18a431583e91d6507765428a4d15122a2c3d581eb1ca227020b8c00b186e004c06c835b15123c9409c802b150a27845268351146a0b2c73e8845108220a45b48c53037e30ac36c8705183a2a2a09cca8113c204e4054800b186e004c06c835b149a0d4451a83351e4a12440d88725035e183c542814b11f60bb47b441398152298c4f08a81025a29ec0058c37002603641ad8a4d06a228d47928a79081e34247b482ed02723054717809b00d60f9c3c7872514fa0f341118a84827329e454080a914c6002c61b801301b20d6c5268351146a2a2c1bc851b1f061e7c53e40a98026002c61b8f2501b20d6c1a88a35121e27843388a4d066a2a2482889c1015229f409c8bef14f23c340a8802b0f1a04b45458cd9057105464e08a4d14fa05fc18b87ab109200844488a7b079a1f2a09cc013001630dc06c8351146a3c9414c81710c161a8403040a9801630dc00980d906b629347928351146a243c4f0905113820b7c3388a890a8a1e3c0e98a8b006e286c3cf8a85050e39f40f480a881b3002c7928c3701b207740a885450732278406c800b1e4a07740a886710a8a1e3c09c8a3501c229ec61b87a3149a074c50d8a8b06fe) (ReplayFast.packedGroup 6 0xa3c2c540cb877200440058e5500c30044542800b0ea63d5c6558bf500c2197c4f080cb066a0d541af8367146a29343c48a8b06f234344218841100e2da418c8c1d042a1b646d1834c8197002c3a98f5700c2197c4f0865d002232ac5fa879d149a1e24545806f0ede31940db860f01770f9c48f4061801632ac03089e10f12002c5fa8cab0ea63d5c0c1806d149a1b2c0da8ead14360b3c0088a850d762a0c3508a8b069a0dfc3f98ded037e23ac4748829114e37143458215036a13a40d081b1193101860058cab17ea1d4c7ab808d18ca01843ce8a4c811b1b3484640618022002c655806100de1e24545406f801632ac3a98f570d762a0c3508a850ca62fd41a68ba9117622e44538b690d1630743ba82151f4e28d2030c01100161d4c7ab8cab17ea18243c488391516015e51a876f06f22a140058cab17ea0cd40038d0d092e210c420880716d20c6460e82150db21a6c1a64011801632ac3cc800b197229345fa8cab0ea63d5c08c89e105c21964362860b035e068c304801100ae298c64e8c0f11962da4030818b0c5e1b6437e811f037e2a2c29c877513820dc4019406180162fd465587531eae04644f08a7d14c60b8464e8c0f11962da446988190cae0fbc362840307c610fc035891f007e1e1c41c89c1151628d417580ab01a22e6c75d84eb14f5015e0058bf5002229f465c8a4d0ea63d5c32c8cab0d8a182c0d7860912e6046410583f7064634ec53d806b015a1e1c1508a8b05d6169c0ce89c1009205fc02b80130686223447585e7173615c441c8a3480af02b415082eb0362154415840138806108c0304011801629f465c8a4d0ea63d5c5fa865919561b1430581af023227843048a1b00ae0a6c201801108ba1e1c36c8a8b06fe1dd44758343177a004c531820b08460c12030c51d14f1004e32b847280231114779400b950e004c0058a850022098c61b4011950e04e4005c01115162a1c412801115162a1c3c7808d00222a2c0108a7b00de29340098a8700162a0c53e8061146a00645448f25079a1a9448789e1050e02ec13f841114f2298c6e886550f8d02ee5438061146a00647928013121e0044545808d00de1c7402480bb017f06c4276905f0a7e353c211870f144d02ee4e0802100320f3453e8a7b149a29e478685a31812054450d833505da2f5c72f82a080c329f40088a8b004229ec0378a4d0e3a004c543800b150602ec4e0817f017e298c3c28a891e4a0f34352848300c2238c5f7889114f23c343e540bf949a29f44e08021017e212444882110f0a0f3205fc9c1149a02fc1ce85250f0a038a05fcc711ba502ee53e808d00222a2c0108a7b00de2934543801300162a0c13f841114f21e145318a89079a1a946e88bff090502360088a8b00260e7c543402785da3df2008c06f149a004c543800b15061b7404688ed1846009c32d866714fe004463a89e0804f02ec04688f10f9223b461188eb105201bc543800b15061b743b880130f2a29f405f8a7f140e004400c802714c63dfc3258726817f2a1c00980bf00de29340058a830dba032c0be80eb14c614fc334840d16ea06fc0ea8a1a81d710bc52081b081972a1c05d8013017e1e5453e808d11e21f244768c2300de29340058a830dba27840658a1b06fe0b2c3f981bf1696298c06dc6551bf9032e4c089e10f2a29f452687710e3a27042928ea3066a0dc41bc8a3500320cac0d884ed11fa08a410f8b44817f02ec5438795002602fc50389ff14f2023447887c911d60d0c414806f149a2a1c0058a830dba29f42d680db019628d407080eb13c20a1c16b81090806107c281850b0a220e0c78680b51436305427a837f1a1e025c1e4844b1bdd042605f89ff00de293404688eb10520d0c50380db01d6278416b8a8700162a0c36e8013019628d40708a7b017629f447887c90ee21c7467383ff0c5e12f416381bf07ee0fec1238e871436014427a89c1013a367c75140eb94f229f42d68a87002617244e08f0d119e140c50d840315fd036e53c8a7d0b5a004c05f8a0713fe0234477889111da308c4758343105201bc5268a8700162a0c36e891b132225645318c3d1efe102c6ac85030bd6100c0bc862f04b606fc32a89e115fe384450d40bf94f202ec3b1808d11e21f24477889111da308c47488a711d620a40378a4d150e002c54186dd0ee2004c48d899112b20a5400c8a350f2a29f42d6802714c630f47bf840b1ab217ac0bc825b0c96195453f875113c203ac0c1821b0d421a2a05dc08d11da308c475882900de2934543800b15061b7438e8013186e2a2479286a50cb602ec53c80bf018a27044678a1b05da390c17389e114c619545d440c5860615245c340bf8ee21eaa05dca870ee201bc38e80bb0a7a1eaa05dcc37150e004c792865b04fe002c5418a890d4a02344768c2311d620a40378a4d0dba2dd40e989e1143626845d48bad0caa06fc05f408d80de2934543800b15061b740098c1d174e1dd451a837f01c2286c53d85b50b4e29e453e853d0f2a30dc792865b03a501be543800b1506023454580c514f201bc4c48c8480df2a1c00980c514f21c740468a8b0772002c54188ef112202ec18387a3187a1e5c53e8a890b5a07fc037828281772a1c6db89c111d2229c4758343150e004c06d80c514f2002c541808d15161b74309891b05fa2e1c3cb87a30a22))))) (q (q (q (ReplayFast.packedGroup 6 0x366036802114f629f40098a4d00161d4c7ab8cab00ae1b145428b9302622fd436580070d762a0c00884f10d422a0448d899112b206d4756814b14362ba417f89c102561d5c46688d31196229c611889f162611f46f281cc80db002c65587531eae015c36280130f59015e0098a4d00222a0400587531eae32ac5fa808d1b2e18244f0864500ae1e1c545879914fa01b451a8355107215c448184a314f6017c2d3814d028615f41508ba513820dc41758b8317c20362036c00b195600445408a4d17ea1d4c7ab8d9713c202343c3879915160b84322860b035e1824189837900da0c84364905b125e0fdc24084c300ea24ca036c00b151600443a98f5719562fd40368f8b116223ac1fd8bbd193a1d5a02bc00b17ea1d4c7ab8d9713c21824655808d0026047c5458a4d001632ac5fa87530f5a319441c8056823f004c526800b17ea1d4c7ab8d9713c22a1414382e100222a04322860b035e068c3048cab0f1229f408f8e011382048c50d8f3320d22c9a091c02105d606c41f38e2f01a213d208fc00b19562fd43a98f57011a1e2401080111502365c4f086450c1606bc0d1860900260dc409181b107ce13d408f809b150624a4160412386e2293454282870016004454086450ea63d5c6558bf5143608ac12b8a350db2024c1aa8839065a32d4103411f801632ac3c3800b17ea1594526801115022a1407183350195038e5268a850ea6270409582e30eae234c46b889f0f922c6c18b81bf1219032e005802114f600445408cab17ea1d4c3b787890ae229f406489c102560b8c2be87570b46234c53c889f031e3082064c0ab01770bac15040a5893a1dba050c1b513c1013e0888b17009e11bc45a86b1029d01b653e801115022a0c3768a4d00161dc46558bf50e7a1cfc3a9891b132225642b8890314f6169c3b988e9100e203445385570ab211ac0868059146a0de4405892706321a2c19c804f0f5a22d438e86b080c31a2c35481ca8027002c3a98f5717ea32ac0088a8100261e6c542835f0f162a2c3718af10ede1e7453e808d1b2e182448189e1094629ec77385a7138204ac3b982e51f51004e0058cab0f3a002c5fa8cab0ea63d5c36686cb1dce270435d801115021b140498a85150613c45c986a10256004c0da860713c20b943ab88d311962d240248bf90806308c39384cd08c215aa009ca8515060d7c79d8f87053e286c09f82f90f1624dc064401180161d4c7ab8cab17ea1cf40088a8500c229f40508a4d014a1a8435d806d0d962e4c3668a8313c2194c05d88d31196308c40c8b691dce06744e080490196038c094801300d606bc82b8f3b1f0e04fc3c583d115162e9445b8dec80272a1453e86a10d7601b44f086530d962e4c36680bb11a6308c40c8753033a270407180491196208c5b180ad0c0e1b9c08f8013084229ec39c81230132312a08fc11f08c104a61fb841f0666047e2318d790aa212f45e840e394c63dfc01f8727069e1102065c06d13c21aec54186a10cba298c68a878b151502ee4f08ee701750296065800b0ea63d5c052810b14c632ac5fa80a1149a0d7c0088a8500c229f446a88910ede1e2c2b8873915162fdc2d38a7a8197002c5fa8011150a018453e87531eae060c4f08653017632ac0508a4d014a042c64e875705a6286c37380ab015e0bbc30781af1efe0d7c3b7878b0e7206c454581ed025e3364444883716d2049c3df40a580222a1400587531eae2fd465580a1149a018405240bb8ea606745bb89c0814b060c4f0865306be29f43a9876f0f16128c54580bb0cba023402f8903029a050c53d86e70b4e286c77388ff05a606741e88757174a232c33c8a3481430044542800b00c229f43a98f5717ea246c4c8895901962a2c0108a7b014a278432982e1050e038c32e8a631efe327405087570d42234c46588d518462e5440c88231122365436c811f0c6206fc0fb81a30486183c1f78f8f08761a5c2598a830d4e04a409a857117ee17b42d48b60826b0044542806100161d4c7ab80e30cba3dfc05289e105c2194c53e8c9d0eae234c6118d9514c6028436c80cb15161a845ca828717ea32ac0108a7b1032232c411811f0c6206fc0fb81a30c1e3e3c34b8a830d0e04a435383ef087612cc12188d70f922334403891b1322256441c876f0e3e28d419a8377063a1f7c09a87b2823f100c21d851d07de29e43078119835e06c2071c00b014a27841708011150a194c0658a8b004229ec655806114fa1d4c7ab8bf501c618bc2018109035e06c453c8ae717621472084c0210c1618343658b9307c6001c5a280eb084613d2071c011150a02944f0800b0772018453e87531eae32ac5fa81bf01c6182c30686a10d962e4c050800714c60fdc075806b20ae079480340eb815a0a92071c011150a02944f0828700160b8432980610ea63d5c5fa81a3035e07dc0d88b9515ce2d6a052c0cb151600841dc80610022002c3a98f5719562fd432f8183036a023435d80a503b2038c51a8059121213a472f40e380162fd43a98f5700220ee40658a8b1956197c04680a5037e060c36581b51d5a286c1678b9302621aec54186a1183e008453d806114fa2a1448d899112b2314c413882d114e1f9c071862907c6004c5a240e38db21c3c313868b0d12386c24a821b043211b40a987e0814b06d460f865f1da63b740528711168a) (ReplayFast.packedGroup 6 0x169c036835506be28d45268d6511d62ef40498a850cde19b44f08c9d1cd5024e008800b0ea6004c13e8a7b17ea32ac0368355146a015c545835f149a0de419a803d14fa169c6b288e9100e0c6c08b8115063223c43e488eb17aa18cc5408f57123626444ac86e31a1a186430d89e104c2065c33a817b14c501b601e8a7d0016015c54580110ea6004c13e8a7b0b4e18cc5408f5719562fd40368a850dc61dcc47588e917aa203430d87ad012628d463f8f33106e04347c285710ab1024e005875300da015c01e8cab1eae004c3d683b900222a043198a8b150a1b8c53e827d14f6169c3b988eb17aa186c30c88ef112223a4453880d100e1cf43a1891b132225644058093150635342b885590aae2fdc08a811709620f7c53180310cea2782049c6e31c36021c0498097963a0e243ed883b068e0c6c08a806e812711b4209868f0aba065c58b40878d520864345406f8f661f6c67187df1076086c1a3831880c3386c30c85590aae249c08a8117096211bc030406d801600f400987531eae19b464e8a630cde278453e80571516004413e8a7b19561e6c39b8a4d0ae20b8460788cd119620345b48b9b1bb228d202bc00b19561e1c02b803d14fa00440058753002609f453d863315023d5c6558bf5123626444ac8a850f16293403681b50fde19d414f8a1b15d2298c64e82ff0eae270446988d502fe308c44f88910ff608442d285a90ae215e40e68d4d150501b60058bf519561d4c7ab8011002600f402b878b149a2a1413e8a8113c21a040368a1b1e660a1c037876f010e166c1fd84990c1e2a1414386330346095c36c86970125021e00582d3002618cc0088a8119562fd47ba8143034607dc40a8b1318aa2c9c51a8371174901be3658b930c064022036c0130022002c3a98681150a015c655803d04fa2a047ab8bf500da07844f0803d0016015c00986330ea63d5c6558bf505c20a1c03786a117261ca405d88bd025630b2037c9e100ae002c655803d14fa00443a9801304fa29ec3198f5717ea1dbc2b8806f0b360fec043829f1f2e352c1758a831382032c1b88e00810f278400582e1007a29f40088753002609f453d863315023d5c5fa891b1322068c0d781b114f22b9c7e085a3119a234c46588d5186620345ca889f104622442ac8d7b04be218c1d6816e80df15c43198f75017606bc4e081b119b615f2036c6d901261aec6a686990d2e12641f684810982166c03a8bcf010e3dd202bc00b1956004454087531eae2fd419a835506be0d941b38007146a29345c980570db21e1c54280931b461a5c04484971a96406c0da829913c223ec15d8a1a80af002c6558787001600f402b8c9d14c632ac5fa835f149a001c2428355146a0cd40088753002609f453d86331502246c4c88959150a1a042b5806d143608ac1678757119a234c4038c23113e0c6c1208619191a102458b406d80162fd43a98f57036a015c5318cab06be29341b38b930022004c13e863315020ba403689c11efa0b8c0df8b99185101b61748dbf036a02ac30783e709ea0b240354057801600f453e8cab17ea0d7c5268007090a1d4c7ab836717260d5451a8335002618cc0088a81085e19d433683fb13c22a14170828703f6015c30781a300da06fc59b406d85d60b843a983d905762b9c1b88bb90ead015e52689e105c21d4c0958eb7062d00f60058cab0f1200440058753002609f453d863315023d5c6558bf5123626444ac8a8b00da00f419a835506be28d452683790eea23ac47488f117aa201c3e4861b0c320c6c18c8117022a09840cb817b14c619d433689e11a1a2a1201eca8b0026002c3a98f5719562fd402b879d149a00f43f789e1012e1b14037409780162fd40098cab00ae1e74526803d054a0a7c17589c10fde27841618011150201b45458799150a028404b8d8481430a1c00580110ea609f453d863315023d5c6558bf5123626444ac88391a9a28d45418379183a1d3447588e911da23c45ea88a718461f247748e1b1b2a08b409b83c9095e05d201eca8b00162fd46558011150201b431987531eae068c0da8603036e18144f08c6505c220e46a68a350f322a0c1bc8c1d150a1a043a688eb11da239c1438403019e308c288872d03fa133401e845e80af002c6558011150201b4545879d00ad01b654586e30f322a1202bca1b149a0dfc00587531eae2ba4009863300222a045fa87f30eea3ccc47581b50cea2ef414f875705fe0e52009c0111502002c3a98f5719562fd448d89910026293402b86a10d761b1436584f11506024c003806d0f122a2c03789e1036a3ab40a58a1b15d20bfc4e08b4f06fe1fcc475874d029e20a41ef84b1055a0e2c05c8b0880db002c3a98f571956015c362801115021aec04984f10026293403680e3146a02841b883a301b2286c0c38f33165d02860058cab17ea1d4c7ab80e3146a004c52680570d8a2a14365800700222a0435d809315061b34350885b065a229c38988bb121212dc05040e38026293400587531eae32ac02b86c5150a2fd4365800700222a0435d8093150613c45c986a1023e0dc411581230176270407182e3077638843ab40bb815e02ea091c12b023a2b9a08fca7d0026293400587531eae32ac02b86c5150a2fd436580070d762a0c5c986a100222a0406c89e105c2003c70088bd138220a405780bb2039)) (q (ReplayFast.packedGroup 6 0x601887710f2a0064008871d00161d0478680430f2e00dc01e85ad176a23ac47788f1068622443e4802f1a6a04f42818b6b1c1a266400084030046196c673862f011a06fc13a828f00aa2f8c4dc85bf02fe318c22740558cb60b0c4a78b87036a307c10984590a9d008e0188043002200643ca8f0d0f2e00f42d68771006e2ed4475834304a604f409681911372008c18081b501f900f63b880370e3a294c1d28a3b007a20a420188eb0f5e3074027c6d919cd010e50e8797008501164748807101a229c4058557010e386c23680968087006451b8031070a00443ca8a8f13863c343b8871d0016293c021812d0f5e336454688ef0ae622442464043803228dc1c2865b00862a5435d83f50642182482d84770d45010e166817f0dba37b43f988f1037e1f2475183c913c609ec1808b6e80631e54008800b0e9e00c432d804308560e0c3cb87851572011402a8573028e2aaa022c65b08561e144fa8797055201443f2815b06962aaa021c0310cb61e54008800b0f2e1e1455c8f2700860c0c828905714ee01044fa815b02062aaa020c1b503062e4c3b58ff2807b271c1d28a21105a03040eb40318f2a00440058031025a1e5c3c28ab91e4e2b3c083804320a229da018c12d0f2a004438e803d0ce606d40ca83f50f0a00c453b863f159d00f63cb82a9025a1e5400c801100161e145248ab913ea2aac56781070ae61f9404289d480633364588402b89f603ca014cb330fd1008e4a7824a8023002c3a3874100222b6456d902100161d1c0088adb0e822b642ef8023005600a4552402b804213ac19340298b4e00c2011c01100161d1c56d874115b21e5c011800b0e96004455f874f141a1d0456c874715b6273c295802b0cb604b45528573003200a4521402b8016004401189cf0a561d1c56d874f141a1d0456c8019148600ac0968aa50ae61e5c014c02900631e1456e402b80161d2c0088abf0e9e28343a08ad90056008c2ef8031128a0a443b0403180161d2c0088abf0e822b64011802b008a29c44e7852b0bbe1d1c56d874f141a006452182c305fa0bb41808a5b145227bc16e803f152e02fc52d817f0a561d1c56d874f141a1d0456c801914862b740148d6509f223ac3fc80f68057002c0088023139e14ac2ef874715b61d3c506874115b20064521874b157e1e1456e802b0f2e296c0148d6502fe15cc47588ef154a0d0c44885eb099a00c400182ed17e233a2018c945020500ae008800b0e822b643a78a0d0e8e2b6c01189cf0a561e140968aa50ae6273c00c8a4315ba1e5c014ca5b1c7a3592011c5df0022002c3a38adb0e9e28343a08ad90032290c3a58abf0f2e1e1452d8add1aca23ac4148343004609fc54b85130a0a140c05a9051080609fc54b830320ae1e143cb80191e5e2e1c673862f011a09d414786c907fe01cc1d98b970942060c0da82130ed603b2011c65b0ce219cc5648a7113ce265c01d8a968023002c3a58741002206ac560401394aa3e4c51f401180161d1c3a0801115be1e7c00587470e822b7c3d0800b0e8e1d0456f878d00161d1c0118013186e1d0456f802b025a4144290402380161d1c55b8013186e1d0456f802b025a2aa433587a103a6014452f85110a7e1e344e98a9b1e120c440bf830d111a22241a18b6901ca2472009c00b0e8e30dc3a08adf00562b34096866b14ea1e7c3d0878d156e0f341888527084a004c48782ed20ae074c52f8acd13e6191c71481a31c5e02d40148a9b0a86274c0bf803f05be008c62b4029881e146c6d28371037e0aea009c31100161d1c52f8c370e822b7c7b4825906fe09fc28d8a9a8023002c3a0874f00221e4c50740118f261b140058741002600446088aca8023184c0058741002206bc0da89f1002600a43cd879903461b14304827d0f0e002c3a08a5d00622b82014c00b0e821e6455a8d630f0e196413e866d12aa2b845658aa7086229cc23485a70a4e155c43f83431ca6007e0d88a98802700440db81b500161d0430280131596007c37a8028803f002c3a086c50f3606dc302878715c206d44f88a5d035e1e64569801f145635dc01e890311620fe4279806a807b0b2c0058741156a25c449c89a9154e10c42d38e5711d623a4414880d1d0a2eb415685570ab207140ac808f08de11b4583401f80161d0457083ef156a1d3c154810307ce06c4553843100d62a6474b8ae70116027402c8a4517360dd447588ef16f220341a1889109fa202c48e83ad0bce039c00f401380161d04362879b002206dc3c38ae1036a27c452e8799156a06bc0d18613002600f4018890309d620e4020403180161d0456986ed156a25c449c89a90e961d1c55384310b4e322c4748807101a155c2ac846b08de11b40868059148a0de44938117022a0c6401883390332013a01ec605036e06d436280290df200f419086a320b500f61aa88391a520cb4251820680531e6c3628cb516061a5c458891f12061a8c03a84df051a1cea009cae114ba28ac6bb81c905962eb43f988290dda23ac5698e57154e00a4089401180221b14336860a80231b140088f8f0c16002c3a086c500221e4c3c38ae11a422b2c3cd8a5d0f322ad44b88939135209f44aa8aa70862029456985a7066a0d546458a4511d20de467f40118d8a183a005c01100161d4c7ab8cab17ea004c319827d14f600f453e80571516) (q (ReplayFast.packedGroup 6 0x22541a187c90a0a393c751402980161d1c55b8a5f13a62a6c28c8f69056e008455483cd03c5009e00587470002297c28c801b0ce215140e9878f1ed20c44060837f119e305c41688290b6a1f9c4758aa90a0e1dd40348403009d008e000800b0e8e274c17e89450f4600043c8800b0e8e2a6c55b8f090002006c17e879106220ee400585190e8e243c4f98975135a24f4008874f00463da401388eb11d223bc1a18807114e224428185050b7e1e045b58403016a38bc5cb8bd919ce0e5c52386d909561c1c56a808700dd009e00d8671000200440058747176a1dcc1b886d90dc6363c5cb8acd03ce385406b80768047002c28c874712ea26b400880c1175e0b4443c8343105e23ac676838b16520abc3b9838d037e1b645e98acc8037243c00d8023002e040c00d800b00021d1c53a802715361454011801700222aa401480c5156e0f342d18dd1111a22241a18b690a06218c20180b50942339c5cb83710efe39a2014c00b0e8e00045548a75002227cc32a801b004e2a6c28a8023002e274c01482ed03a638a42a781a30f1e1e8c1888a5f0fd220545b488231cd2393c48e402980161d1c4f9803f0022195428a8f690942030416884030a0e21d443c88190fda00ac21f401b80161d1c0008027153629d40058747025a2aa456685150022006c188878f156e0f342d18bc0804f0164011c00100161d1c53a86330cb619cc011803100521e440058747000219cc4f9865b159a18cc52f8027102a2d24000863300161d1c32d8acd0ce627cc52f8027102a2c4c4e982df006e0bb44a281b0806f002c3a3800113e600447b48ac315de07245f482ab15aa1b641b88c790361009e005874713a60b7c01f80110fd22edc0d181bf0392009c7b4402980161d1c4e989f3025a2b34008871d06222c6401e87a314be00dc30d8be9037e3da46c782ed1d060dc40d180290ee900de0058747159a04b401e87a3006d00f6188801100161d1c55b83cd00c100de44f88ed114603bc0058747159a004438e8b19062227cc52f87e90eea068c0dd4031801600043a38a750046274c33989f30cb62b3454d84531ed20bb44a280308047002c3a380010cb604b45548acd0c6629d4008871d00462a6c28a840f006e21d41a1889f111a1c8458c878f156e0f346e8403780161d1c0968aa9194e05744c58310804719cc025865b025a00040058747159a18cc53a8011007a008c01b8f6900b61e8c3c88ab7079a0c44030c42519f9016e19a8543060619cc4f9865b159a297c47d8a4706a63fd40d881af045e231c0b582750d3100de2a183030ce6196c06a83d9023a3fd4717819f204a077c03240238606002c3a38acd00222b5401183d3006e12943c783108047002c3a38acd00222b5436d89f30e3a3da40118aef06922f5452f8189117a1e3c06d8ab6807b0c0c08c829e806f035477e402380161d1c56a89f3159a00447b48f9515de0c444518791105e2b0a001cde917cd000600880190002000c02d86330cb619cc01e812d00960c0c2a187970f2a1e142528023006e3534030836d024d01860578148806f1aec01b871d066a001c7eb8061092e04646a540618d2e1a7436c8215089a23ac47488ed1052201c61180630632264c518405b8002000c02cc0170361000e000801900221c74338905117de14fc3ca82fd00060bb4180878509d6015402b8403006e004438e81b1035e0fd465b860b0c1a0a9403d86a107de027c2af8f15037a23ac0fc8bd5042a2ce431040578106289c287807301b9015629f867117e2108c6a784bd144d00be2f3888d11162f5440688a710160182011c0110e3a002c4a980551d36157c01785730045005e00b905e807b00f43ad894480ab018c5968f888087073c05e80b902f500be3b88037005d00f60d88000805f004438e800b0abe3c5447588ed11de20a45ea8c231122018c746815f17ce00bc5f48450805f004400589eb13ca277c2d38cfc804728e45288a6704422792000c00105da008c4a2802f0cb619cc018c1ef1c5e026c06f402f80020bb401189450f2a004438e81d30a9e06547148049036e060402d8367054202b4035829703e5008e3ca80010f2e0bb40119057005e02bc0558b9300d6023430483f900bd00be176905700a236fc150804b0ed600bc7178b9702020584238402f81a20814035402380021e543cb82ed0cb619cc0118ebf03de0e4c3ac8ba2804700643ca803100020bb41c1879700a2196c339812d00460d9c5c98007053a02ac30783f9182a01aa011c77119b2004438e800b053e032403c81b7035e01ac71780b50ede09742b88dab11d60d0c2828249184d00063cb8023000241440188795149e294c525800b0a2616b43b88019006e2ed447583430a06100c18180110e96306c52b8d1720ae0104250402380621dc400c80370f2a004438e800b004604b43d78cd911d623bc4148343112200bc3388673187a3b142ce90131d1a2f9c2b989e518aa2a8a017c79500621dc4008871d003200dc3d788ed184623ac5ea8343105204b466c8001060600bc82886c90b3a157c01e81b5185e058c07f80a9054d00f6008871d12a63a340af8cf51ee500be18185110ec1008e000830300621dc43ca80190022196c2089057187a1b2402084a10806008c0818cd88047259c47588ed0686308c2818a8f14ca2a544f186dd01b5) (ReplayFast.packedGroup 6 0x283c7ab878915c20d5452283790eda0d9c19a86bb0022004c00a8a2b003627c40da82ff0082352c56580239f1e1b8c34e8c1d042a1ffa00dc335050e36f46a88841042a2da458f86d9183900560008f571e42002c3a0874f141e0d54008878915c21e7452e876d00261b241b286bb0e3a0bac00a8acb0306097400c81b100d602ac06885f8803306bc74980a307b2305200ac00b0e821d3c0008a0f05d63d5c790835500221e24570879d14ba1db400986c914e629141bc871d0c2631a4340840f15320b240d8401386aa29141bc800706ce0d9419a86bb0a8e0c8c1fd84e104ce19746a584a913e22b2c0d78299053a11e414388fb0dc601ac5158c1d01a223c408287c902e60f1a000c0011e4a1e54000800b0e96006c52a801514d6281c7928019147a2ab40118abb025a2a841ea8785158a066c5cd88eb11de20a41a18891002627242a5802713ba19ec4ed80470326144c6538ca31399009e005874b0002281c792801900362ab4011812d07aa004400a8a6b0f0a2b140cd801313922a8451e8a55173623a44068559022e04544758bd515761c74399899d125600ec2e4837d032627a430d86f30281004e3a5852b0025008e005874b00023c94011800b00021d2c556801514d6281c20889c90a561994792801b14aa0064008871d004e0bb40e9853f00fa3bec1ea8012804f27243328aad1446326c548853f08462ecc0248056802b002c0008f250e960054011c785158900560008f250f2a0004792800b0e96009c503801900363e4c52a8011002a064c28a840b147a26744b2892b155a3bec26c8bb5004623ac47488ed11de23c42bf85830686201c61188910f92101c2f581791b4200a419c83bf16021bac2f1402986360c6469e811b1002200c3dc82170f79009e005874b0002281c792801900363e4c00880150326154c48a88ef1122009c55683d51ba1009e0008f4e803700045c8401580023c943cb800100161d2c79280150f2a2ab200ac0110002002c3a58015158a29545038f25003228f426c8527003613ac5504023888e359200dcb9b0b4e15cc2234015927e00060008c370f0a000461b800b0e9e1e5c4fd80270022002c3a780011426008c4768c2300620054015801b136e150c61789d7105e036c32780511ade27dc161837f0fe62c9c0df8b4b1411008e018801500161d3c000802b003626dc2a18a13004628140148775170e0c244a3837f13f500c600a800b0e9e0004015801b136e150c6178a13186e004438e86d91a6e34e46a7865b035100ae005874f0002284c00a8c3700221c744788023140a00a432d802b0db234dc6a78cb504a100ae005874f0002284c0118a0511e230dc3b985a7140600e43cb84368053004438e800b0e9e04b469c8e631405006e014800b0e9e000450980150036008c50285a709d6280a014c001186e002c3a7852b004d006e3e4800b0e9e00045098015186e004438e801b140600e4034879713f63f2c3ca88ef140a2244014817f13ae17ac26c864f17de015410086688037002c3a78001186e006c2b980278f2a281200dc001186e1e5c0008c370f2a0004005874f13f6284c00a80110e3a28140bf85e7111622244068b690ab21dcc3bb8fcb021a1b6469b8d3906e2083426784010e2900560008c370022002c3a78a01002a26dc28c801b13ae008c50280270f2e1e144fd8a13050e05fc01587c900523a8c4808a0306f20cd42b9826913f100ae44a88f10bce3f2c2b980e1140500a650980390f2e27e44fd828706f235fa013ca0119ba16b40108a1280470004029401b80161d3c0008a01002a26dc28c8c3700221c743cb87950f0a27ec5028a1302fe326c2d689f701a604b469c8a03030a1dca00ac001186e002c3a7801b13ae1e5450287851426008c005874f140204b450185b500221c7469c8a09061630dc2ef8513006a306c05a864f0f2e0052011c00b0e9e0004509801b13ae0c2c3398a01186e00444928deb0f2e1e5428889fb140a16b406989f710de093c2b983291405006e005874f0002280461b801103e2006c4fb879500a2281461e864f09b219540118a130b5a306c504865b048a1e5c0f289fb0372343c14383e30c521b6443e40238002209200dc00b0e9e000461b824d00220004005874f1402006c32786550e3a008c504812d1a7202c4501402380161d3c0008a01003607c461b865b048a06fc0118549140a16b457b879713f5008e0008c3700161d3c5c3879505860c2450289fb0b5a2f8a00dc001186e002c3a786710f0a284c00d8307124a1e544fd82c3140a144c43785ad11d62f8c1a181bf16a1006e0f8801100161d3c504864100161d3c0968a0314120aa4008871d1a7216d43e18fd08003006c828800b0e8e000448789f3003600440118bef05860bf41768a5f1ed2009c3c7831106fe00a405a8dc5105223ac3ba86d90dc6353c566402986fe00440058747005220a447587770eea16843718509159900a61bf8bad164e06fc5a58acc804f006c33880230a7e00045f782ed1ed2002c3a382fd14be0b0c487804913a627cc008871d156e015402b852b02fe2b3409684030c8207241e6861d113622844518b79112203bc41785ed176e0abc26680e9028a1222011c00100161d1c4e9890f13e6004438e8a9b0a32008c52f8027156e05fc01487ab00422aa418685a3111a)))) (q (q (ReplayFast.packedGroup 6 0x3d5c0da89f1035e06dc0d1801300221c7441c8903002a29743d682870036050c02f84a309321824319800d004602744a181690f05008e1aa877d0efe34c40c6400d93e2324c34e86971cf21b64382870b15963fc4006825702ca0b04515401b8002004438e8f2100161d043a78a0f1eae004c00a87ad14ba06dc41c8903154e15c41aa81b513e206bc55a893913522e945eb8fe115620dc43bf83a7145603d40068697059612ac0d8846909320fa454c8ae702ae168c5658557101a08ca00ac00b0e8200440008f571e421d3c5078013036e20e44818aa70ae20d540da89f1035e2ad43c58ae10b4e00545d28fe106e20f443bb82a111d623bc0a68bd51122017c5f384a3093229cc30486970cba18cc36c8acb17d220dc51540158002002c3a08013156a3c843a78a0f1072240c55385a70ae2004408681430ab2017c406849911d21dcc5d386d90d2e2b4a009c00100161d04790874f141e3d5c00a8a450f3a29741aa80110f122b840098ad30dba24e44d48747004620e42c68c65154e08e40db808d0c1e0a9414f82c3003627c4143802511d223c445387c91c36009c1e181370689009e1aa82a506e235dc5d280951fc5009600587410e9e00045078f21002a29141aa8f57004620e463281b7053e163455385970f3a004c569878915c200446f684f71aee2a641758e4a80470004790800b0e821d3c5078f57002a29141aa80110f122b840098ad30dba1a8436586cd0046181c1528713174a0cc41b882151bda190c345402380023c8400587410e9e283c7ab8015148a1da45c9835500262b4c3c48ae10022008c45588ed1bda0dc45d281251f0a2a9c30684f7035e007a011c0011e423d5c5c9813100161d043a78a0f002a29143b486cd0d961a843ce8a5d06aa00443c48ae100262b4c36e893913521d1c42d868b06e208546f68bcb066223c45538f850e261f2470d860d054206d416189f1050e0f0c11e8344802b0054008800b0e8200043a78a0f1e423d5c3c48ae100262b4c36e85df004618243078633006e06d40db89f118ca37b447488ed11e2201c4538c230f92021c3ce8a5d17521a9c5d08011050e002c3a08001127226a418d83c3078e0b7c09981550fa9008e000800b0e821d3c5078f211eae1e2457086a1172604c401181b513e200d4008800b0e820004790878915c2004c56986dd0bbe24e44d48ded029e23a447688a71846021c0128ba9050e1954014872a804b000400587410a6e3c82011c0011e423d5c35080150022002c3a0874f141e1e24570801315a61b743068633006e008c60f89f11bda23b46118ba90a6d008e005874100023c8401b87891596043c55380011e423d5c5c986a10022002c3a0878915c2004c56986dd16a6053c01388e8802b002c3a080011e4200dc00a800100161d040118aa71e420fbc29b801100161d040008f210f122b840098ad30dba25c449c89a9183a053c47486a90d4e2034453868f043600ac2ae855b0b7616e4012402b8002002c3a0801315a600447908f570f122b8436e88a70d1e086c10e8971127226a438e811502222c5c3d983e10fbe100c2558413080a2b2c539865d07fd0056000800b0e82008c553802b00262b4c235846f1e42005463280110f122b8436e8971127226a401b8ded11d2201c45380870062087458b8ba1063500de3c48ae1006b0de429b403180023c845d0831880570004005874100262b4c0088f211eae1e2457086dd0d422e4c303802711d2307429b402782620004005874100262b4c235846d08de00443a78a0f1e421e2457086dd12e224e44d4880d114e021c34587b3043a086c3d88b170fbe16ec2ac84f9012202dc06189d1145602bc1db402380023c84008800b0e821d3c5078f570f122b840098ad30dba177c49c89a90f3a180452e8c1d11d623a44768829114e308c04380230d422e4c3b586070d1204c401389f1050e2ea40d686550053121c25680a6804f002c3a080011e4213ac54c8f570f3a29743a78a0f0f122b843f78a2b119e2744133901080470044005874100021d3c5078f211eae1e24570801315a61b743ce8a5d183a23c43e488e9100e23ac06783790c02005463285df12e226a4458876f1b2e182c1fd833513e2068c539816709d60c6c18c82870caa1fa454c821b078e102c0b6401580161d043a78001141e3c841b28f570d9a00543b7401b8cea0bfc71640158ae2002c3a0874f0002283c7908f57011a0d940db86cd00ba0fbc008878915c2004c56986dd0f3a29741bc8c1d11d621a4414801513e2006c32e90171fc60a9406484ef013e145c27e401b80ba124200ac633030619d47bd84ed07f9004e005874100021d3c5078f211eae1e2457080110d061aec3ce8a5d002635342c68c650b2a2a9c11c81b7011a349431980150046291400d89f10cea1242011c2b5044e130c351401b80220a1c0058741000224e44d4874b0e8e0de460e88e911da201c6118ba90e5a123c35788b30fb60cec088831a802b1b643718905159619747c740138002002c3a08f210f3a29743a78a0f0f122b84008833506aa0d9c52283790026274400a89f1050e0b7c1e188431082201c5b48319183a085436c8b1e802b002c3a080010e9e283c7908355148a0de419a8f570d7600440da81831b2e352c56586750045004e000800b0e823c843ce8a5d0e9e) (ReplayFast.packedGroup 6 0x3c843a78a0f00060d9c0028023002200345158a5d148a0dcc09880130e3a019c2188aa7156a365c30686a107de00242d285a909d228ac55a8971127226a44e8812b02fe0b34152809f09fa206c43684d70f490026005874100260004008871d1eae1d3c507806708622a9c52e8ab512e224e44d48cdf11122f9c539826713a204ac0bf8008801b1b6436d8acb0cbe042431440058002002c3a0874f141e000c7908005061e3812004c00100161d040098ab512e224e44d485e719be2222002c367015e0a92001c00100161d040098ab512e224e44d4874f141e3c847ab8011034606d40db89f1001a291400d8021154e10c4001802515322b9c2d180090c26009c515878b14ba30241b982cb003e29cc32e8323026200a45898823100a314c15685030aae0704063800480530b2c1b982871112205442089cd075a134426b807f0f9e2c1401681c503e9009e0008f2100361e2c00587410e9e00045078f570012004c55a801b00422a9c0128a990b462b9c0018431001a29140da89f1036e3c840088a5d050e007c539865d06460d9c05d89d102fe179c4458895101a1f242ac8901062a35fa00fcdd1103e036a004c00100161d040098ab50036008455380251532168c57380031e421d3c5078f57036a27c40088acb003e190467a8a73004e00245c986030c0e02ec02485510971009e00587410002009454c8acb00262ad400d8021154e168c001874f141e3d5c0da89f1002219045738c33082a105c00f8431001a29140d78971127226a4790835f0532297471780b510c621c443a8343101a227c44685591af6186c1d681170f6a071a004c00100161d04009802515ce000c54c874f141e3d5c0da89f100222b2c3208ab50036008455385a319ea29cc6198415082e100c00f84311e4206bc0d1893913521dbc3c58a5d050e009c2cd80bb13a205fc16f85e7111a033c1a181f70a0a002425a40278946127c74e82eb054238bc07c80fb08bd00960008f5700161d043a78119141d007e005874100021d3c5078f57036a27c40088acb0c82000c00d8f21001a29145158be9114620bc80b878b14b9000e0008f5700161d043a78a0f035e007c00580010e82004c55a86d91eae006c008802715a61b6c56580030e9e283c0da802501ea2f4c5398527035e3b84201802108622a9c2d18503068622346e840258006006c000800b0e82004436c802715a61b6c5658f57002600842188aa70e9e283c0da89f1035e2ad40d88a990b4600941cd83ab14ba3a2c1438a730caa3744445888f101a308c2ab868517110096000800b0e82004c55a801b00422a9c7ab874f141e06bc79080110db2009c56986db159606c454c85a315ce000c21881b513e2068c3c1878b1c2629740df802514e6197403b86290066100c4e88cbb0a0500961438a99154e195426c8dd104e2223405a80cf057a0b0c0fb400380023d5c005874100221b640138ad30db62b2c00d874f141e06bc0018a2b20720ea40f380248007002c3a080010e9e283c7ab81b513e2004479086d9004e2b4c36d8acb00361e2c52e8287002601c403a86e10dbe00842188aa7001a29140d78ab512e224e44d483730596000c05980650c6619743188a73080600a415581c10056211c4478b231afe37440668a9901163b62015c00b00021d040098ab50a4e004426c874f141e3d5c0da89f114ba0a1c36c802715a6006c0108431154e00345228971127226a461188191712131421d86a70d0a1a1c1f88b17063e09542ad402986e620ac4148c23108a2e2459186a70101000e005874100021d3c5078f57036a27c479080110db2009c56986db1596006c3c58a5d05961c740db8293002601c403a81af001a08dc0108431148a2ad43c182790b420a2c0df8d4f18a6000c539402780023c8400d802100161d040068a450e9e283c7ab81b513e206bc0db81a300221aec82d86990f1608540448c390462297403a82870d461824319802714560b2c6a883351a9a12641f48157159641ac80b4027834a00960d88e12803700340008f5700161d043a78a0f035e06dc0098ab51e420044570801b0db21b8c36e8acb15a61aec0e8905b0d322a9c21884690462169c2ab8075101a1a8c445810b17ce29ca00dc00100161d040098ab515c200343a78a0f1e423d5c00d8ad30d76074482d8aa7086211a4135401b8002002c3a08ae10036008e00080130276004200dc00100161d04009800d07720054553801b09d63c5a00dc0010026002c3a0874f141e3d5c0db8f2106be00341dc8015154e240c3b786cb1dce04ac4e88b9302621a840088ab5148a25c449c89a90e8e2e9c47588e911de0d0c40388a71122021c344868b0436006c2bf802300de16fc76d40238002004c095800b0e8212c42818eda8037179c0bb85e4802b0044000800b0e82004c55a8a4512e224e44d487470e9e15cc2d380450ee500360008f5700161d043a78a0f035e06dc0098ab51e42004438e8355001a1aec3658caf15a625bc389810d154e10c415080150f5a2b841e885a70dba216c2ac87eb11590056000800b0e823c843a78a0f1eae1e2c52e81b7035e003435d802306aa32bc5c9812100d6004c365896f08622a9c0868ad30c061a840da89f1156a00440d883eb153218a42d18acb0ab21b6c25b8c231101003600587410e9e00045078f2106aa)) (q (ReplayFast.packedGroup 5 0x1b6c6008aee8013109c314400786be39d2002c00100161d047ab8f210e9e283c00280110026000c38e8067086200241b38b9306aa0d94003800f156a297419a89d1001a27c41748e04801f0bac1db80ab0c1e182c1fd83f900d63a4c00c81a1057609bc11a400d850e24044248891042229cc1fd860e8013002c3a0874f0002283c002801300221c747ab8067086229740018ab512e224e43f782a5053e27c404f82c305d60a1c4e8812b1cbe05fc0078a4500123a8c1e5820f06ee0ce419d8cd5103617b41f7888f001a308c3508de70e5d002600587410002004438e8f570e9e283c009800500060a9414f82eb1cbe003c522812b13a2027c033843114ba2ad4422884910d2224427e821107de29cc0048d1d1595003e5eb87ac801300047ab800300161d043a78a0f1e4200345c9860d0c6604c43508d4b15a629740098ab5000a0a7c17589d102fe04ac00887ef13e20a1c161871d00ce10c4553897112721b6c0078009101222f446185a906722f544488ee9209900360008f570006183a004c0110db60004005874114ba004c55a89d102fe04ac38e806708622a9c4b88939135200ba002c0110e3a00047ab8f2100161d043a78a0f0026019c001800517260024052860e8013002c3a0800100122a645158a5d0e9e283c7908355148a0dcc0038485066a00447ab801300061c740338431000a2e4c55a860f0c160fbc1fd8633036229cc00689d1003627c414382cb1aa236f410a8845034220a43e0401b801600043a08013156a149c00884d90e3a1d3c50780670862297400181f11cf6027c27e886510d600744188c23050a0c6411f872e801b05fc16681a6801300040058741145629743a78a0f1e420d545228373000e0d9419a8f57000a2e4c0008f5700161d04008871d0026019c001843109fe305455a8aa70b4629144b889391352183c1fd849714e61fc45f38ad319fe222a002c00100161d047ab8f210e9e283c001836700362b4c0088013156a297438e8067154e10c45158005003e274409581e315320b340bf813112e224e44d4800912121eb47ba809f027e06c40068839174a0cc473286a106e20854255868b115222b445788690ff222443e484fd01e217b41e4848b0099006e1b38f751a9900260058741002200047ab8f210e9e283c0018367000a008c569800d148a2974515801f13a2004c0958ab5054a027c0ed8a9903620084565801b0011008632f81091dc5006e0008f5700161d043198675003629ca00fc2ff1fe5006e005874100260004008871d00ce10c452e8ab512e224e44d482cd042222344148bd516ce323402186188013000400587411eae) (q (ReplayFast.packedGroup 3 0x3635d8d4b01460292004c00500161d043a78001141e000c7c38f2106be0a7c17d8e5f1eae2b4c00686a117263dd4004400d80023c84002878b000e00141dc800b0e821d3c0008a0f1e423d5c0088ae10dba005455382031e79001e00080031eae182c0058741002200047ab8f210e9e283c0098ab50006001400383f506be1a843658b930d9a3cec075860d07ee01ac82b8f871eea3b9c72f893700130044000800b0e822b4c79080050f162b8436e8a2b07721c743a38a45002a0e14553814f01323bda003c3f515a60d7c539801709b2182c35086cb172603ac035860d07c63cec00389f1145607c432a80091596) (ReplayFast.packedGroup 2 0x2c3a7874100023c845078003000a0d7c78e80011e42000c7ab80090d96183c0008f571e420024365800700161d043a78a0f000a0d7c00180130c020292004c0011e42002c3a0874f141e00141af800300263d5c7c3829f05f6397c00689370011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  intro h58 h105 h106 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z4053,Z985,Z985⟩,(R Z1744 u106 106),Z2579⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3738,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1172,(R Z4117 u106 106),Z1172,Z1172⟩,(R Z1900 u69 69),Z2698⟩,⟨⟨Z574,Z3904,Z574,Z574⟩,Z1416,Z2177,Z2839⟩,⟨⟨Z760,Z3983,Z760,Z760⟩,Z1543,Z2341,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3563,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1034,Z4069,Z1034,Z1034⟩,Z1778,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z425,Z3791,Z425,Z425⟩,⟨(R (R Z1318 u89 89) u122 122),Z4133,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1947 70),Z2753⟩,⟨⟨Z612,Z3920,Z612,Z612⟩,Z1456,Z2231,Z2869⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4003,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1572,Z2382,(R u128 Z3308 128)⟩⟩,⟨⟨⟨Z162,Z3614,Z162,Z162⟩,⟨(R u6 Z1073 6),Z4085,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1824,Z2654⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨(R (R Z1374 u89 89) u123 123),Z4150,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2787⟩,⟨⟨(R u70 Z667 70),Z3937,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,Z2258,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z900,(R Z4021 u106 106),Z900,Z900⟩,Z1604,Z2409,Z3331⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3670,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1122 7),Z4101,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,Z2678⟩,⟨⟨Z524,Z3875,Z524,Z524⟩,⟨Z1393,Z4166,Z1393,Z1393⟩,Z2048,Z2810⟩,⟨⟨(R u71 Z720 71),Z3962,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,Z2304,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z935,(R Z4037 u106 106),Z935,Z935⟩,(R (R Z1661 u41 41) u49 49),Z2446,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z4057,Z998,Z998⟩,Z1749,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3758,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1184,(R Z4121 u106 106),Z1184,Z1184⟩,(R u6 Z1915 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z578,Z3908,Z578,Z578⟩,Z1420,(R Z2195 u59 59),Z2845⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,Z1550,Z2354,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1041,Z4073,Z1041,Z1041⟩,Z1794,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z448,Z3805,Z448,Z448⟩,⟨Z1322,Z4138,Z1322,Z1322⟩,Z1952,Z2757⟩,⟨⟨Z622,Z3924,Z622,Z622⟩,(R Z1475 u89 89),Z2235,(R Z2881 u64 64)⟩,⟨⟨Z875,Z4009,Z875,Z875⟩,Z1578,Z2386,(R u128 Z3313 128)⟩⟩,⟨⟨⟨Z188,Z3618,Z188,Z188⟩,⟨(R u70 Z1089 70),Z4089,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2658⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,⟨Z1379,Z4154,Z1379,Z1379⟩,(R u71 Z2004 71),Z2792⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1508,Z2268,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z907,Z4025,Z907,Z907⟩,(R Z1612 u64 64),Z2414,Z3339⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3710,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1144 71),Z4105,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2683⟩,⟨⟨Z529,Z3882,Z529,Z529⟩,Z1403,Z2062,Z2814⟩,⟨⟨(R u71 Z727 71),Z3967,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1528,(R u105 Z2313 105),(R u128 Z3198 128)⟩,⟨⟨Z945,Z4041,Z945,Z945⟩,(R u65 Z1679 65),(R Z2459 u64 64),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,Z1757,(R Z2593 u122 122)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3762,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1214,Z4125,Z1214,Z1214⟩,(R u6 Z1924 6),Z2729⟩,⟨⟨Z590,Z3912,Z590,Z590⟩,Z1427,Z2223,Z2850⟩,⟨⟨Z790,(R Z3993 u106 106),Z790,Z790⟩,Z1562,Z2363,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1051 u69 69),Z4077,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z469 u106 106),Z3810,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R Z1347 u59 59),Z4142,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1971 7),Z2779⟩,⟨⟨Z633,Z3928,Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),Z2239,(R u128 Z2887 128)⟩,⟨⟨Z882,Z4013,Z882,Z882⟩,Z1583,Z2390,Z3317⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3644,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1097 70),Z4093,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1835,Z2664⟩,⟨⟨Z503,Z3861,Z503,Z503⟩,⟨Z1383,Z4158,Z1383,Z1383⟩,Z2019,Z2801⟩,⟨⟨Z682,Z3950,Z682,Z682⟩,Z1512,(R Z2272 u106 106),(R u58 Z2972 58)⟩,⟨⟨Z919,Z4029,Z919,Z919⟩,(R u128 Z1620 128),Z2422,Z3353⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1152 71),Z4109,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2687⟩,⟨⟨Z550,Z3886,Z550,Z550⟩,Z1408,(R u121 (R u105 Z2107 105) 121),Z2819⟩,⟨⟨Z735,Z3973,Z735,Z735⟩,Z1534,Z2329,Z3211⟩,⟨⟨Z951,Z4045,Z951,Z951⟩,Z1695,(R u128 Z2467 128),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1013,Z4065,Z1013,Z1013⟩,Z1768,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1306,Z4129,Z1306,Z1306⟩,(R u70 Z1940 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3916,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1450 u25 25) u61 61),Z2227,Z2856⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3999,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1566,(R Z2376 u106 106),(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3602,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,Z1809,Z2650⟩,⟨⟨Z477,Z3826,Z477,Z477⟩,⟨Z1365,Z4146,Z1365,Z1365⟩,(R u71 Z1991 71),Z2783⟩,⟨⟨(R u6 Z648 6),Z3933,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1483,Z2243,(R u128 Z2902 128)⟩,⟨⟨Z892,Z4017,Z892,Z892⟩,Z1587,Z2396,Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3654,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1105,Z4097,Z1105,Z1105⟩,Z1840,Z2674⟩,⟨⟨Z516,Z3866,Z516,Z516⟩,⟨Z1387,Z4162,Z1387,Z1387⟩,Z2028,Z2806⟩,⟨⟨(R u7 Z697 7),(R Z3957 u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,(R (R Z2299 u41 41) u61 61),(R u128 Z3095 128)⟩,⟨⟨Z928,Z4033,Z928,Z928⟩,Z1634,Z2431,Z3376⟩⟩,⟨⟨⟨Z315,Z3724,Z315,Z315⟩,⟨Z1158,(R Z4113 u106 106),Z1158,Z1158⟩,Z1884,Z2692⟩,⟨⟨Z555,Z3900,Z555,Z555⟩,Z1412,(R u58 Z2136 58),Z2835⟩,⟨⟨Z749,Z3977,Z749,Z749⟩,Z1538,Z2333,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z975,Z4049,Z975,Z975⟩,Z1725,(R u128 Z2480 128),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,Z4054,Z986,Z986⟩,Z1746,Z2580⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3739,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1176,(R Z4118 u106 106),Z1176,Z1176⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨Z575,Z3905,Z575,Z575⟩,Z1417,(R (R Z2191 u41 41) u59 59),Z2840⟩,⟨⟨Z761,Z3984,Z761,Z761⟩,Z1544,Z2342,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3564,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1035,Z4070,Z1035,Z1035⟩,Z1780,Z2627⟩,⟨⟨Z434,Z3792,Z434,Z434⟩,⟨(R (R Z1319 u89 89) u122 122),Z4134,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2754⟩,⟨⟨Z613,Z3921,Z613,Z613⟩,Z1457,Z2232,Z2871⟩,⟨⟨Z845,Z4004,Z845,Z845⟩,Z1573,Z2383,(R u128 Z3309 128)⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨(R u6 Z1076 6),Z4086,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1825,Z2655⟩,⟨⟨Z486,Z3831,Z486,Z486⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,(R u71 Z2000 71),Z2788⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1494,Z2259,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z902,Z4022,Z902,Z902⟩,(R Z1609 u64 64),Z2410,Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1129 7),(R Z4102 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,Z2679⟩,⟨⟨Z526,Z3878,Z526,Z526⟩,⟨Z1394,Z4167,Z1394,Z1394⟩,Z2054,Z2811⟩,⟨⟨(R u71 Z721 71),Z3964,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,(R u105 Z2307 105),Z3158⟩,⟨⟨Z937,Z4038,Z937,Z937⟩,(R u65 Z1670 65),Z2450,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z4058,Z999,Z999⟩,Z1751,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z368,Z3759,Z368,Z368⟩,⟨Z1194,(R Z4122 u106 106),Z1194,Z1194⟩,(R u6 Z1918 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z579,Z3909,Z579,Z579⟩,Z1421,(R (R Z2196 u41 41) u59 59),Z2846⟩,⟨⟨Z778,Z3990,Z778,Z778⟩,Z1553,Z2357,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1043,Z4074,Z1043,Z1043⟩,Z1796,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z450,Z3806,Z450,Z450⟩,⟨(R (R Z1344 u25 25) u59 59),Z4139,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1958,Z2765⟩,⟨⟨Z625,Z3925,Z625,Z625⟩,(R (R Z1476 u89 89) u125 125),Z2236,(R Z2883 u64 64)⟩,⟨⟨Z876,Z4010,Z876,Z876⟩,Z1579,Z2387,(R u128 Z3314 128)⟩⟩,⟨⟨⟨Z189,Z3619,Z189,Z189⟩,⟨(R u70 Z1091 70),Z4090,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,Z2659⟩,⟨⟨Z495,Z3858,Z495,Z495⟩,⟨Z1380,Z4155,Z1380,Z1380⟩,Z2005,Z2796⟩,⟨⟨(R u70 Z676 70),Z3944,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,Z2269,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z911,Z4026,Z911,Z911⟩,(R Z1613 u64 64),Z2419,Z3341⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3712,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1146 71),Z4106,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2684⟩,⟨⟨Z533,Z3883,Z533,Z533⟩,Z1404,(R u121 (R u105 Z2102 105) 121),Z2815⟩,⟨⟨(R u71 Z729 71),Z3968,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1531,(R u105 Z2315 105),(R u128 Z3199 128)⟩,⟨⟨Z947,Z4042,Z947,Z947⟩,(R u105 (R u65 Z1681 65) 105),(R Z2460 u64 64),Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,Z1758,Z2594⟩,⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1215,Z4126,Z1215,Z1215⟩,(R u6 Z1925 6),Z2730⟩,⟨⟨Z592,Z3913,Z592,Z592⟩,Z1428,Z2224,Z2853⟩,⟨⟨Z791,(R Z3994 u106 106),Z791,Z791⟩,Z1563,Z2365,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3591,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1053 u69 69),Z4078,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1801,Z2647⟩,⟨⟨(R Z472 u106 106),Z3816,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1353,Z4143,Z1353,Z1353⟩,(R u7 Z1977 7),Z2780⟩,⟨⟨(R u6 Z635 6),Z3930,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1480 u89 89) u125 125),Z2240,(R u128 Z2890 128)⟩,⟨⟨Z884,Z4014,Z884,Z884⟩,Z1584,Z2392,Z3318⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3645,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1100 70),Z4094,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,Z2665⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,⟨Z1384,Z4159,Z1384,Z1384⟩,Z2022,Z2802⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1513,Z2276,Z3052⟩,⟨⟨Z924,Z4030,Z924,Z924⟩,(R u128 Z1623 128),Z2424,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1153 71),Z4110,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2688⟩,⟨⟨Z551,Z3895,Z551,Z551⟩,Z1409,(R u121 (R u105 Z2109 105) 121),Z2823⟩,⟨⟨Z739,Z3974,Z739,Z739⟩,Z1535,Z2330,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z957,Z4046,Z957,Z957⟩,Z1704,(R u128 Z2469 128),Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z1019,(R Z4066 u106 106),Z1019,Z1019⟩,Z1769,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3786,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1309,Z4130,Z1309,Z1309⟩,(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R Z602 u5 5),(R Z3917 u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1451 u25 25) u61 61),Z2228,Z2857⟩,⟨⟨(R u65 Z821 65),Z4000,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,(R Z2377 u106 106),(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3603,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1060 6),Z4082,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1820,Z2651⟩,⟨⟨Z478,Z3827,Z478,Z478⟩,⟨(R (R Z1370 u89 89) u123 123),Z4147,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2784⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,Z2254,Z2908⟩,⟨⟨Z894,Z4018,Z894,Z894⟩,Z1589,Z2398,Z3322⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3656,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1110,Z4098,Z1110,Z1110⟩,Z1841,Z2675⟩,⟨⟨Z519,Z3868,Z519,Z519⟩,⟨Z1388,Z4163,Z1388,Z1388⟩,Z2033,Z2807⟩,⟨⟨(R u7 Z703 7),(R Z3958 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,(R (R Z2301 u41 41) u61 61),(R u128 Z3096 128)⟩,⟨⟨Z929,Z4034,Z929,Z929⟩,Z1640,Z2432,Z3378⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3733,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1163,(R Z4114 u106 106),Z1163,Z1163⟩,Z1886,Z2693⟩,⟨⟨Z557,Z3901,Z557,Z557⟩,Z1413,(R u58 Z2137 58),Z2836⟩,⟨⟨Z752,Z3978,Z752,Z752⟩,Z1539,Z2335,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z976,Z4050,Z976,Z976⟩,Z1731,Z2483,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3463,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z987,Z4055,Z987,Z987⟩,Z1747,Z2583⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3749,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1178,(R Z4119 u106 106),Z1178,Z1178⟩,Z1905,Z2703⟩,⟨⟨Z576,Z3906,Z576,Z576⟩,Z1418,(R (R Z2193 u41 41) u59 59),Z2843⟩,⟨⟨Z766,Z3986,Z766,Z766⟩,Z1547,Z2343,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1037,Z4071,Z1037,Z1037⟩,Z1784,Z2630⟩,⟨⟨Z437,Z3801,Z437,Z437⟩,⟨(R (R Z1320 u89 89) u122 122),Z4136,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2755⟩,⟨⟨Z616,Z3922,Z616,Z616⟩,Z1462,Z2233,Z2878⟩,⟨⟨Z870,Z4006,Z870,Z870⟩,Z1575,Z2384,(R u128 Z3311 128)⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨(R u6 Z1077 6),Z4087,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1826,Z2656⟩,⟨⟨Z487,Z3832,Z487,Z487⟩,⟨Z1376,Z4152,Z1376,Z1376⟩,(R u71 Z2002 71),Z2790⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1506,Z2266,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z903,Z4023,Z903,Z903⟩,(R Z1610 u64 64),Z2411,Z3335⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3707,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1130 7),Z4103,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2681⟩,⟨⟨Z527,Z3880,Z527,Z527⟩,Z1395,Z2060,Z2812⟩,⟨⟨(R u71 Z723 71),Z3965,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R u105 Z2309 105),(R u58 Z3176 58)⟩,⟨⟨Z939,Z4039,Z939,Z939⟩,(R u65 Z1673 65),(R Z2456 u64 64),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3479,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z4059,Z1000,Z1000⟩,Z1752,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3760,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1210,Z4123,Z1210,Z1210⟩,(R u6 Z1920 6),(R Z2724 u61 61)⟩,⟨⟨Z580,Z3910,Z580,Z580⟩,Z1423,(R u105 Z2200 105),Z2847⟩,⟨⟨Z784,Z3991,Z784,Z784⟩,Z1558,Z2358,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3578,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1045,Z4075,Z1045,Z1045⟩,Z1798,(R Z2643 u113 113)⟩,⟨⟨Z453,Z3808,Z453,Z453⟩,⟨(R (R Z1345 u25 25) u59 59),Z4140,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1962 7),Z2766⟩,⟨⟨(R Z627 u69 69),Z3926,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2237,(R Z2884 u64 64)⟩,⟨⟨Z878,Z4011,Z878,Z878⟩,Z1581,Z2388,(R u128 Z3315 128)⟩⟩,⟨⟨⟨Z190,Z3620,Z190,Z190⟩,⟨(R u70 Z1093 70),(R Z4091 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1832,Z2660⟩,⟨⟨Z496,Z3859,Z496,Z496⟩,⟨Z1381,Z4156,Z1381,Z1381⟩,Z2011,Z2797⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,(R Z2270 u106 106),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z913,Z4027,Z913,Z913⟩,Z1616,Z2420,Z3351⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3715,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1148 71),Z4107,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2685⟩,⟨⟨Z534,Z3884,Z534,Z534⟩,Z1405,(R u121 (R u105 Z2104 105) 121),Z2817⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1532,(R u105 Z2320 105),(R u128 Z3200 128)⟩,⟨⟨Z949,Z4043,Z949,Z949⟩,(R u105 (R u65 Z1684 65) 105),(R Z2461 u64 64),Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,Z1760,Z2604⟩,⟨⟨(R u65 Z399 65),Z3764,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1269,Z4127,Z1269,Z1269⟩,(R u70 Z1935 70),Z2736⟩,⟨⟨Z596,Z3914,Z596,Z596⟩,Z1431,Z2225,Z2854⟩,⟨⟨Z792,Z3996,Z792,Z792⟩,Z1564,Z2369,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3595,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1054 u69 69),(R Z4079 u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1803,Z2648⟩,⟨⟨Z474,Z3817,Z474,Z474⟩,⟨Z1354,Z4144,Z1354,Z1354⟩,(R u7 Z1978 7),Z2781⟩,⟨⟨(R u6 Z641 6),Z3931,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1481,Z2241,(R u128 Z2893 128)⟩,⟨⟨Z886,Z4015,Z886,Z886⟩,Z1585,Z2394,Z3319⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3651,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1102 70),Z4095,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,Z2666⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,⟨Z1385,Z4160,Z1385,Z1385⟩,Z2023,Z2803⟩,⟨⟨(R u7 Z688 7),Z3954,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,Z2285,(R u58 Z3066 58)⟩,⟨⟨Z925,Z4031,Z925,Z925⟩,(R u128 Z1626 128),Z2429,Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1155 71),Z4111,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,Z2689⟩,⟨⟨Z552,Z3896,Z552,Z552⟩,Z1410,(R (R u105 Z2112 105) u106 106),Z2833⟩,⟨⟨Z745,Z3975,Z745,Z745⟩,Z1536,Z2331,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z972,Z4047,Z972,Z972⟩,Z1707,(R u128 Z2471 128),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z4067,Z1022,Z1022⟩,Z1772,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3787,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1312,Z4131,Z1312,Z1312⟩,(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z609,(R Z3918 u106 106),Z609,Z609⟩,(R (R Z1453 u25 25) u61 61),Z2229,Z2859⟩,⟨⟨(R u65 Z824 65),Z4001,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1570,(R Z2378 u106 106),(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨(R u6 Z1065 6),Z4083,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1821,Z2652⟩,⟨⟨Z480,Z3828,Z480,Z480⟩,⟨(R (R Z1371 u89 89) u123 123),Z4148,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2785⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,Z2255,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z897,Z4019,Z897,Z897⟩,Z1595,Z2399,Z3327⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3658,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1116 7),Z4099,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,Z2676⟩,⟨⟨Z521,Z3873,Z521,Z521⟩,⟨Z1390,Z4164,Z1390,Z1390⟩,Z2039,Z2808⟩,⟨⟨Z709,Z3959,Z709,Z709⟩,Z1519,(R (R Z2302 u41 41) u61 61),(R u128 Z3097 128)⟩,⟨⟨Z931,Z4035,Z931,Z931⟩,(R u1 Z1644 1),Z2433,Z3380⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3735,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1168,(R Z4115 u106 106),Z1168,Z1168⟩,Z1892,Z2695⟩,⟨⟨Z559,Z3902,Z559,Z559⟩,Z1414,(R Z2139 u41 41),Z2837⟩,⟨⟨Z755,Z3980,Z755,Z755⟩,Z1540,Z2336,(R u128 Z3245 128)⟩,⟨⟨Z977,Z4051,Z977,Z977⟩,(R Z1741 u106 106),Z2541,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z4056,Z993,Z993⟩,Z1748,Z2586⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3756,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1181,(R Z4120 u106 106),Z1181,Z1181⟩,(R u6 Z1909 6),Z2704⟩,⟨⟨Z577,Z3907,Z577,Z577⟩,Z1419,(R (R Z2194 u41 41) u59 59),Z2844⟩,⟨⟨Z769,Z3987,Z769,Z769⟩,Z1549,Z2345,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1039,Z4072,Z1039,Z1039⟩,Z1786,Z2639⟩,⟨⟨Z442,Z3803,Z442,Z442⟩,⟨(R Z1321 u122 122),Z4137,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2756⟩,⟨⟨Z619,Z3923,Z619,Z619⟩,Z1468,Z2234,(R Z2880 u64 64)⟩,⟨⟨Z873,Z4008,Z873,Z873⟩,Z1576,Z2385,(R u128 Z3312 128)⟩⟩,⟨⟨⟨Z187,Z3617,Z187,Z187⟩,⟨(R u70 Z1086 70),Z4088,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,Z2657⟩,⟨⟨Z490,Z3849,Z490,Z490⟩,⟨Z1378,Z4153,Z1378,Z1378⟩,(R u71 Z2003 71),Z2791⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1507,Z2267,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z905,Z4024,Z905,Z905⟩,(R Z1611 u64 64),Z2412,Z3337⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3708,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1142 71),Z4104,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,Z2682⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,Z1402,Z2061,Z2813⟩,⟨⟨(R u71 Z726 71),Z3966,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,Z2311,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z942,Z4040,Z942,Z942⟩,(R u105 (R u65 Z1675 65) 105),(R Z2458 u64 64),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,Z1754,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3761,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1213,Z4124,Z1213,Z1213⟩,(R u6 Z1921 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z583,Z3911,Z583,Z583⟩,Z1426,(R Z2221 u123 123),Z2849⟩,⟨⟨Z789,Z3992,Z789,Z789⟩,Z1561,Z2359,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1048,Z4076,Z1048,Z1048⟩,Z1799,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z459,Z3809,Z459,Z459⟩,⟨(R (R Z1346 u25 25) u59 59),Z4141,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1965 7),Z2778⟩,⟨⟨(R Z628 u69 69),Z3927,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),Z2238,(R Z2885 u64 64)⟩,⟨⟨Z880,Z4012,Z880,Z880⟩,Z1582,Z2389,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3623,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),Z4092,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1834,Z2663⟩,⟨⟨Z500,Z3860,Z500,Z500⟩,⟨Z1382,Z4157,Z1382,Z1382⟩,Z2016,Z2800⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1511,(R Z2271 u106 106),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z916,Z4028,Z916,Z916⟩,(R u128 Z1617 128),Z2421,Z3352⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3716,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1150 71),Z4108,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2686⟩,⟨⟨Z537,Z3885,Z537,Z537⟩,Z1407,(R u121 (R u105 Z2106 105) 121),Z2818⟩,⟨⟨(R u71 Z732 71),Z3972,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1533,(R Z2326 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z950,Z4044,Z950,Z950⟩,Z1693,(R u128 Z2464 128),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1009,Z4064,Z1009,Z1009⟩,Z1763,Z2613⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3776,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R Z1290 u25 25),Z4128,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z599,Z3915,Z599,Z599⟩,(R Z1449 u25 25),Z2226,Z2855⟩,⟨⟨(R u1 Z804 1),Z3998,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1565,Z2371,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1055 u69 69),Z4080,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1804,Z2649⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨Z1356,Z4145,Z1356,Z1356⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1482,Z2242,(R u128 Z2896 128)⟩,⟨⟨Z889,Z4016,Z889,Z889⟩,Z1586,Z2395,Z3320⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3652,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1103 70),Z4096,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1839,Z2667⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨Z1386,Z4161,Z1386,Z1386⟩,Z2025,Z2805⟩,⟨⟨(R u7 Z694 7),Z3956,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,(R (R Z2297 u41 41) u61 61),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z926,Z4032,Z926,Z926⟩,(R u128 Z1629 128),Z2430,Z3375⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1156 71),Z4112,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2690⟩,⟨⟨Z553,Z3899,Z553,Z553⟩,Z1411,Z2135,Z2834⟩,⟨⟨Z746,Z3976,Z746,Z746⟩,Z1537,Z2332,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z973,Z4048,Z973,Z973⟩,Z1722,Z2474,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),Z4068,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1775,(R Z2619 u59 59)⟩,⟨⟨Z421,Z3789,Z421,Z421⟩,⟨(R (R Z1317 u89 89) u122 122),Z4132,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1946 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z610,Z3919,Z610,Z610⟩,(R (R Z1454 u25 25) u61 61),Z2230,Z2863⟩,⟨⟨(R u65 Z830 65),Z4002,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1571,(R Z2381 u106 106),(R u128 Z3307 128)⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨(R u6 Z1067 6),Z4084,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1823,Z2653⟩,⟨⟨Z481,Z3829,Z481,Z481⟩,⟨(R (R Z1372 u89 89) u123 123),Z4149,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,Z2257,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z898,Z4020,Z898,Z898⟩,Z1599,Z2401,Z3328⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3663,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1120 7),Z4100,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,Z2677⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,⟨Z1392,Z4165,Z1392,Z1392⟩,Z2043,Z2809⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,(R u105 Z2303 105),Z3098⟩,⟨⟨Z933,Z4036,Z933,Z933⟩,(R u1 Z1653 1),Z2435,Z3382⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3737,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1170,(R Z4116 u106 106),Z1170,Z1170⟩,Z1895,Z2696⟩,⟨⟨Z568,Z3903,Z568,Z568⟩,Z1415,Z2170,Z2838⟩,⟨⟨Z758,Z3982,Z758,Z758⟩,Z1541,Z2340,(R u128 Z3246 128)⟩,⟨⟨Z981,(R Z4052 u106 106),Z981,Z981⟩,(R Z1743 u106 106),(R Z2564 u49 49),Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
