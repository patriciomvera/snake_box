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
private def s2477948 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1720444884026638398) (lf 286725) (lf 286725)) (node (lf 127004935774371) (lf 737285) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 53332690034767)) (node (node (lf 927837191354318982) (lf 3195157) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 12483436602) (lf 7315234859) (lf 7315234859)) (lf 11953940561512599404548) (lf 131407143297191)) (node (node (lf 7969822190145161576596) (lf 3309887) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 126455917625396) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 35736342732825) (lf 3441003) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184537) (lf 15704342618) (lf 136902151184537) (lf 136902151184537)) (lf 1810629) (lf 131407411994831))) (node (node (node (lf 188423) (lf 16980582625) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 17046683653) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405487) (lf 140202833862815)) (node (node (lf 29139004465171) (lf 3359007) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 15704662122) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 57731273269289)) (node (node (lf 12483543195) (lf 3342663) (lf 12483543195) (lf 12483543195)) (node (lf 1396149973036613654) (lf 136351656640566) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1695823) (lf 110016824868412175078228012)) (node (node (lf 8265006124671624741008) (lf 3252619) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105016045559979) (lf 138553766936676) (lf 105016045559979) (lf 105016045559979)) (lf 1777753) (lf 62129856716849))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 101716168319113) (lf 12886007872) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588751483038) (lf 12986944727638820388896)) (node (node (lf 47830836371475) (lf 3309863) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 10201284632) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 10805813397) (lf 3359063) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023607) (lf 12885606464) (lf 66524816023607) (lf 66524816023607)) (lf 13893198023) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 3539325) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 16711884953) (lf 1024121))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 16107233392) (lf 58827831861283) (lf 58827831861283)) (lf 12953575601) (lf 129757943210180)) (node (node (lf 84626873552489231146975240) (lf 3375413) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62126769446957) (lf 123156577386536) (lf 62126769446957) (lf 62126769446957)) (lf 58829979623499) (lf 8855486620552901755048)) (node (node (lf 10805829787) (lf 3473761) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 1368103) (lf 10200743941) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 53332555817037) (lf 8389500989)))) (node (node (node (node (lf 10872733828) (lf 140203706269886) (lf 10872733828) (lf 10872733828)) (node (lf 100617059360931) (lf 15301640197) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 69825498701911)) (node (node (lf 401425) (lf 3375385) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 13422960712) (lf 4094009381) (lf 4094009381)) (lf 15369609413) (lf 127558852591782)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 138550545711156) (lf 103366442524836) (lf 103366442524836)) (lf 7315497029) (lf 62129722712165)) (node (node (lf 87045020344130017658339344) (lf 3244397) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9150449853405433495704) (lf 17046683738) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14564237461) (lf 140203773452495))) (node (node (node (lf 1237127) (lf 16980385985) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 1187975) (lf 57727112241161) (lf 57727112241161)) (lf 106115691372703) (lf 139652943691934)) (node (node (lf 10182836931263069331460) (lf 3178785) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3288719403) (lf 16644186232) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 66527500738633)) (node (node (lf 4093878299) (lf 3457353) (lf 4093878299) (lf 4093878299)) (node (lf 104465954168998) (lf 109963645616186) (lf 104465954168998) (lf 104465954168998)) (lf 7449747535) (lf 132507057873101)) (node (node (lf 2886000675) (lf 3449251) (lf 2886000675) (lf 2886000675)) (node (lf 104466222637226) (lf 136354877866086) (lf 104466222637226) (lf 104466222637226)) (lf 66526426882121) (lf 13577312605488510992464))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 1106006) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260921) (lf 15101304993)) (node (node (lf 100615985504407) (lf 3457321) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 128107668906183) (lf 128108608430249)) (node (node (lf 14832345237) (lf 3490135) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 126456722931776) (lf 35737953542185) (lf 35737953542185)) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311917) (lf 136903761928345) (lf 1024053))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 16912539772) (lf 129205167038635) (lf 129205167038635)) (lf 12953559201) (lf 1062977070777794724)) (node (node (lf 84628054252200188107210760) (lf 3408183) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 91882494649641645356941328) (lf 131952670539816) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 737366) (lf 136902151184567) (lf 136902151184567)) (lf 123709085556937) (lf 69826438324303)) (node (node (lf 30239724216359) (lf 12080021509) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472877) (lf 68725718605853) (lf 16980484317)))) (node (node (node (node (lf 303109) (lf 17114833089) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 15704342533) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 52232909938767)) (node (node (lf 1450129) (lf 3490073) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 1187930) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 66527500755045)) (node (node (lf 50029859659795) (lf 3547567) (lf 50029859659795) (lf 50029859659795)) (node (lf 846777897163456660) (lf 109963377180726) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 68726792478821)) (node (node (lf 123705863954589) (lf 3342703) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638710399003) (lf 131956428636256) (lf 34638710399003) (lf 34638710399003)) (lf 52232775720983) (lf 8855513644349823500462))) (node (node (node (lf 40134926082057) (lf 16175079617) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 11275395112) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866551) (lf 53332555800657)) (node (node (lf 12147990677) (lf 3522851) (lf 12147990677) (lf 12147990677)) (node (lf 3154468903) (lf 17046839422) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 66528037642281)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (node (lf 104465886920854) (lf 125356808634426) (lf 104465886920854) (lf 104465886920854)) (lf 6375989319) (lf 130307900350637)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (node (lf 104466155389082) (lf 136355146301546) (lf 104466155389082) (lf 104466155389082)) (lf 53332287234073) (lf 13577312605488242360368))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 15033491552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96716463925156082222497824) (lf 1876069)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668971721) (lf 136904835899593)) (node (node (lf 2214846491) (lf 3440987) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119913) (lf 138551351017536) (lf 66524279119913) (lf 66524279119913)) (lf 53331750412361) (lf 62129856929895)) (node (node (lf 99517413531813) (lf 57349) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 51133398212635) (lf 8121032761))) (node (node (node (lf 1433745) (lf 3260687) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 10201735192) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 1612349146718330950)) (node (node (lf 101715631349911) (lf 3522871) (lf 101715631349911) (lf 101715631349911)) (node (lf 7084346957107568115856) (lf 100067638165556) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13826097355) (lf 1630363545496281162)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 15704342614) (lf 106115288703145) (lf 106115288703145)) (lf 8265082710607389065360) (lf 110621361574202983892762670)) (node (node (lf 56628003266595) (lf 12482723845) (lf 56628003266595) (lf 56628003266595)) (lf 7084401006900703232156) (lf 15101305037) (lf 139104060407996)))) (node (node (node (node (lf 1351813) (lf 17114734817) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 16643981317) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 69825364451359)) (node (node (lf 1234000593027235859) (lf 3244315) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879686309) (lf 15302008932) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 62129454243913)) (node (node (lf 10404368998033204142098) (lf 3195205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861798) (lf 125356540198966) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414164371881811994) (lf 126459138850916) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1540282755513507862) (lf 1974385))) (node (node (node (lf 110512261243017) (lf 1144052859925168320) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 12214919222) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833759) (lf 12986944728738600517712)) (node (node (lf 47830433718291) (lf 3309861) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 99135164195684672269221896) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3490127) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 14027448523) (lf 132507057823949)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026781) (lf 138554572243056) (lf 35738222026781) (lf 35738222026781)) (lf 16711950553) (lf 16175194345))) (node (node (node (lf 1417349) (lf 3178761) (lf 1417349) (lf 1417349)) (node (lf 32438613270563) (lf 15436144742) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238511067168) (lf 130307766132933)) (node (node (lf 31337759301641) (lf 3440943) (lf 31337759301641) (lf 31337759301641)) (node (lf 62125695688745) (lf 105564391079976) (lf 62125695688745) (lf 62125695688745)) (lf 8560262138234951729288) (lf 136905372803241)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023577) (lf 123158724870216) (lf 66524816023577) (lf 66524816023577)) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 6641602578041397330052) (lf 139269) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665325) (lf 12765570287955624935450) (lf 16712016057))) (node (node (node (lf 1695879) (lf 3391763) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 12080783412) (lf 1417261) (lf 1417261)) (lf 42336097181763) (lf 1612349146650951718)) (node (node (lf 101715631349909) (lf 3506491) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661720085) (lf 12080300084) (lf 33538661720085) (lf 33538661720085)) (lf 5436448843) (lf 131407546245323)) (node (node (lf 53328528793629) (lf 3506535) (lf 53328528793629) (lf 53328528793629)) (node (lf 136901614280873) (lf 17046683734) (lf 136901614280873) (lf 136901614280873)) (lf 8855446076609772716176) (lf 132507192058063)) (node (node (lf 88859811084653856798556166) (lf 13422362629) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808193998979228) (lf 16980353181) (lf 210015244632126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17114718431) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 1089626) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 69825498701915)) (node (node (lf 1187857) (lf 3227925) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 12885426193) (lf 3288703013) (lf 3288703013)) (lf 13758963909) (lf 130857454854342)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 128654940913716) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 129758144315562)) (node (node (lf 53328528777241) (lf 3457387) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614182553) (lf 16107044954) (lf 136901614182553) (lf 136901614182553)) (lf 1810581) (lf 131407411994799))) (node (node (node (lf 319495) (lf 16980582593) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 17046741118) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405471) (lf 139653010940110)) (node (node (lf 29139004497941) (lf 3408159) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 16107044881) (lf 15906349229) (lf 15906349229)) (lf 98530627489893313900199942) (lf 66528037642341)) (node (node (lf 1286173) (lf 3375433) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 138550679928886) (lf 105015777091751) (lf 105015777091751)) (lf 5436465227) (lf 110016824881924623227781164)) (node (node (lf 1335331) (lf 3375481) (lf 1335331) (lf 1335331)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (lf 53332287348809) (lf 62129722695729))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 128105521160357) (lf 13422362631) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588483047582) (lf 15101321377)) (node (node (lf 47832446984211) (lf 3375401) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 12684894365) (lf 3408215) (lf 12684894365) (lf 12684894365)) (node (lf 31339772715033) (lf 12885639232) (lf 31339772715033) (lf 31339772715033)) (lf 14966972619) (lf 139104127590573)) (node (node (lf 88255274414894044026257412) (lf 3359103) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738221977645) (lf 136904298930377) (lf 991333))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 16643981319) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953575585) (lf 129757943210148)) (node (node (lf 84628054144109948558278664) (lf 3391797) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 62126769446953) (lf 125355600674856) (lf 62126769446953) (lf 62126769446953)) (lf 58829979639883) (lf 9150666052579047833768)) (node (node (lf 10805829783) (lf 3490145) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 136352864600136) (lf 136901614297269) (lf 136901614297269)) (lf 101553901350691461298487312) (lf 69826438324327)) (node (node (lf 25841275035683) (lf 10201636888) (lf 25841275035683) (lf 25841275035683)) (lf 106115557138605) (lf 68725987057755) (lf 8389369917)))) (node (node (node (node (lf 1089541) (lf 17114833145) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 15301910628) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956079) (lf 53332690001951)) (node (node (lf 663569) (lf 3408153) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 704529) (lf 7315234853) (lf 7315234853)) (lf 1026932878649892996) (lf 130857387475110)) (node (node (lf 17044376608787) (lf 3473729) (lf 17044376608787) (lf 17044376608787)) (node (lf 103366442524820) (lf 139650057355316) (lf 103366442524820) (lf 103366442524820)) (lf 7315628109) (lf 68727060930667)) (node (node (lf 87046200935750735069642768) (lf 3309933) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405299277976) (lf 125359358771296) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14832672917) (lf 140203773452463))) (node (node (node (lf 1368199) (lf 16712081633) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 10200743943) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117047) (lf 1843297)) (node (node (lf 99516339658901) (lf 3211553) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 16912449553) (lf 3288719399) (lf 3288719399)) (lf 113263121064070) (lf 66527500738601)) (node (node (lf 6241361947) (lf 3490121) (lf 6241361947) (lf 6241361947)) (node (lf 104465954168982) (lf 12482953274) (lf 104465954168982) (lf 104465954168982)) (lf 5302214727) (lf 132507057873069)) (node (node (lf 1306066984232058915) (lf 3473785) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 104466222637210) (lf 138553901154406) (lf 104466222637210) (lf 104466222637210)) (lf 48934106505241) (lf 13577312605488510992432))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 737287) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260913) (lf 15101272273)) (node (node (lf 86871620378758) (lf 3506473) (lf 86871620378758) (lf 86871620378758)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 136905372803301)) (node (node (lf 14832607389) (lf 3539287) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 128655746220096) (lf 35737953542169) (lf 35737953542169)) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311901) (lf 1117015867454455960) (lf 827445))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 17046683655) (lf 102816082649251) (lf 102816082649251)) (lf 12953460897) (lf 1892455)) (node (node (lf 84628054252200188107194376) (lf 3424567) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 136350717116456) (lf 106114751783081) (lf 106114751783081)) (lf 12175328519692063703115) (lf 61030211084331)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 15033172054) (lf 101717107875993) (lf 101717107875993)) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 68725987057741) (lf 16980484285)))) (node (node (node (node (lf 565253) (lf 17114800369) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 15704563818) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 69825364451415)) (node (node (lf 1712273) (lf 3522841) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 15033171985) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 57731273498697)) (node (node (lf 50031738740763) (lf 3391811) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 12214517814) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 59930565189709)) (node (node (lf 106113677910169) (lf 3375473) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064422427) (lf 136354475212896) (lf 33539064422427) (lf 33539064422427)) (lf 52232641372183) (lf 9372026984762365821102))) (node (node (node (lf 79790579942186610048679940) (lf 1144052860462170336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826474012186542088) (lf 12080021511) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866543) (lf 53332555800609)) (node (node (lf 810733705035423876) (lf 3178789) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243499) (lf 92369177608216) (lf 4228243499) (lf 4228243499)) (lf 48933703852103) (lf 62129453998121)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 139104127639757)) (node (node (lf 93469629776035) (lf 3219847) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 138554169589866) (lf 1548349) (lf 1548349)) (lf 66526963769369) (lf 13577312604388730732592))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 15301640199) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 7315693605)) (node (node (lf 13745439023113) (lf 3375405) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 2214846487) (lf 3490139) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119897) (lf 139650862661696) (lf 66524279119897) (lf 66524279119897)) (lf 62127843434569) (lf 69826572574827)) (node (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 52232909840411) (lf 8120901689))) (node (node (node (lf 1695889) (lf 3293455) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 1612349146718330918)) (node (node (lf 101715094462601) (lf 3359035) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855234388183685070992) (lf 102266661453876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15705145547) (lf 1630363545496281130)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 16107044950) (lf 106115288703129) (lf 106115288703129)) (lf 8855378520966094717072) (lf 132507192090855)) (node (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401697964) (lf 16980386013) (lf 2089087)))) (node (node (node (node (lf 1613957) (lf 17114734785) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 96111964126363120197550110) (lf 69825364418639)) (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 15435874321) (lf 12685025453) (lf 12685025453)) (lf 47834057990211) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103861782) (lf 126456051843126) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1540279456911376406) (lf 62129856946281))) (node (node (node (lf 6198790635083801870468) (lf 1144050660901912768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 12482723847) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 12986944728738600517664)) (node (node (lf 30238650343447) (lf 3162407) (lf 30238650343447) (lf 30238650343447)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 99135754527523827993837576) (lf 128108608659657)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 14027448519) (lf 132507057823917)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311931) (lf 139654083887216) (lf 68723839311931) (lf 68723839311931)) (lf 15101272217) (lf 16175177961))) (node (node (node (lf 1679493) (lf 3211529) (lf 1679493) (lf 1679493)) (node (lf 58826892337187) (lf 15704342535) (lf 58826892337187) (lf 58826892337187)) (lf 11806208974138999439392) (lf 130307766132901)) (node (node (lf 48929945346057) (lf 3178801) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446959) (lf 109962437656616) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 4228112407) (lf 3375457) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 125357748158536) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 62129856897103)) (node (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665309) (lf 1558296054712582170) (lf 16711884985))) (node (node (node (lf 1433759) (lf 3424531) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 12214255633) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 131407277777095)) (node (node (lf 101715094446217) (lf 3522875) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074917) (lf 12080332852) (lf 4094074917) (lf 4094074917)) (lf 5167996997) (lf 131407546245291)) (node (node (lf 35736342749209) (lf 3539303) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280857) (lf 15033172058) (lf 136901614280857) (lf 136901614280857)) (lf 1810649) (lf 132507192058031)) (node (node (lf 88859811120685952352403462) (lf 13422862408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 1135030266232406172) (lf 210015244501054))))) (node (node (node (node (node (lf 1335429) (lf 17114718399) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 15033171973) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211759) (lf 53332690034719)) (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 12886089792) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 130857454854310)) (node (node (lf 7969822190145161576584) (lf 3375425) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 130857655943338)) (node (node (lf 53330676293661) (lf 3506539) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084382990303170461848) (lf 16643981402) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1613973) (lf 140203773485263))) (node (node (node (lf 581639) (lf 16980517089) (lf 581639) (lf 581639)) (node (lf 31338833174537) (lf 1187847) (lf 31338833174537) (lf 31338833174537)) (lf 140200686117051) (lf 123160269275294)) (node (node (lf 10182728842672787832836) (lf 3490079) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8707709976289488486564) (lf 16107315312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217785703672605851654) (lf 62129454227529)) (node (node (lf 2214830107) (lf 3408201) (lf 2214830107) (lf 2214830107)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (lf 5436465223) (lf 132507057873125)) (node (node (lf 2617548835) (lf 3408249) (lf 2617548835) (lf 2617548835)) (node (lf 103916399583387) (lf 128658296356966) (lf 103916399583387) (lf 103916399583387)) (lf 66526963769431) (lf 62129722499121))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 13422878792) (lf 128104447385737) (lf 128104447385737)) (lf 9371806279240076607646) (lf 15101305041)) (node (node (lf 47832447049751) (lf 3408169) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 136904835915977)) (node (node (lf 14832378013) (lf 3424599) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977629) (lf 123709622395033) (lf 991285))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 12953559225) (lf 127558718357668)) (node (node (lf 84628054252200188107210772) (lf 3424565) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91880723694654925561987088) (lf 126455112319016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829979607107) (lf 9150666052578913616040)) (node (node (lf 12819112095) (lf 3514795) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (lf 114912858317001) (lf 61030076833871)) (node (node (lf 30239321546787) (lf 11274616837) (lf 30239321546787) (lf 30239321546787)) (lf 106115557138589) (lf 53332555816989) (lf 68726792364093)))) (node (node (node (node (lf 73733) (lf 17114833137) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 15435874309) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956063) (lf 69825498701903)) (node (node (lf 1187977) (lf 3424537) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 1187926) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 1908841)) (node (node (lf 50029859676187) (lf 3506497) (lf 50029859676187) (lf 50029859676187)) (node (lf 101167217803412) (lf 102266795671606) (lf 101167217803412) (lf 101167217803412)) (lf 100344827939109294114947140) (lf 62129722712141)) (node (node (lf 87046201075363972919820304) (lf 3342701) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (lf 120960776175764) (lf 9372026984762366017742))) (node (node (node (lf 1630343) (lf 16712081601) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 10201653272) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309487) (lf 53332690051161)) (node (node (lf 10537345173) (lf 3277089) (lf 10537345173) (lf 10537345173)) (node (lf 4228259887) (lf 16912621692) (lf 4228259887) (lf 4228259887)) (lf 126457260597382) (lf 57731139051561)) (node (node (lf 2214830101) (lf 3539273) (lf 2214830101) (lf 2214830101)) (node (lf 101167352037526) (lf 12482986042) (lf 101167352037526) (lf 101167352037526)) (lf 6375989323) (lf 139104127639781)) (node (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (lf 66526426882073) (lf 111225344864161882050265136))) (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 1106010) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356162593) (lf 15101206689)) (node (node (lf 100065759912070) (lf 3522857) (lf 100065759912070) (lf 100065759912070)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 132506789388489)) (node (node (lf 8117414157133615939732) (lf 3359067) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023605) (lf 131954281152576) (lf 66524816023605) (lf 66524816023605)) (lf 8781650092566125297862) (lf 9298240007367613317292)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 95507501207548606221221916) (lf 52233044189259) (lf 2039929))) (node (node (node (lf 9961593105864873607174) (lf 3211535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 17046757502) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 61029942616135)) (node (node (lf 84122774184073) (lf 3473719) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 12175328519692063694914) (lf 59930564976683)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 15301640278) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 56628540153895) (lf 12214255621) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 68725987057693) (lf 16980353213)))) (node (node (node (node (lf 1122437) (lf 17114800353) (lf 1122437) (lf 1122437)) (node (lf 8486322021408760414342) (lf 16107044869) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705567) (lf 52232909938719)) (node (node (lf 1543675923) (lf 3162395) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 15033573472) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 57731273498665)) (node (node (lf 50031738707987) (lf 3424579) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930791) (lf 12214550582) (lf 34638441930791) (lf 34638441930791)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 106113677893785) (lf 3408241) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638576050203) (lf 138553498501216) (lf 34638576050203) (lf 34638576050203)) (lf 1540282755513507910) (lf 9372026984762097385646))) (node (node (node (lf 79791760533807327459983364) (lf 1144052860462170304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 12080701492) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866527) (lf 53332555735073)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 98966247473176) (lf 4228243495) (lf 4228243495)) (lf 57729796874311) (lf 66527500509225)) (node (node (lf 6241624093) (lf 3490125) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558581) (lf 128655343566906) (lf 35737953558581) (lf 35737953558581)) (lf 7449862223) (lf 139104127639725)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 139653681234026) (lf 35738222026805) (lf 35738222026805)) (lf 66526426767385) (lf 16175194349))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 59930162274341)) (node (node (lf 31338296188951) (lf 3457325) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695688749) (lf 100066832859176) (lf 62125695688749) (lf 62125695688749)) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 4228128799) (lf 3539291) (lf 4228128799) (lf 4228128799)) (node (lf 35737953443865) (lf 13422477384) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192783) (lf 62129856929871)) (node (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 1558297154291458122) (lf 1693419987324829752))) (node (node (node (lf 1302663) (lf 3326223) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1450199766641705027) (lf 1612345848116068390)) (node (node (lf 119307280507017) (lf 3391803) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855301943827497320592) (lf 105565196386356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15705161931) (lf 1630362445917274154)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 16643981398) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609906966672) (lf 140203907735787)) (node (node (lf 56628540203047) (lf 12885426181) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697948) (lf 15101304989) (lf 69826438225983)))) (node (node (node (node (lf 1105927) (lf 17114603713) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 96114251527134608588390430) (lf 69825364418591)) (node (node (lf 15944596496403) (lf 3391773) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906250925) (lf 15436226662) (lf 15906250925) (lf 15906250925)) (lf 56630151012419) (lf 66527500755017)) (node (node (lf 10604478619) (lf 3162439) (lf 10604478619) (lf 10604478619)) (node (lf 1396146674501730326) (lf 128655075131446) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906611405) (lf 68727060930637)) (node (node (lf 8264866511433774596240) (lf 3506545) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414163272302936090) (lf 131956697071716) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 12617996333166656798742) (lf 62129856946225))) (node (node (node (lf 7379382255801213173892) (lf 1135043461647171776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 12483354682) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751548590) (lf 12986944728738600452128)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 109961363914776) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877768) (lf 128108608659625)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558569) (lf 139650460008506) (lf 35737953558569) (lf 35737953558569)) (lf 14966989007) (lf 139104396091597)) (node (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 138555109113976) (lf 33539064504365) (lf 33539064504365)) (lf 16711885001) (lf 16175177937))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 15704580202) (lf 58827831877675) (lf 58827831877675)) (lf 12953575613) (lf 128108474179749)) (node (node (lf 48932092846103) (lf 3211569) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737416605737) (lf 11274993704) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443753096) (lf 9150666052579048063176)) (node (node (lf 6375858207) (lf 3408225) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719541) (lf 126457259802696) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 8412526040113556504708) (lf 1089553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021045) (lf 1558297154224209946) (lf 136904768684216))) (node (node (node (lf 1695903) (lf 3490067) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 12215001142) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 131407277777063)) (node (node (lf 6789122479188201341064) (lf 3277117) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557072917) (lf 123157382692916) (lf 3557072917) (lf 3557072917)) (lf 6241755211) (lf 130857723322570)) (node (node (lf 53328528793625) (lf 3359083) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288604825) (lf 15301640282) (lf 106115288604825) (lf 106115288604825)) (lf 1777861) (lf 140203907735759)) (node (node (lf 96218610196643) (lf 704517) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 1826911) (lf 1720444884026638398))))) (node (node (node (node (node (lf 1335431) (lf 17114587327) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 15033475168) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 53332690001999)) (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 13422362641) (lf 7315267629) (lf 7315267629)) (lf 15369576645) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 3408193) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 1941613)) (node (node (lf 53330676293657) (lf 3539307) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405433594024) (lf 16912449626) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14832836805) (lf 140203773485231))) (node (node (node (lf 1122439) (lf 16980517057) (lf 1122439) (lf 1122439)) (node (lf 57728185999399) (lf 1105937) (lf 57728185999399) (lf 57728185999399)) (lf 106115691372719) (lf 139653010940062)) (node (node (lf 10182836931262867980292) (lf 3522847) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1433647) (lf 16643981329) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 62129454227497)) (node (node (lf 1946378261) (lf 3424585) (lf 1946378261) (lf 1946378261)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 139104396091627)) (node (node (lf 2885984291) (lf 3424633) (lf 2885984291) (lf 2885984291)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 53332287348761) (lf 62129454063665))) (node (node (node (lf 630789) (lf 3227907) (lf 630789) (lf 630789)) (node (lf 128105521225897) (lf 704519) (lf 128105521225897) (lf 128105521225897)) (lf 1581121) (lf 123709890896033)) (node (node (lf 84022336846697872777953286) (lf 3424553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 136904835915945)) (node (node (lf 12684861589) (lf 3473751) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136281) (lf 125357211287616) (lf 66524279136281) (lf 66524279136281)) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311925) (lf 136904298930329) (lf 1024101))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 16912449543) (lf 129204227498147) (lf 129204227498147)) (lf 12953559217) (lf 129757741613220)) (node (node (lf 84628054252196339615170568) (lf 3359031) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 91882494582086001678942224) (lf 128654135607336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 14966595743) (lf 3539297) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (lf 123709085573321) (lf 61030076833839)) (node (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472885) (lf 68725718605901) (lf 1711436585126035516)))) (node (node (node (node (lf 172037) (lf 17114833121) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 15436128358) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148527) (lf 69825498701855)) (node (node (lf 1319057) (lf 3473689) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 737297) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 43435608825923) (lf 62129454243941)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366241058964) (lf 105565330604086) (lf 103366241058964) (lf 103366241058964)) (lf 14027432139) (lf 62129722712109)) (node (node (lf 88521357631641) (lf 3285391) (lf 88521357631641) (lf 88521357631641)) (node (lf 34638710399019) (lf 128657893703776) (lf 34638710399019) (lf 34638710399019)) (lf 52232775721031) (lf 9372026984762366017710))) (node (node (node (lf 1122313) (lf 16711950529) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 11274616839) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309471) (lf 53332690051105)) (node (node (lf 12147957909) (lf 3391779) (lf 12147957909) (lf 12147957909)) (node (lf 7449485359) (lf 17046683665) (lf 7449485359) (lf 7449485359)) (lf 126457663250566) (lf 66528037642313)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 130307900350669)) (node (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (node (lf 103366643761306) (lf 131957099724906) (lf 103366643761306) (lf 103366643761306)) (lf 66526963769417) (lf 13577312605488510795824))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 15033171975) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738222010417) (lf 8302034753247350751392)) (node (node (lf 100066162565254) (lf 3260715) (lf 100066162565254) (lf 100066162565254)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 132506789388457)) (node (node (lf 1302559) (lf 3391835) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 136352327729216) (lf 31339638497305) (lf 31339638497305)) (lf 1712209) (lf 1957999)) (node (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 95509714816837451367415836) (lf 52233044189211) (lf 8121032793))) (node (node (node (lf 1302673) (lf 3244303) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 10200743953) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 61029808136231)) (node (node (lf 101715094462613) (lf 3506487) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 139649252048936) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 61030076604459)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 15435874390) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 30239724199971) (lf 12214902838) (lf 30239724199971) (lf 30239724199971)) (lf 139100905971869) (lf 12839492372788972978204) (lf 139104127525053)))) (node (node (node (node (lf 1220741) (lf 17114800321) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 16107217008) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672815) (lf 69825364451407)) (node (node (lf 1812127763) (lf 3195163) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 15301640209) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 66528037642343)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 123157516910646) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 123705863938201) (lf 3441009) (lf 123705863938201) (lf 123705863938201)) (node (lf 1414164371881812010) (lf 139653010145376) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 12617996333166656798742) (lf 9372022478413690945710))) (node (node (node (lf 79791760605864921497911300) (lf 1144052860462039232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678565896) (lf 12214255623) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833775) (lf 53332287299617)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (lf 99135754527527676485877828) (lf 132506789404901)) (node (node (lf 85837127663781805736280084) (lf 3457359) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813353) (lf 131953878499386) (lf 31339772813353) (lf 31339772813353)) (lf 100949364644900102929465414) (lf 139104396091621)) (node (node (lf 24741763391523) (lf 3391869) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738222026797) (lf 136355548954736) (lf 35738222026797) (lf 35738222026797)) (lf 15101272265) (lf 132507192107217))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 15435874311) (lf 32438747504683) (lf 32438747504683)) (lf 11806208975238779502624) (lf 13134568226422339960868)) (node (node (lf 48930482233367) (lf 3522861) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416622121) (lf 102265856147496) (lf 35737416622121) (lf 35737416622121)) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 2080595991) (lf 3178845) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 13422510152) (lf 66524816023593) (lf 66524816023593)) (lf 53331750395977) (lf 62129856929839)) (node (node (lf 125906229502117) (lf 1106053) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472891) (lf 1558297154291458074) (lf 16712016089))) (node (node (node (lf 1433735) (lf 3358995) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 12080021521) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 13208364209916567142438)) (node (node (lf 88520954912905) (lf 3440955) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 1630363545428901930)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 16912449622) (lf 101716973658265) (lf 101716973658265)) (lf 8855446076609906933904) (lf 140203907735783)) (node (node (lf 88858040197222780681601030) (lf 12885991488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808194401632412) (lf 16980353229) (lf 210015244632158)))) (node (node (node (node (lf 73735) (lf 16980582641) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 16912523388) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405495) (lf 140202833862863)) (node (node (lf 29138736029715) (lf 3522845) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 15704342545) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 66527500754985)) (node (node (lf 12483526811) (lf 3227975) (lf 12483526811) (lf 12483526811)) (node (lf 11437260579666835849238) (lf 131953610063926) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 8265006124671624773776) (lf 3539313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1414164371814563866) (lf 136354743648356) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1540282755446259734) (lf 62129856913489))) (node (node (node (lf 7379454313395251101828) (lf 3162371) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 12885426183) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588751548574) (lf 12986944728738332016672)) (node (node (lf 47832447000599) (lf 3227943) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 10201251864) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485861384) (lf 136905372803303)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (lf 16040730831) (lf 139104396091565)) (node (node (lf 55528357437477) (lf 3506557) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860085) (lf 139654620758136) (lf 68723570860085) (lf 68723570860085)) (lf 14564270233) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 16107044871) (lf 58827831894059) (lf 58827831894059)) (lf 12953575609) (lf 130307497435301)) (node (node (lf 48930482233353) (lf 3309873) (lf 48930482233353) (lf 48930482233353)) (node (lf 62125695672361) (lf 11275026472) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 9150666052579048063144)) (node (node (lf 86441664369572614550798358) (lf 3440993) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974313) (lf 128656283091016) (lf 101717107974313) (lf 101717107974313)) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 8412526040113757855876) (lf 1187973) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021037) (lf 1810525) (lf 2072701))) (node (node (node (lf 1695919) (lf 3178773) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 11953832472922519257092) (lf 128108608413863)) (node (node (lf 7969714099905612644488) (lf 3277119) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 125356405981236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 130857723322538)) (node (node (lf 53330676293663) (lf 3391851) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184553) (lf 15435874394) (lf 136902151184553) (lf 136902151184553)) (lf 1777813) (lf 140203773485287)) (node (node (lf 100616656707747) (lf 1089622) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 53332690034775) (lf 1720444884026638398))))))
set_option maxRecDepth 524288 in
private def p2477948 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c19980d1088e0d544f28207141a314c502882118d22872629c44707f61f5c6348a1d103e202c50a8a2118a631de2de89f898d3276c4e9800b0f8e28242de81d5007a0c3418482530b1202c414d866900c61ce417a4c39987230ee4f4834b187530e619987dd0d1a274c009800d18e230841fd82cb187227941aa89f5105e205c416845d140a288450a83090b2206b44e1821310ae1b144918cce98731a34009800d19161b1c4fc8c39141930164b889c51245112e4fe80bf017a035c05a89ed089628144108a1d0f9227a46388c2107f60784602444b93da112c3ed8c69030e27d44118a1d0f9227a46408c5c98d3003c00680eb1112215c4e18c6913ea208c40b8a1d144232dc2c84c69801a003c075888d109e2424444885713860cac1fd84550b2228844058431143a0eec4f8444b93da112c0c389f51046205c1b48a1d144218243e489e90fba1a3440b8a2106d200440068c5d18420fec22e81e10ff60c244e1823d10ae279446182328897003400780eb111e2144464888d109e257c4448857138627b422589f5102e20b41b48a21142a1f7465d860913e21fec31f87f718d2104c2ae8759000231dc4fc444b801a003c075888f10a22324446884f12be24244448857138627b40088cd313d232c41e38a1d103e202c50a8a210c121fec31f87f707f6102c22585550eb20cac0008c7899a700440068c7118420d8c1fd81e10fba115434683b304660c2411e89e498a7004c006855d0d32314a668c76d0fed333e4fc855d097d33361b187dc81bb215c4e187fa81af035c06e89fc99971ce403148cd90aa2332463c9a9118d33266038674998f18343ff49d186b60d4c1ac89e513d227d419989d0998b004400682330d1a1ad435886ab13f2285450487c1143a1cdc660c4870cc1329639e8ca498fb10ac62e49d193a20f9c63e49d1861207544e84c3b987627d261cccc1093230e44bc4cc38eb219c2660c68d03c2081c36d8a0d13f2126433a4cbf8eb21a3c3394cbd8932165265dc41f065532e61038684991b10c41d545918c121fea06ec0bf13da02d42d085ad0b4e16ac2c880dd143228144fc8821191a287465bc3fb18e21f244f44c8d905e2084415881513ea287450a8a210ff6270c42b890508aa11641e382e3191a27a265ac7f7196731244ad4cb18022003c00680eb05fe238c4454caf85960202656c84f12bd32ae4718906995307846104ca78c1a18fc294c5290fed31de008800d0d1a1b6c63b48e39372238a4b5c9b912d5329639f806299472fb44614ca181d6327e4d68c9d92ca224264dc7630cf132664e48c97909e23ac18c4c9591ce324e4e289049923213c4d3489593622252647c9a713522422426c84d12fe1bda646c9e519171b6c6284c898ff614d43fc4c8788120c6244bc9b3112d32161eb83aa99030da44e9800b08ba1f243e389e919022822641c9d300161f0c3e287c1141227a450e83e706ba320618481cf001131fe62587fa98fb1f0450e4c7b8ebe1fda63cc36d045a2792631c3dd0755301640a8821144228743e387c9141227a42dc8c2106c61f7463186b913ca30145064c7784662792631c68d102a288410386db141a27e46318499139631d64bb867498e725dc3394c7186c60caa637c851119131b63e0880f143930ee3e48c3a98d71d0c0314c69905a1fdc3af8a1498cf215c4e187f6936f26e44db48e198922382602c011001a0d8c3ee868d18c608cc60289c298cb081c1964c6390561fe43ac8a1498c31ae43ee4c5f8c061fea62ec35d065530ce619823298b7276c00587c30f8a1f0450489e9143a0d7c0ea830907da0fbc03184890e82199a62cc74f0d09315e1f4806298ab0d7c1964c538eb212fc3fc8c49124531461bc87dc989f1d443904c35986a12ea626c7590faa1fe4625c9a3189327144e14c4783aa0c22622c9a7188726a44cb4c41890e19924ecc4970ce127463e18a088003276400089d100da07ec43788bf934222fa479c85711e530ce61988c8987f121c26e4c3d986e232a61dc823143930e625d8c3790a624aa61ac929186721444d587d4986325144d489c8923f268448f4c2f8ec61fe2616c18705c628144128a1498571844250859498531654613c48d0d1130963e58a08984712343384c2186c60cb2467c89b131e233a60fc9c512e13076057837b0fda0c2a60dc4890b120c3c1f28c1987c6018a60bc6650cc6146c39d8062981b15246064c158f1615240404c1384e21c12608c7090de5303e10086c70d1125f64e2897c981b0b3c0404c0b8ea22e32604c22f180f25c4602c9c51185300e06280c317c5300618c867317ff23b44bbc99b12ed2ff6246854c97f702fc18d4bf983da0c625fbc3e117d12fd637f870505461454031486d90da21860278845908a21825f9c7510ce520fe41f800297e3000c027883f1362217a5f7c31913462fb64e288e697d725c43384be98e6a1ccc0314be787a20eaa5f2c4110ff12f8e0f981f517c3000c0368843136621b25efc86d00d92f76100868897b7081c3444bd9815e00245ebc1c706192f56057830c97a72c0434b8b0497a30d345874bcf961e2f361ab8ad497972f2c5b585af16a92f2e2d285a916b12f265e38b0f069a2bc25e3c33b06822bd25e2cbc5173e2ea43478bb6978b2f145cc869717392f1634886a3174d2f0e5b685a51715) (ReplayFast.packedGroup 6 0x2a5443a8dc1153a2a442ef85810cc21aec5448ce799ce203c54a8a8d0bfe365c3ea87c51a7e29e26e0c7970cd615ec6e085810f9a198433386e31b8707546c74dc18126023424384d5145201cc2574dbf80e601540d78dbd89e21c0a43ac5a515191e5e3a78a910bbe1cdc3cb86e70eea1dcc5588a9d103e2aa44128a9510ea16bc5448dbb8d9a330243ac603144a024404680830fee27244e389c3135226e44e28975134e253c4ad86390c7636ec3ea83330ce619c42ea85d703c2149423984f902a213a4499890310ea01b40f58a750d9e09426ddc68d0d3a19846dcc48715111e5e39b874f0af62a44047808d0bbe1e5c35b87770cc22ac440f8827104a2aa45428a950c06121c2c587f7151227244e185af135227144d3895b0c76061c538810706661f5435a87c514ea0ddc53c479780e201cc40687969b6f075435e86649b6b100c3fc4db38eb212646d8cbd90fed36be05f833f1a7210246d6cd4d063536ae35e86609b530c6c601831890df21bc0364da78932166a6d2c6b70cc1368e3e085f31559368653c83731509365e4d389a912be365a6cfc6b50fa93676048808f104e2a943578d6d12be258c4d48965134e27343ea87fb06660fec2364d9b996618ea6ccc1870c7632b665687d490830d6c4208a7499cf1abc6734d979ada339a6cac96512c5364e26a8a889b2320346bc4d8f8f8a29e26c6c8151ae9362e3e48aac9b1335cc6c3c08f011a0dec2e08d769b0b061c69c8d499b0618ea69fc3591a9229c40578d3e9b0722444ad4d819aaa19da6bfc7a91afb270c6bdc9c5132535e63e08aac9aef02bc0834d758f822aa26b9c7c914f135c63ee8369107135be3a886709adb15742d7863890a7214c4b14d6b870e02bc1c44d69830e29c26b3c3ab1501359604980910fd21efa6b1c74f0fed213e4ba884f1ac327243fb4d5f830e18ea6aec1ed0ce5356e2ae86389ab3102464c8c2c9aaf2724475c9a911d535564e48d53935225d26a8c7530dfa2a826a7c8111509214e6898853133935364a48d4b92ca23ba6a4c08f011a0ccc1ac8d47820a29c2656ccad134d35160e082fe9a870b8c11a4d41891a135269fc08f011a01bc51480cb019e0d840834d3d9122268a69dc06f00a2047269cc0bf0b3134de17187aa9a6b0244046836d19c934ce3a987f69a630fec3fd4d2f87661fc2420c091011a0ccc1a388409a5b08343454d2b841a1a22694c18718a5349e41287490fe134962018c5e9a472034558490f939e115442ac855121d348624c8d1f8ec619c268ec6090fed346e3e38aac9a33205c5584d1786c60c2268ac55d0f51344e2ae87b29a23024404682070491343e3b186729a1b0d6c3ea4d0b8f862aa2684c47b092212ea683c0bf1a0b0ff418d48e791ce27144444d03903e2a92680c09b0619310e621888c99ff1d3c34148439366210a67ec18510db21b40364cfb817e166a67ccc05096d33de24c855d19eb1ea4679c99317d727145f54cf18ec630a2677c17f080e1162676c37904a533ae0c3863e99d30ed422a4ce7901a2a9242fc85f009d2106128820714f920fe420883e925f097413085d70baa043c08a84e509c22fc23fec4030ff90fd64d8892e87e70fd402e83f2864b06b4192830c99cb081c1284c5787d6315a671c5190a2e1982670c77b04161a1266bccd719be2b6c3538b5a99bf1acc3528ae299bb2d9c3568ba299af335c5ce4cdb8cca282a66cc34f006203aa66bcb610d5a2ba266accd516ba1ab45724cd58d261a5456d4cd387ce0c2a667c4a90d05191e323858c998b162c26e4929933624a265bc4870b19329e1fe8c8383c20c62640c4110b2130a620487f891930784196485790ae25042ca46378c6e286461488c913d21f2c3e48a09143a1b4c41189e5069227d2464c7d7119130a6199800113c223fe2e087dc8c6f286447f89e9000227843e587c9141228742e0881f101620844118a15144228144fa89fd0c1218dc3ee86d10da61ae44fc89e5141a168c24c88510b2a224446146378c120044006836f07061f644f689e518b6102417189c31392215c42788c3120a264c4a2823710a208b422c86b3141a07844fc8c290d0a121c31b874f0cc231b638387ae98b71824616c4090ff5307624c86090b222f66618859493a326a44a248ff800227842e088c9800227841bd80b513b6274c00580af020623245ec803e91930dec3ee80af0da2133c504858d0f8e307450e4891938a2502428c011001a1a6c225c2e3046d00062258a1913a20002336c06d083621c44c788fe81af07543678662800327f405f89ed089628640008c8313e900064fe80bf13da02f42258a1901ae003c00687c118b628744f28001144231b4502818701d6224442989ad0faa1ac44068a14800300045028825185a1ac450a4001801e00340c3860901d62224446888f1122215c427885110a625044e1895f119226b42ca85910fee329c3ea840b198a19b40004c3b87de0fb461d4c798d2e31de24c867098d3075436787250cc530b61ac8011001e00343ea89ab135a214442988c9112208dc61680ea8a53149c2944c3b8e7a018a61cc3d10611212e036884b10e9112e4fe80bf13da035c05a844b01aa30e461d4c538aba18fa61ccc3918e230841fd8c5313ea20bc40b882d140a288450a86090b22270c42b895b0c7e157463b4c538596)) (q (ReplayFast.packedGroup 6 0x158e04585628ac3022c2b04037801a00da741c37518710a4604882909c5b0dc47164d358d8e34d22bbc0930aed12be01684ae895700b425544ad805a12b201fc027007d15e604985788ae3024c2b84575812615d22b9c0930ae502ce00b80b285e7024417942f181220bc20cdc08f0335068604781a08077009c01d403d804e00f20cec08f033930360168c0c819700a406540cd8052033210bc02b042d08460158210819f00a406742f581220bd20efc01903bd067e047819e842b00ac10a421980560862109c02b0425122e00d848a83bb00640ee41db8032076a0ecc01903b138ce0478e329d031b4c3ee4e7f838e074413a4e7d8b5a34e2148c29105e939ee0c3834b08a939e603083f89cef35f43fc4e75996618fa4c1c99b130539ce01c81069ce307846134e6f9346312469948e5935223924bfc9b912fd39b624286689cd71cbc37e85110cc139a60b683aa9ccf1ca439580629ccb1c1c3d54e6384d20ea2435c86b00d9398614b82749cbf12f425f846f0901397615c82b70631396e30787fa90cf013c4ac88669cb3184c2ca4e5788ee12da72ac55d1afe34724ccc99913362582729c0bf06720c746a6859c9ca324a425e49279352249c25e48439086000a422c2e5009e211446e4e4f855a0aac18c491993662462726c48d09b5392e0d883a89c9312343414e479afa1eaa722cc311a71390e2e487dc9c830a4c1d44e3f83e619ca71ec5690c9d38ee3b187f69c7309c41d44e37911203a271ac48d1c6138ce0b08139033938c62a784d4928b26a44a285989af71ea44b8cd7b12e125d64e487590d1e25d2717c6db0fb938b60ea8c389c5726dc4ca4e29890a1982713c3b1075204f45fa4e258e0e1eca665c72d0dfd1d1e39d8cca8e8b1d140308746923b26c448e4e238eb219ca710c207065125d64d489750ce5387e3538d369c3b10441cc4e1b97ca1fe470cc403161d385e10683309b5b017c02e8748992712a4344443f817e36b4708443d887e01ec21e4941867e061c69c84551926250270ac61d0ff5384e6bf8be49c2302fc2d5859a9c1f352c3fc4e0d8cee382e4ba89a913921fe2704c0e701ca061c570803116b1381e255853b0a921efa121c5f90bee018a120c24304821372702c6070c7e14942ca4e0388ca11741944e0180be01841f84dff8aba1d4434c870b0f5137f621480c9065537ee59a83bb169537e619e8df787fa0c626fac1c90cc537b60f68ded0ce132be0158cae9be71b2c334486b936221aa6f8cb850b7a2d5a61dca0b18762bfa6f7c7c3153137b65ff83189bd71b5c6624de990262ac26f3c2e30f65379654e868d0d3233145444d938126023424684991b25377618286649acb16f46b24d7386ea35ca4b6c9a912d922364d4888c9a9737744e5492b9a9624aa6f1c82d1509378617184589bbf26a449348f1922223c26eec9770ce1353e6a78ab09bb71d3c37f49638ea22a823cbc7971532258c6854dd38b2a19c46b4c977128d3316049808d145201cc25784da9387312c3fb49a79b9a242a4b1ca8d1bba376c2f98a951522202c558860310462a1440f8aa50fda15ec049808f011a177c4b18dd31392271c4e189a9137227144a2894f120a175c08489a71ab62a246b4848d0b3e165405a85a714e2041407f87d9198935a6049808f011a135426d858b0db629d417184590fb2041c6b44d5b8b46356a6a8c74f1aa1374e6e9859092c7180c4b14ddd9bb617cc54a8a9110162ac43018823150a207c55287ed0f2e15ec2ef8a8d1bba377c54485a30aba18e44b1c95d12c626e44b2894f139a175c2c88109134d377e1998093011e023426a84db0b161b6c0838a7506aa29c26eeca99091a377454e868f0eb2213c6614ddd866628a403987dd0d8a12aa6edc7971a362a626eccd8714f1375e64887d49bab1d3c37e4dc187f60ca26c6c6b90d09339e2da87d48f2f014402a87970bf62ab46738d679b1a2ac2673ca91151a15ec02880550f2e17ec55686130f821f245548a79105620bc6c38aa5150a29c46738a891acb1b4461f4ce78b5636bc53e83630fba1ae46d98a9c98471d6455249a787f6100c6b3479795221e5c6e08aa90fda308c5528d65104a1b34367880d104e1a3454a8a8914ea2ac454285af0c060d5c3ea89a7135227246e987fa984737045548da319ce2a246ea8ab11b822aa42bd8a910bbe2a5461f868d0d76308c54e4dd59b822aa42bd8a91012602344078811152a2a142438c3f09aa1a3436a848d14ea0d5c54685ff0b4a16546cecd3d0fa9339e6e08aa90af62a442ef8d9d101e204454a8a850b5e339a6cecdc115521e643f68a910bbe36746d18a949ba70fec2018a811a760eaa6cecab1155218ac2d786031b3a20ea6e8c7531afe34ca61fc093011a30fa611c7591845371e24685949847024c04686030fee27244e189a9138a25d44ad8d6d1512121c61184d49b831e5c548881f154a371c5508dc10d1a1b4435c86d315122a7453a875110422a542ae880b10462ac454286030fee0b8c6e7c9cb0f6237364cd89989b831fa46e04dcb8d3237262d184990aba12da6e3c07300aa1cb46cbc4f10df91e5e03880730f2e365c55487e910161e5435c8dc18b0219826cbc7e90f2e2a943a78a911b822a746cb8ab10bbe17cc54a86030fee270c4e2895b1ada2a246e2c6bb1981365e6a7857b101e) (ReplayFast.packedGroup 6 0x129a6e8c7090aba3742794c55d0ea61ea2793ca9b14ae21b2792c6b516b53c8e0c380e89e4307ac0f38be09e3f217c78ec5e10aaf155c31c4f1b8cca198415081d89e33338c2b84f1785c6114a78ac237046a06940fd4f1385c6275a788c1ed1a1d3c3e5d7855d16bd3c3642b89a29e17365431c4f0991ee254449783969e0f11dc0da86649e0b360c6ad4f0398621fda780c5911cf63bfe42a89ce9dfb12646e94efb8d96198a77cc2e30692114a77bc41106353bd64e387f69de715242554ef18d721a0a777c2e31a253bb616c87b09dd71054209886c914306fc1db82dd04ba2282774c0b506553b9e08a8bf09dcb157425e4ee38116021c31f4ee197162db42ff8b7c95232a44003891093a70b8c4e94edf91a625f449786f29dbb225c08b4edb82a6025c092811691431c544504ed98312212445644a5804a14ac2528ed780062482639c1ed18e53b5657d85ff15f13b4e5b8877f16dd225e44b8bde9da33b441ab834d15a53b4656c835115e93b3e767834506a22bc2767cad306762b521c8c3910bad3b2e7658ecd16f6184c5b54ecd8c0618245b44ecb972e2de42ff8b889d932e4c2f18b849d8f14f42a384da9d8b0ff41dd84529d872b643538b4c9c4f09c47134ec18ab615544364ebf8f82254a75ec0b107ca0c2a75dc0bf0b393ae675c8ad506b62ada75cc347068a2aca75bcb1d0e222c6275ac16d02393ace1ad8031046d3ac65cb85e317113abe3a380631d5b12243334eab85920b340d94ea984161a2a753cacb158e37fc55e4ea58a7a15da751c5ab1a713a860c3863c9d3f151c2574e9d971e178c5c04e939c323a4a74dc40308222c3a70cc7fb1d22386274ccbb50e222e8a74bce91163e34cc58e4e958ea21bc2749cb27185a2c32536ca6d175e1c445ce4e9188221fea747c55d006212f2313c019002e0c32311c62700fa188a746c7b90f761bf2745c17101953a266a6831c9d0f3a1c74485af0b6a2b0a744cb590b662af2743cb93159a16c45b14a5989061352526ca591499302e6058b8e99871a9c3588b9e807f023401f4c85989a2b5419f8ab2989b0d5419e8ab694db1c2c38b8b9a94d302b4090814c94cb2e2c2d98ac494c32e2c2f18b7c94bb2b0405f8b1494b329645b585ad158529662d285b3157d29564ac85a51341294648885e312b11326342868b09921b92526cb9316ea169c5664a4995fa2be42d28b06948b00b4015868a948306c419449d5835e275251ecab506de2bc251cc68f15c928d658c836f158928c6186830b053e076a516c5bd14531b143ee4a2787fa0cf42294a1f8b7a280e36887dc93bb1bf414b870493af061c1aa845a93ab0a4c0ec49d387fa0cf40f68319138b325422949b98912365a4d9c63d13321eca4d8c697189926a63478cc28013285c00449a193fe26824cdc9f71335263e4f7898e92cb287c4b24959940e25624a9ca1b12a5253e511894e929b284c4a6494993f6252249cc9eb127124de4f18936926b283c49a4931941624c248ac9e71229244e4f989129223280c4884903883e3212040c9df010123ee4ef890291eb277447d4027802a009a00ec9d50039002e00588f485230af4148403f802a00fa01dc015007500f600a803c806b021401a4033810a00ca01bc085006d00d600f80348067007c0194037803e00da040c9d70101001e00380808013298400449a1949200224cdca410011263e51c800892cb29a4004495994a200224a9ca650011253e5368008929b29740044949948a002249cca35001124de5168008926b2964004493194aa002248aca310011244e51e80089223293400449039452002247dca27001101de03b800880eb01d4004402d805a0022015c02b0011009e0138008803b007400448f593a6002203cc079001100a60148008809f240c02740039206000a036c95900d921964c788649093263c42448479342211a45bc9a1116d220e4d0888290bb268442e48d9936624c245ac9b3116922064d98880917726c445d488593622212451c9a9114521ce4d4887288eb26e423a41ab937206aa09bc9b9026d02664dc809891af26e44a748d5937223d243dc9c510f521a64e2886891a727144a6428f92220a3a44ec9111139057e488815e90ef244443b48b1922223ea449c911112522964b288a48a1b2594286487d92ca21f2438c96510e122be4b28952914f25944a44537933614da450c99b114114de49b8536914b24e429b450d926a143223ac91308e9228e48a84748577236415d428f91ae0a3a450c8d5051d227e469828e835722bc0d5489d916206aa0afc8a702bd21f6452815e90f722840af48799146057a09bc89d026d21de44f8136813321e404c487390f60262438c87d013121a643b809880db21cc036486590e201b2027c869009d218e431804e9093219402740039092000a423c8470005306e00d8c1a980700846014be380462f8a703c02d1c0d30ee39b8c3a9bd716f46f54c798ea231e2649c6bb19253a161b38dfc982b00b460a42e781120b9a174c08905d106260438188831b021c0c6418b810e062a052c00f0149029e00780a685cb022417241c38022070a063c021018d07e601181f883ef008c0fb41fb804607ea251c0250945129e01284a6894b0094252447f802611fa240c0130901157e045855e806b003401a4033801a00ca054c00f0151))) (q (q (ReplayFast.packedGroup 6 0x202c86650e39d7e27dc4f78335000a115467483b321c543a63618684a1cf09bc1d850e59fc600ca871c3ab122543861678442a1bf0f1c22950dd866a101c062831a9edf06f47b750db8c3612542ca50d982ee03fa674c33507fa33a286bc7530ff1400683b89e3000a400484f50d582c6033a869c6c70fb941de0029095000a427c00289a11d7e27dc8698a0713de00142d389110bfe36bc83b50d39042001484f50d18812205451150cf90422592866c05700b617ec81548e781ce239c18e50cb83da126472950c98ed221aa863c01b00321a3433250c58832430e05d831aa15b006c00c86cf0cd1429630187fb0bae0fec08483aa91fb212447e4ebf9d7e429485650c19052281a800c5bb200142b60028965215a42fe002909b12a542960028ebf1046259275fc0051d7e1f2449c4ebf800a429475f50bd88e2139a85dc8f1063942e60628598a16f2fb418e43cd909223f41e650b5802e00641868465061d336e346801b00321a8c66d50b389323842852c01700324292858d00112c942be3e18952a15b005c00c90ab87ce0c3a854c5a10b5e400450350a78c4e27aa852c3750619428e1e883a8998f1d7c6634e4f9c9e1ec2097c459025e114a697c7071a5d42863af860d0fed36c630d8db0a13f1f244b2509d8bfe356a84dc7c5127141e600286bb0daa41e449a50998f82259284bc26f0dfd02063108080a12b1f144a950938d061a243bd8210a123016400a8019211f093c12982bf05e94236171822ea117373468950899056285a843c2e3144d421624c8d6ea107041c081908182c6067a83fc7cb127141f626c8fc309b941ee4058964a0f307b448a50779016288a83ac6091d2541ce398872f00c541c61bd906f815e0c2a836c59b20d735a433a506983da02fc24c86a1006238444a3894b18de224c478823501d2113418f50678a7612ba832c49f09422f82831c3ed07de018a830c3fb0755417e2b784daa0bb02fc568505b87560a541d850598776274a82bc3ab075e0b1c730505583aa198a829c2e30d621ec2828c3cb0302116a827c31b206e101c435504d86c63084194842f0195412e1b183611499412621883a888ff13ec23f504783aa1cc43978309061a051c0315045952a001c4ac504386c60ca281dc02510c240ea820c9710f5540fe1b98c38a07b1e24404503b8a6240e60ae8bdea06f0c6c15a831ca06b12442cd5033840e0db41274c199d7a3062818c03909b140be32d865d0a3d40b6003802899a3185c66840ed890e163407d80ed065540ae00b801b0b1940a62da85ab16e9409e2448da4a04b022c04284bf150d408e30b87f6a043184c5b64db18ebe12546d8501f8d462b8a80ec0e92037224c4a550198e2e1eca80bc82f1505029608a810f0149405616d8452a027100c7fd50118a8212aa7ffc3491ffd403e6a98c76a01b274469c500b9276157a804c08b01121ec2209c413200f1d843fc4c6b8e8231aa802cf5b03822a5a801c72d0032006c3335001802e006c2f9858c9fff100c7fd8eff0ff53ff61a88349169d3fee1da8f169ff31afc3ee4ff786aa3e32795c5b11e553fd62ae85b11e5a155c31f85ed1f893fce16f87b29fe30abc15b82349fdf177c6974fed86aa061c22c4feb83ce19ca7f4c51109153f9e2018f869fcb1b446204fe390ba218a7f0c85512cd3f3e7e784b69eaf06d47ab4fdf89221652099c185026618ea7d3cfa703153f762e48a029fb71c743d44d4b8eda125c6a58cd09fb30b7c38f87aa9faf1a343ee4fd59b9a1eba7e9c9d10b3d3b060458ec09fa316747e7c891124528a62e48a289f9b234c4ad4fcb88063be61da8ef89f93100c3fd4fc78c7e3c747e2c17d10d93f0e29d85749f83208c5914fbf8e4a19827dec66713aa1c0a7ddc6b70e6e198a7d7c5e51f5d3ee62018fb7876a39ea7dac5a3026315746ad81310c7d3ece3968bb09f63156438687a89f5f043c2eb4fad8bae13f42ee4fab91ae17727d4c031097506260c48fa790ca22b27d2c63f0a0618ea7d1c20f0d153e8610483289f3f04ec0594f9d87323e6e46a89069e5700c425e8f2b097d3b96012801f1dca290a7ccc72d0fe13e5e39686669f2b088433b4f93806612f2776c7611dd93e4620a841317bd3e3e2a8849509793e362018f889f171a3435586b515fe330457b45718a1e15c27c4c3bb1f0f061c22a4f8594f2001c49c4f8382ae025c08c4f8182b605540744f7f800e24527bec929096d3dee0038952937f26fc6ca863a8aaf17ac2ab4f79812a16627bbc763175122ae4558bdf0312154431f4f758c122dd27b9c5c1157d003e007800d0002039a7b8c4870cd13dbe0dc8bf09edb025c2cc4f6b8a6616527b4c61b17b233427b3cb050eb22c027b2cb030ea62c127b1c763171d3d865c88753171d326664c87f89ebf06c41394f5d96a60ff45924f5b810a022411b4f59855e0adc1174f5788ee199a7aac9f7194a2fa47a64f538eb22d22467c119119e098a7a8cb471e5e1b2c3ac8b4c9e9f2e743a98b9a9e9b2d2c3a98b4c84571ea411587ae9e971eac3d482d91d813d2605f8ab29e8f00c411a4f458de613fc37b4f438e4a3cf27a0c7310ccd3cfe01884be9e7b1adc3314f3b8e32156c3d44f398ee61a0a79bc8b1139d3cd65c6875917213cce3ac8be49e631ae43324f2f968e1ae45a44f2d8aba16c431c4f2b88de) (ReplayFast.packedGroup 6 0x3cc2709ce1312a61cb47984ffb8e9e1d6452289349c27202c7094f5986160c3c1bc81da9c270014014802b1842263c47d8be907de1c9c00487350e5a1c1c03a8077004e253c7ac844305ea3fec18583090276076c63182511042244c34686c70db6256449a89490eb215747094ffb87de0de40ed8f8781620c3a7accf311046254a798c7c312613bbe30486389d7f15a428f4eb58b3614c42cc4cdb83d63d643394bf1837e06ec5f84a2386ca107c7104a1b86ca0cba50bc0bf01c9284e3c19096941f05a40654a0b8c2634ca503c6c3197127fe40f896493f717fc2ca4627817a189a4fbc1130802057a313c6150b31005e16e81bf045d00563ec84dc800b001400b8a0b20fe00143138017141600541b190ae919302d446449f38c261662313c01714160014313907e93cf184c3fd49398bfe1662040c7c712c9015e363903280370b0417a40198f72202200bc01b0032015c50d8081002e285c39b8df2802f001402b8a1b13ce24d404090031426006c00c87990ea224e4334870713e6208c4fb9091002e24524f9c019003624e433487070102400c509800500ae286c4f389350ea200541b68369122a27dc00bc69b05c6005c3d54939800a015c50d89e70da61b444fd89150d1a02048018a13126a1d444108a070aba208c4fb82e3002e1ec202dcd690b35005e00280571436005c49c834913ce016c1fd80812006284c49a8751002a264c4cf8c4910aa3fec48984310ff2288a4f7c2cb0425279e00d80191e61016e00d80190cca02048018a13000a24d44f3805714361b4c368891513ee27ec346801500b60b8c0f087511042202c5038a230aba343c4b887b093cf020402b88231435020600280571436005c84f8938802f005400b801906c60c3202dc7d90651015e0028057213101664db890680af015c1fd8f8713fe283c00c801b0cca1aec4fd80050d6e00244f3891513de431c00a90a90faa26bc42a8059144610ac78b89f680b300144f3891513de431c4ff8a0f0032006c33286bb13f642a43ea89a31892400c509805707f61adc86b800880af006c00c89ff141e199c38386650d7627ec00286b70012279c48a90c700ae1d3c84c89ef000a42a43ea89ab1b9a1eac3d482e30aba43044cd4057800a42644ff8a0f0032006c33286bb00b2015c4f986670e0e27ec00286b70012279c48a89ef218e1f3400b90032152284c3ea89ab134637346248081217e016c1864081901202044088a071dde27da02dc0050012005451190bf0ea60d7475f4059802a01fc1078cda80af015c00d801913fe283c33286bb00b200141d8805b04ea01fc1628cdb89561a2a02dc0052055015e00d801913fe283c33386650d6e00144f3891513de431c66d8eb51012288c80089ab1b9a015c8158707000a002402c805b14261d2c3a983d70f560b8c4fb405780ae047a75fcdb513ed3ad6002801700323afa66dc0571d6927fe00d801913fe1c1c33349ff800a279c48a90c713de40044d58dcd13fe27dc66d800905c61eac3a8894d2057400c84c5001800a1f542d0907714a93e1e002801700320ecc75fc30f2135336e002801b0032199c39b909893ff001485a909a93df0ccc1a890a693cf00144f3909a93d71d443d549e7802a005c00c89e386be0c324efc2b50556114a00ac9df002e001400c89ff13d640ac4a98cdb142e3afc505830f002a279c8568c3b213100560029001126a3afc5058f8713de40ac4a980150b42278c86387d513462fb45fc50019d7e282c66d8a170036006435b86649d7f001481590ae99b700542d089e3000a40ac4a98ebf13ee336c3ea89ef13fe27ac7c389a317da0c6c00b8019061a0c3c1d989af10aa114c17189e706ee40027c3c0052056254c75f89f713de27fc4f583fd12263e1c84c502b802a27fc4f5801700321f6c1864f87802e00643f7c3dd061d00564ff89eb1d7e27dc4f78017000a006400a83fd12261fbc18783dd21991fbe00a80051f0e1fbc4a94f8793de3afc86889f6802b278c00a40818c3e02024f1c9ff13d60ccc313401593fe27ac75f89f7002e001400c801511d624243f78a1b061a0c3c1bc837b0766245449b845508a60b8c0c38a171056281a3f7c9ff13d6006c00b800500320c3c3e087c312ca282c81587ef0ccd00564f7800506360c6400a8909192242244a989ff13d627bc00d8017000a006418687c112ca3e1c4f18377122a42543ea87c32152282c4a490790cc9425635590c714153e1e4f780051f0d42264f7831b13fe27ac00b800500320c341bd9001926e3e1e05f89a0802b27fc4f58ebf13ee005c0028019002a286c800830d061e281c1bd83b31f0e24da00ac9ef063602d44ff89eb1d7e27dc00b8015000a006418783b308aa05dc07f8937030e281c83bc0050f8242c2800c9ff13d63afc4fb8017000a0064186830f06f20ecc48a845305c642224ffcebf13ee27bc8758a23081241dc84a89ff139e215487149ff93de27fc75f89f721d6288c8008c5b140d42564ff9001140e43ac5118ebf13ee43c44f75077800a425483b85c113c543c647589c918b5383624c81ed0eb23832877c2e321db15743d850e393de400483b89e31d7e27dc19a8057002e005418d80b521c603fa86cc0b521b10a0e1418452a1c705dc0cf816502c2438a875d07713c6001487585c1212943ae00290952002)) (q (ReplayFast.packedGroup 6 0x4486206815ea23f1acc225c03106aa112a88ec3c908a5149e29385350f51078e0f18a8ca2371d4c6da41e390422aa4407882503c62ac4038806f00e6184c548511984e61c125edc6bd17b53446171845a98ff10245fd41e390522a1455881e307f6100c540806f00a21f1453c811d18c5078e55887c3153220a45428aa501220234038805300e631fc53887fb1392354c64881e306660d041ab834d14fa29d453c81d504a6344418482490d1a2a743ca87eb07ba07847af8d0f0dfe2a820f1ca8d03c616842e287d50d5e2a2263fca8d10522a140f185ad18fe0d643ea86af0b6e2a2288bc40b081a432288ac28708a5444e383879d0fe20ecc2295111a0a60b8c31a845aa21f24f42b04def8b523bf26dcc7cb1f09368e4058d1a9b432a9440f8d1a9a8f061c6cd4d3f8d323452662c699218130fe7258210910f023c046806f1aa1078e6628a9d03c616a45448c3f1bdd21063e48f8483c7331454e8db91512210405a8d3f0d1a37bc35e8a751a8e1f544d688a703c6368c7ef41e39a7e1a3442080b5198a2a746f786bd14ea351c3ea89a31b4634fc3468841016a331454e8def0d7a29d46a387d5135631bc6d086b7154a36e4544807100de01cc624888703c637863e28f8483c722fc53e80b5144a276c8878a71017200c442381e31e2a0b8c5428d3118b9221e6dc8a89198a2a7469f8def0d6e2a948818c490d1a210405a86bd14ea351c3ea89ab18de368453e8a250106378444387c514f2443c53880bd006221bc0f1c2d903c608d2887c08f011a0d840824de1816a2894047808d010602e40608a7110de04143b083670ffe102c5424887908202d46628a9d1a7e37bc35e8a751a8e28944ed8843110e37826a3c08f011a351a6f0cdb91512331454e8d3f1bde1adc55291031892368435e8a750d1a210451280830faa26ac4d78c6f10aa378405e803110de1d8416c87ff056a08d26f0ca7d016a023c0468a71018e04140ad815306ce37845424da1998a2a7469f8def0d6e2a9435e8a750d1a210405a8db915122894047808d0106276c05f80c501860d1453887d5020a268c6248bed112236846d18fdf220644245f04da1868a079464387c51b41442620b87610ffd440e44890da9a7f36e45448cc5153a210405a8d3f2212268c6249102a21b078434451038f861f1454c8a792206198c885c1cf11f5440e3e18a990f822ab4396873715422a943cb91031a6544263e087d50f861f1455686af0d6a2a6453c8aa514ea1cdc82a4d3f811e023469f4d51819e0412420c7971aa2440c2cc8db91512024c04889d1114e27244d688410d521abc54c8aa50fee1d3c3df87371af121066628a9d011e02343ea87c50666210453c8d7714e135466628a9d00e601546f786b7154a1e5c881859909e227444e487f71a66354455087c10e5a2ab2883cbd514e136e66dc8dee9a8f0ccc1ad8d46a207024c04785fd0c12193c54a4db9998a2a7461fc6bb187d34fe1998105108229c2662d1031b4634fc4d18db91bde44146628a88a20b224465e4cc58cd633143668487154a364c3ac8bea9b731fcc049808f00de01cc6dc4d3f8fe6024c047806f00e634fc6dcc5a5152a18a43cb864e9a7f368c88187c30faa2a643e087c5155a29e469f8a85104e2a943ac8dd3093236e46c951038cd6024c04680730d1a1a748808a889b47182454a808f0bfa024c6d1864ea20312bc26d50ff883e43fc09d8be6a1ff0d7418550fd87ba0ea287dc7090de143e619689ef065543de1fe8a271f373e6c1cb50f584e21c0a871c30d0612051c87150f3861243c61ec83db00c543ae18683090cc619940a3851b21c70a8c031499190962642803c2ad200d43463638c50a19b0de41bd803aa18f22bc4e650c18b563bf285fc51d0296018a76ec5dd0baa05640958edca16b081434250b194fa001c4c750af96a22cec6fb8b228027004c0088656a15b1a14341820d005942a6058811c926f29c40038936a14f0cd418c509f86520cb484dc16f0195419e26e906709b142663a88b02a12f2dcc5958ef9168142568448319063607b405f8ac6a1232b4c5808af1160a2bd44e98af2a1132fe45b7507f85c221b283cc07100de01cc83bc595183317fc5484005800a3062831c00520c540b6002902c98d700146355073800a41ca823c005208d3abe0028eae9c4f00147134077800a01da03ac00500e900a6002802880f3001403c402b800a00aa016c005005929160028a44848700141214747800a1d1a733c0051ccd32960028ca498af001462b4c17800a305a031c00500c52fd60028bf497d300145f44bf7800a2fda81cc51b091540ce30987f69c2716fc07f49598a2213c24a9c29b05e91116002802b00522564196800512b220441f3807500ee384c22289530fe2160c1855001852609ca7fdc0051ff5254e4ac83e7061200144ac882312a6209c1f3807711f60a8418587c31262075463582f3028211b2709c00512b2208c4a983e711f630e418590330fe2384c82b813b200140ce002807511f6052408e83af0526090a4acc00510522564408894f1046254c413800907ce01dc199837106e60d7422f8915126e263c35885b30faa268c6249033122640e41d487f11c26398281cc00518c601d48155033800a00ac016841117ca26c43a7868b126940ae09f811ca007149c81c500198d6) (ReplayFast.packedGroup 6 0x3644558512d8b4632f2882c08f152a168c30487d5220a268a86fca75151a221c54c807106660d441ab8a79150a199c0e78213011e2a54194832d07f610ac05a8ab10c1216746188590a177221c54c87070e6e3ca615a8aac9bd306b43324de38d663ca26ecc3bb210d0ad63e08aa9056a01cc038806f108233b64438a990da602440468cec9b1302bc6bac37706192f764438a990d7a01cc47d84ab17b934663e28aa899db07546764d0b83aa0dc418442b59aea29d415a8d89153a1a346858a7d2286221c54c8d6500e612ac3444d0b94ea0ad46c48a9d110e2a646b28a890d662a944098ab10d1a378c68c81e10d0a1a243a7848d0fee27244e88dd90b4217046858a709bb329d415a8d89153a221c54c8d6515121acc552881315621a346f18d1903c21a143a787f7139e2154111822700e201bc0398c6122c220b41bd8a851f0a102486f4d19856a29d46c48a9d110e2a646b28a890d662a944098ab11bc601cc68c8dd89bc7023c54a86091519376653a82b5110e2a646b28a890d662a944098ab10fee272447589d11bb216842e08a711a722a326ecca75056a362454e88871532359454486b3154a204c558807100de01cc6309161105a0dec5428f851b2710248534d89910e2a6434f86a11552249e6b28a88856b0ad46ba450785120a1411742b5856a15f44438a9914ea141c54e86b91b121234341874f151a359454487df011e2a5402980550cc2249c552874b1caa1dfc5584d8994ea141c54e888715322a340478a951aca2a246c48a710b6200c46c98aa510262ac46ec84bb08ee249a62cc1e118b1249e4438a990d7219843da88871532359403989269bb3023c54a86092259364e53a8507153a221c54c808f152a35945448d8914e216c401880730aba12f46ef89970f5234663a7892789563bc2283ca8d011e2a544438a991aca2a246c48a710b6200c424c8d19154a157449385069a332a3468c8de29ae742ec4bd4d19910e2a646b28a891b1229c46f4808f152a061c24c85b10c12215c4ad8dd90c750ad64438a9914ea0ad46308a9d1a322a9436587dc9a33023c54a8887153235945448d8914e216c4018855d0a0e377c79f84bd08ee364c5464507811e2a542ae89971bce1ea454287591a310ad6199808f152a221c54c8d65151229d46c48a710b6200c404189db22c22a942ae8d73150a061c1718de7132e26744cf88c71bbe365442a8235046e3cfc25e86410c7e116c22c9051056a0a24283903aa2c3204c6f18ab1011e2a541998a75110e2a646b28a8914e200c40c387c914f20d8c53e915f111231247658c2ca2bf023c54a88871532359454485b101d202fc546515d8b4a24e28adc1af03b523f61ee87f0879f23f41e7515984e21bfa43ac08f10ea2a5289cc0af061d3e360ff83289bd70ddc2df80af1ce537660478a9500e201bc03985e31521368e22a845b055a0b9a4c8c3b319191dc64c88770910f221c55887c31b462aa2685cebb1519221e4438d0a9a771d7c3d84887910e2a143e38c229a6b122c2c64d1b863a328c1194d039aaa1ffa611c8231559221e5468c231a1634ec4438d35153a340c68d4c239a16308c544808f152a37645388609110e34ec6f5874f14ea0d548a88aa522b22a743b18d0309322a845568857120a3e3489c8a80a2b301cc35f915789561a0a8a8c6ad00620d540c382e30aba18fc4af8961118e377c6e682371e7e19546894c239a1634ec4439151184537666ec8d0aa2ab17047fc4deb811e2a5454685a30b4e2a24538836f145a308e54e8deb1845454e143828d08b5453628585050c8134ee68588871a76453469a8a750d5a2a248a8c07300e201bc6dc914f86c628b28a6cd3b153a1a3c3498aa51bd62a2289fc1db061134ee685913f08062a041fd8d3aa297077c0d951498c061fda69dc88700de34ec47d83b103620ca4198836f019544fe443808f152a01bc89f8a9d0f862aa454686090ffe27246a9867303c21f2c6ec8a790196308289fc887227e29d469a8d0aa27f44fc68d5147865245160d681daa27f1fe43e18aa9139e21544e58dcd0f2e01c40378073227e2a048a283b307ba3e1440f83491e2e2a928a2c7f1103e1c1c70f8aa4a27f221c03780710fe6111c1c68441227e0d8c1949143841a23ea8a0c71b10bd44f619e869503da19cc4bd88f1190d25164a289c8910f346c53e888714ea10240478a95227a273c42a87c31552207c55282e31fda29c46ecc7cb1bb1340e3ac8d02a27b44f453e513f80e201bc0398db8a27b01bc0388073011e2a546d08a909cef1d4c73b8e1e9b43180c61648879a16221c6d051378f9a20ea443c799011e111c3f9883b14fa023c54a91371512157454685a3227a29c42e08383110d44f63048409030e037489dc95b0c7d44de53e8409011e2a54049808d00e201bc03985bd19161b6c7c284db0fba0cd4246838314e22a3430485a717f6353475d41e38b7635da047c08f10562aa40f18d789acf184c65e408fa26e111c0f18aad011e359a89cc07300aa13c460988fa811f1e5c0f18093011e01bc03987f3106a16e4314864ea26f078c5568a85105e35d289ac15b0b3144ce3588a74a2630dbc3ee507f85b641fa897c499225b215c491512b816a31c2894c1b10761449e20b87f8a24b02f430e85989ed70d9471045358a6a3daa891c1cf061d)))) (q (q (q (ReplayFast.packedGroup 6 0xaa037c1d90ccd0156726859480a70dbc7ee4051910e2a640288a89012601cc038806f1bc2014c5548055011a29d41ad8a710666221c54c88fb039e2f52046c0550666014454488871532024404681d50daa094a02ac887153201445448d6500aa2a1415a8aa90d1a03643ea89a31892023c4088d788a130d742158328811f221c54c805115121aec54e808f152a1b345528ab10eb2142215acaa900a22a244438a99056a2ac4243808f152a2a3430480d9110e2a64330879721763ca43ea8aa51cde2a8215ac055150a204415a8aac90eb104418c4797910e2a643308665217607548998aa480ab014c06c8054856b0ad438380511512221c6608a9881b301445448887153221d4049cd65155101564438a9900a22a242438aa900aa437c3334055910e2a640288a89090e42ec55288fb039e199434686d50d761f5453a8a9d13560b8c6e687071e52258c3d54053910e2a644938051910e2a640478a95012602444dc8a8500a242ec02a8aa90d96198c3df8813036a1d3c55880d90f2e29f40298a7919da0d8c53a87dd0b4222ac0c383550062276c4e4850893b7223446380e9119208ca455c0551552014c4558a7880a7014c6c5479780a62ab4038806f00e621044dc8a8500aa2aa46768a75067a1e5c4e4888d011e2a546c38a71030e00c48af479780aa2aa402890bb10262ac40488093110e2a6436587bf0e9e023c54a85099a3a2a3206cc0551552014c55687c914f233b453a86a1153a015455488871532014485d86cb0cc612c47ca40559af2014e0288d23011e2a544dc8a8500a2207c55490bb00aa014c4d18c4901b21e5c3f883dd1502100c2c88a8c81b3014440f8d8e810710240f690a680ab221c54c8051103e2aa485d807100de01cc34686b513b629d2029c08f152a26e454285af00a242ec4438a990faa1f141ab8a7901ae29d2028c8871532014428489b90962023c41d910500a22ac40478a95154a157406c8477153a1a643ac8a8d0b46126425b8beb124501462848bdd1552202c0418aa113720364029805100e6015427888fb21ea0fdc5124bdd8a12020c5508d97153a023c54a8aa50aba036423b85af0d5e2a3424c84b71246224483c4a2580e201bc03985810b0a36fc3f8830f10822ab2041c509154a353c55680830f2e1fc2041caa50a12353c556880b15521abc5ee870d0e1e023c54a85af110e2a644dc8a850aba01c403780730766308c54e808314ea1af44edd0551bc1020e0478a95144a020c4ed82e306ae1f544d589af1b9a2154829845b0eae1d5463ac17f19f9308e0478a950b5e157406c8477151a1abc6114bdd97ba2a92284caa50e0e3ca4550850915522f7606c86af011e2a542d7855d08ee2a343e28a7917ba2a74611cc79093233e25eec6af011e2a542d784b118ea2f7453a45099e5201c4039805300aa1d2c405879315421c1c0478a95154a157406c84b1110e2a642be8a8d095614247788de49373014c02a8d19137242ec79488230e9526e668c882d1a322a944dc8aa11846353e38582b4937303646a7807300e2442c3ca8887153201cc4dc510b8962221c54c8d19220b1ae4331888715321ae47ca4d4f902e34665548d7910222aa4558808f152a221c54c8d1914f216bc3e08aad07ce1e5c4138aa50d5e44144e48c911a9e1f5453a8333188d441e30185e30c7144164438a9907ce3e640478a951542370c5464c45988a1f526c7cd8f1551036606c8a8ca0ef00c41aa82368a132a9404791051529036606c8509153a12c483b510595621d4c6bf8dc2a0ef221c54c86651f2b01cc25588fb035a1a2260cc9d50751142606c88871532023c54a86610e0e42ec7948aa5154204c62ae86990ea235ec84240d9910e2a640478a950d1a2a342d180d915521b2c36986b9154a29d454e8499026214242ca8499011e2a542ae85a3128e24a425e80311157361c5384509811e2a54038806f00e63062098c0d915521a34546888715321b2c55286d314ea1ae454e81311562014c02a85090cce3ca4405874a8a131a344438a990d962a9436986b9153a126432d89d50a12307c8428aa10dfe1d3c3384509811e2a542d1888715321ae454e84990d1a1b2c55286d314ea01cc038806f0cb627542848979114e41da284c08f152a168c24c855d124612f44c9908515421bfc3a78f950f6104c624c808f152a15742d18a250106276c304875917d6256c4c98923026218fc3d887a9097a12dc16c82e305be1424018822110c219dc455897702aa272c3ff40d980e201bc03980d91bc2437e443910b1531365e03980550efe365a6e1c6091a6531d615a8aad18ea265c6488d4f8faa0ccc1ab835b150a29c41f3906e81b31a3406c888715321af453a86b7154a023c54a8a8d0b46014c02a86670e0e3ca4550874b0f8a29e463a899719221f54199835b220d31d60478a950aba379c6f18d4e81b32a343e6868d0962221c54c8a9d18ea2a943718dc301b2307c8428aa10cce3ca64438a990e0e1cb479440d9811e2a542ae8a8d0932168c048808d1346248c3ea84bd06661f141248a7903c22f5483680d914e1370e63a87cd09621b8c4438dc315313646218832898eb2a3454e8499011e2a542d1868d110e2a643678a751b2229f41a287d503da31d44d54d918d1a2a3454e808f152a168c24c888715321b3c85d90df220a) (ReplayFast.packedGroup 6 0x3b2c0f081b1035a07fc106820915ba2dbc1c88d9b20262dc437f87030a8a20b43ca50138ec6213c6874d9b8d1a1a543318b6c87232684002841116260fec2018b4123262dd41b48329041a2dbc3f9882f1d962da48d2870716d6100c5a085e31b361fdc4e389b711ae0e443f34d9b8eb220b45b94005a3262dd44d080051682404c5bb83bb212e366c8d391b523662dca8dad19310562dd28d9c7f90e9e1d4c3ac8b7116de46a48d8c72f0d723bc43428e6f03621c128d3cd9b0ff2404c5bb919316ea26843e487c715f22db40e786630d961ae45b9875916dd388e1cb82550dfd366e8098b77000a2d046cd919316ea26844e388d51392354c47583bb0f921f1c57c839716da09540e781b303c2469c3ee8c610d1a1b2c5b78e2316e5469e1998363190e2c4a84bc7f316d22a2c52389fd16d63b2c2f187fb138e26dc46a88d70fce175438384df072e0954497870316e1366e3f9919316ea2da42d085b91ee62dac76581870bc6366c3fd5013800a2d043f9919316ea404c2d085b90b7a3dcc5b58ecb16aa061c3fd89cd1b2a18fc2ae881f16e5404e809800516821fcc1c6919316ea1f7440f88211d961fec4e489cf12da21548d38af9212e2b7436991af8f962db28d3d19316ea207c5b987dd0d1a26845b491a7157e41c405790630fda1fac186858d036a06bc0e784770a222db438186570e122dc28d3c82116d6207c5b980d1234e2c4c84f81ff15ba46b61718feca34f0cfc8d38fe715ba0ecc8d5c1c70611404e0028b4123262dd45b4901315f20dec1b18379157e2c4c56e91a710422daa8d3cda1139e21547f6881f05c62dca809c0051682464c5ba83b506661fcc40f882116e62dac76587fb139e21548098fe715ba0e0c55f4005a3262dd4002882f16d500165b4919316ea268430187fb138e26dc8d38b770f922be41ba80050612073c8d4c7c716d900168c98b7506ea00128d3d19310462dd2779c6851de61a228d2c82316ed00161d9800516d226842f187e70f8e1c1c5b684892347073c33351a18f922be28c9d1930f822dda8cfc585061d09b61368006a33b09540d9519b89061b928ccc1cb07da0c3a8cbc68b0d0a1aec2555195841a07fc371519393421f0c3e28b6d15f2073c756d19307da0fbc7565193861e3e1c2c18c6b0fe146461d7918f82d604728c6c3d507a6018a8c5c6bb0121462633384890b02461e3f8918587c20f7c031518387c231aa8c0c4e110d93ab60318c6b1d5935ae1848d6b061d45fe3c488090a8e1a2a81ec61f207945f620f8328a22b0a3488a428385120a0a8bdc33d03ca321a8bcc11d00c605ac1ef8265075145de3e18afea2eb1f1c8b9c7c915fd45c6199830d1d9d42fe85f8ae30d3e2e6285fc6910d562b92028c051217d433602890cca1c7014487150f380a243ca875c05121d500160288004a0c701448314c6b80a231aa839c05120e5411e02890469eab01447aa4eaf80a23aba713c0511c4d001e028800684870144121474780a21d1a733c0511ccd30ee0288c3a994b01446524c5780a2315a60dc051183530560288c14982f014460b403b80a200ea01ec051007930360288c0c80c701440314bf580a22fd25f4c05117d12fde0288bf6a0570ebc1d4816b205545be4168b50a2db12a4343516b970e279c5e0516980a201c4003802d0d0d459e3938700a2cb17fc65e5163861a071c0145161828641ba8afc3590b5a1f526d3c5a91b4d450e14f81dca2670a841874f7b80a23dea885c05104861d2a882c05103aa4154332851b21c543c65dd84091699437e58b81ed171942ee204831a9c1f1d6434c8e0ea13301448785091853e42160a583f6a0f302ac1b9830aa0eb014436284d709a6172401d506980a22fa437f4f7f80a23dfa54ac051065a1a2454a8684a0cb07541864e6982e639a2816c40908222d447418b3a8aa3125c2a884bca04f0b3410850039f9e166a800c0510be217d40314f958ffe3e3e6aa86729a071d646818cbe9ebf10243ff4da987fa0d046d44273858e09ca794c37f1d02208c6c34f2792f2229c2d1860919793c860f686a10ce93ace24c85ab11f635a42ce4e6f8a8213c2726c6c70d0937be3c588089bcb1ef43274dbf8282066a6ccc70b1605365e35b86849b1f1aec3424d8b8ec62c0a6c3caff1af31f1c5844d65868e2bc26a7ccb30b21348e4068b049a33156423e84b68ae314e42b8432188220c8267ecdcd0f5533e62018af499db05fc7604ccf8402093a657c29f075131fe3b1913c98f31f2c5984c2395ea2bcc1dd909097e32bd45788ab515e62f7619f83fd1f112ac6349868f16c12ab6028902c95532c1484c8b00954b14e428785749543080c1944a9d86da0ec40d88212953301440038964952b05bc6064a8d859a01c6028807094fb16ac53e4a89888e41d2542c33f18fd266e2d9899a95030ce45fd478f80a204ec031478d8f1a01fc3c749418b4e2502008c01117e129f619e906894f300948324a7580463c82538c69d1bdd28963a88cc481db16fc0764189810e06224dcca0d1e4d266e1ac8d9892c71ce481349358b463e3a252c4730949249e35a8eb291f71a6484248ab8116400a443c77f0d1511fe238847e8f2f0b147af42b5835e400206cc051000e24d2049c051000e266a048cccf011f01440038a44811b2bac1038ba880e701446574071800e)) (q (ReplayFast.packedGroup 6 0x3842143c7b1050e1ea299dc3c7164d4ce624c83fd087d4cde24c89ab266b25dc7905333870e03f2844cb2b16262d041fe9088a6632c4465e8b1aa65f0824198532d9dc62a4a995cb3915d62ea45db8b4f20b22c82994c8eb11ed4c9e5a683fd163d4c963d592a9a5522b8a754c08f1d522912991c1f5018629e2980d30123d54c861b8830ca63f1bf41648702a63b0cec1a98ab6a6374c6c3ac8b1f1d222cda98dcb331d222c6a98cc00724414c5e03d8794a62b074418453138f8e2c62988c7c915f94c3e593840916194c3679b8396a617099c381530996ee2eac65e8b64a60f0ff45914e8b86620ca41b08e8aa60b2dc45c792f70b214c0e77f8fe6a6031f0c97d52ff957e16a455e52fd9676104459150d5820e435408152fb9662100c5a352f99676100c5a852f7966a100c5a552f5901a49ea979c3fd168d4bc697887590ea62e92978cba70ec62eba977c2c705820a92976c2690e054bae5b88609171d4ba65bb8b0916462a0456752e782de2ab295bcb0b160a2c0457b92b715f1308e6118b08a5cb05240a5830ea5c72cac05f8ab8a5c34a2458252df97662d945bb8bab11f62ee296ec3e30621470e1ac91c2a5b70d841865223800e488a949d29316762d4458492d9876a4b5296bc3bf07762bd296acb3b16462d445d58bb913a62bb2969cb950b4a2dda968cf9907be0f841d080630a221c0a967d099061d02060408930a59b1f245824c8f991e47ea965d17725932e7c3e58b06a58f3554617504185c61d443859040a58b2ecc5918bab1e222bb2961d21917814b063e48a989ecb3d9458552bf96661d6459b50899626422456e52bd97222e345c78b1717a22b8295dc3e3061d4ae61cc8b38a56f1264707400f801e27828fbd1f716c94ad65a08b3f169223ec5a652b3876a0e6221dc07f0875362e6c58b00a5632c9419d8b0aa54f4a9c7e452af97661d8c5d552ad86ee0c2a5e8c1ed17e52f1e5e38b21066a2d3a5e3cbc717a14aae02f806107ed432e5d38ae916c22c7c56590cb16e53ace5db8ba916c62ec45908b75159a02fc75952a985c62d1a953ceff1fed4a76536929d17414a963e38bc0a5470b2c950c26b03654a7e2198435000d4a765d9870917714a6e5718b9917362c646178d551e214a6676787d4a52f1fec3fc925b0eb2497294ac2cf058e1bfa949c7c918454a4656a91ad156d4a3e21c8437000d494e92987c9251b2c0457c8afd16162c1457b8f2725114a2e5e58b6316ea168c5c95241a48248b63e4922ca5132c0457c8b0311f62bda6dfc309061e0d846df528798ae1fc2942c3e325070d74184528197822ecc8098baaa4ff499c5e0527d97362db45cc8d2116b549ee914922b8f8248aa93cc37320dd49de5df87c1178149d68ba92629eef3ddc5d8527397361d8c5cc52719da21f52937d1eb177d49b65df926b8f8a2c2a8d5c3792355494e5b29253177149a61bc8308a4cf1f1c5d152658f8e2e72931cba124c31f2c584525f97822ddc3048b94a46748cc5b6525d971a18245b7525b977649665b986091721491e9238b78a4af2eb45a48b8d16de2b945d28ac71b86495677f91aca4a72f045bb8bb3172a2eac79388faa4a32dcc5dd8ba7175e4924927c7631ba549365dd8ba720262eba925cea7159149265d3849916c1491e5b38bbb176a2eb45128ad0a48b2e6c8098b98a4871f2c5855241977a48fe3e28b08a47b2dd43048b92a4772edc91cc7c5160948de5e18b9ea46b1fc41eb883aa46718245c5523196ea48be3e18b6ca45b1f0458351778f8a45da915c7c3174148a65cf87c71779489e5f18318a44b1f0454c5223953248863e38930a43f05bc0b483b0a43b0b2c221521b82d2033a90cc7c91615485e0838e81007d0c460ea8371062148564bf8972a42707ac3b38672a423001c4a7520f928634e28dcc06307c646e2667c1c7199d48363679104a41717fc2d28594a4131dfc4045207840247ba902c4771b6d480e357835705c647fa900c1d1062143960c2818721c910760368901083933b66768458a3ff16bc6228d12a3fb1af43424ee7821e3b9a8fdc3571e2d47e621c8621101139a60b683b11cd20a5413a51f795da47d65678bb91d1e2e52101c203066147ce1b591f2a2db1e248b651f38872032419750e98eee43a28f8c36b007e03fa8f7c6bd0d1147b634587790ef6001a8f5c7c3174547a61b28c64a3cf107c1d551e58a9605cc167800685070a0c16e8236a3c710a4039835d084e2ab419651e18f061e0455651df86be38828eec1430335268600389a0a3b70d7c6324cfd8e1633f28ecc3b91d81475e3588ae4a3ab216401b51c38b661ac48e191aca3a70944127829905e947463c28808a39f0fdc02f8143029615cc3274c9f86b600c43ea8c9f01cd30ce1ad803118650bce14c82f2a39b10dc6f751cb8a7612aa8e4c1cf0619471e3c4878b155947160eb90e30ccd470e64787d4a38310c440451bf996a18f28dec2bf05e543263b590c8a3771d8c53851b981560c2a1f1c3e507c6018a8dbc51b00c546d638289dd0f2d46ce1b7836d0075398e1ef8e62a34f1b6c2de836d0fb946968d28abb06822ada8d2c359068e2c3a84bcac906b22d2a4a0cb75159a2e145a78b3916422e4c1fe85ff1281366e14a8276872307243324005a3262dd44d087f3000a0fec201841116822c4c41783690652) (ReplayFast.packedGroup 6 0x53061c187dca97f2bbc77b8ad498ff2e2c5cb8ae1168a2e3c63f8b16a97b1a8457154bb973a1f2c58254b996da1f2c57c54b795fe1c2458154b595fe2b4c70f8af4a9670b8ca58cbeb13261ec2a57ceff1f7139de3848e76a95b1f245d5512b87f644aaa55c49919e527164e290a6a6a34d4425e52d9a5b22ceaa54cbb90eb22f02a53cb9d0eb22e8a98bc07d262d529628e874ca87700b403c943aa9474bc43a88bb4a943084c821549f800e0022a4ecc2118e207841fd92c717e5526e1bd85c70156065c90b4d01836a340286ac0af06f6170486a5499835a00aaa4bcb99292b1f1c5d5549396f21d8c5b854919b162c2aa47cb5f0ec62d9aa46d2731745515e59d8b6515da2d44a2b8b22a917300c33a5489866e2c1a715c3bb1a6e38ac3f35487817e0d0c18e548581920cc2a41c3fb101152064be8992a8ff1d0c0e68666a8fb2cdc56b8d37164d51ee5d39479969a2c7c6fc8ae8a8ef2e945a58b1d1bf22b9aa3acc6b0fe2199c14f83f0a8e72dc45fd8ac8a8e32e3c0c38ac8a8df07544f1443b80fa10eaa36c437101151ae1ac8ab4a8d31d4487d48cf88a611541548151119d519e3398b9883a307449a45465969a0ed4582546380fa01ec3c8546186e24fe2a2fcbf5052a0fdaa2ec16502de0412a2dc2ed08d9516633a8979114e32f2a13d4271751515e24c9334a8ab0ad433354279bf22c8254dca9b284e2a1aa29c007126151465a38b8b16da2c645628187142d513e4bb8dcd0eba19cc15587aaa89b27244758a84a897243c617544995fa16cc55a435395e60d4c55c544784aa304214dc40b1d81092614f829b049151163048f5ea8872d241a68b00a88325fc87d543f88ee195aa1ec7eb0a3d50ee2ba84d4a8732e542d98acea86f09c40d9533b97722d4499d8b3aa86b05040a1830aa8671f1c5bb54318f761fc2a17c2c7075550b612a86f6a857022c0438640a85309541ce5427811602145458499097950961bb8acc838b071413382a4a8470d547f3541d927a5072a10c76d094219c2a0fc42f085a3deaa0ecbdf0ac205fc31e541b810e022422c54198a4a19c2a0bc56b0a3d505683187f0a82724ec2b0541183d61dbc339540f804a008c33a511d85ba44728adc29322b5503605a8c5ca81702d41964cfd99fa272a8f1d1e30655471603091c4a8130d5c1ac8ab2a80f2ebc5c78f0f0f514d1e6a99346a7e31f149f88ad2a80b35546ae5403966e2f9458f54019306272a9ffc0b914f14ff66ae8aeaa7f72b3c2d993d6a7f307548238666a7ef196c39790e28a63149c29889971aa6347a7c9c85d1f254fd657b833b16211406425893f0a014fce04f8a74a7e30d441ad8ab48a0312ec25e85010ac54fbe0c0886ca7db46348f353eb8ff61fdc8788759273d4fa697887f887a70f4c14b83a8a7cf354c96f87c925c14eee9dd8bbea7cb2d9424c8b76a7c7275437f53e1885e10b400352eb9892037492e8c2f25d54f7e1fd87f8a7bb2ecc6b78bb8a7b711a432751b986e646e29ecc007134216a44a44caf995e0762427c84f18ed4f5e3ea87c115da0d6c56753d595c22e3c7888b16a7a70a7c1fc4e9b9d363d72999c03f26654f4656e8b6f1aba2c4a9e7c7c916054f369d18f84a60f4c1c59d53cb852a1c0a9e4cae9174e2c7c0f6924ca78f49945dc53c5a59a2ee29e1cb2915b62d745888df9167d4f0613283b0a77f0dd418452b5a56a2d2a979d2f316614d5e9ab87f6a77b1fec9db8d3321e14eee5908409169d4ee65a38c2d16312f3e5e78341068a2b629dbcb4b185a2c729dac7cb1745373e6e787f6a7673c9c63b53b18d9649d29d7c923183e19d29d6d2f10fed391e69987531c8d4eae13281b2a7531f2c5815257a4ae2eb29d3c80b24e9495e5d3939f24ad4e965d68aef16ce2de45928b5314fa2b429d1c7cb12614e865dc8753178143c68788b1ea73f2d242048b1a9a232ebc5a58d1115cd4e7613883b09c83426472092cea5372c645a3840925354e6e1e89278a5432d1c3888b4a83fb001c0fe92a0a73306d432b53978f862ec29cacb6f15ba2d045b88c7f16254e4e4e48d5325bd4a869508006a7231bf498f8794a71f1f1c5c5538d97562e845dc8aed16a22c8c9c5c75922794e261078328a70f2c64208929aa70b355c8535383963e2b5477c8b0ea70349245b9537f967a2eb45dd8aef16a6274c5924cf38f922bdc5828b0115fa2c0c6798dfea1972d845b98b05159616ac865537d8b4636ca9bdcc7915e54de65cc87cb16014dde3e38b98a6eb1f1c598537396be2f4456d53718f92308a9b7cb4907fa2c6a9b6cb3b26d71f2457952d9a5b22d429b4c8551df1353e5c9928b16ea353c777523d97262d8c5df928b16ea48f42c88c3119794cee3ac8db4a66b37e499a88ec9bf307b46fc52d7a5ae4cec579536781922ab29b2ceff1b694d8e7e48f530fed4d869868fc8a6bf2c2c9aecaf31f922bd29adc32901de0cc297fd2ff205216b45aa53599652100c59f53578ff64bdc3b1934ea6ab1f24580534b8e161eaa74bce9726962cd29a9cdd7139136666cc8b04a6a330dc4ce4f5d9eba2cf29a7cb3308062d229a6c409164d48f691e8bbea6374c6c3fb534b9a662cda7a9cf5316994d261af8308a68f1f149704fcf9f9e44b29a2cb8d18ee2d629a1c855210d4d065b78d39158d4cfe3e28afca67b2d845658b1f2492))) (q (q (ReplayFast.packedGroup 6 0x2e72afac5672be958165e09605164558265b0875316bd581e7a78ba2ac0b2d4420495dc9cf3017c73c5603968a2c5c8538afcac030e0451455ff8a8a150469655fd84ca0ebaafdd5e700e6303434255f9859e1e4aa00c6f128021fe2afbc02b005a1a22afac4a920e957ce5aa8b5916c2370c5af55f185c62712af7c6890d060b343c94f619ec22e5aaf6c409193157ae57e87cb17155116304944489971f742658250abd30db4710544597b25112af3c689151a1a0aaf1c6c70956303caf155e58a8a150434155d98d0a15243445183abb2460c33055e3895600ac3444aa186da2a82af0d5cd159d577e34d8d36abbb2f045d08bb916a22bb473b8bb298e72eb45dd8b53164a2c2c57783c705c607b44e2408397562f045dc8b2301062bb4a5488ed0d3631caaedd5732b05576660c8664a97b07b43ac8c9899ab3354a5e8b5aaad72db45ad8b99163255ac57153a9a7522e6aa5ed4bd1731575e50783b0abab02fc55d55d395f257463e48b76ab9f1f1c59d5215a42a1bc2ae6c7c71589572e33282a10cc157265bb8bab16ca2b3c5768a7d1645571e1c18e80a70f4e1c59855c58f8e2bfaae1c05f00ba1d32ae0cbab15da2c8c0f69280ab7f284452d8a9f10d956f65048a53152e21b2addc51d0e95538e6ab8e92a9c32cbca708b44a91f2ceca718b50a85f50bc1d7408397562c245a88aed01062c8a89ed13d16b54f565c68ae10d424f52963c409258d44f65ae948f15b644f458855b9a432207c5e055b38e222c0a9cfd5b3273e1feaadbc1e1193156d655a87c9159d56ce71d93b6ab632c8c28bc7c915e1136e26d84d90a2e15d2a3dd47b166d56be5a38b191bf22b8aad6c31b1dee4d32ad5c6d306f254a2acfd59f169556a62068ec0ab4b569461055a7965243bc56b55a580e631c2ad1c07123a556861b68e2ea9cb53945d38ae50d662d72acfcb8f28e23c3c31f559dab2e2e92acdcb4920262d2aacccb8f175e2d7c5648e6915cd2a862168aa09a3f4b1c68f5597974e2b94acac7091c3d564e19a833d15a556463e58af0ab1f1fc428f9184a96f52dc582558d866a0c6aac5c97117a1562614f81deab0f0a840ef558585860942ac1c2a307f156066e68d36aaff456c1d44e7f9cfe456aabecba3294e3472abdc3811fb955e63e38bb8aaef2d445d98b2315da1d44a8d4d11969651c4688557597322e745d18ae30d364a6aab3c7512acd55ce02f805d0e9555c60988b3eaadf073ca1b556d80ba075c60b556b89323c82ab4c56b09ad559e34d8bd12acb25c469b556386f643b2a6bc6d329ad43b684c90f30616075c055806298db1a6487646358bbe114c22c83b30c6a31b43f84f9392523e4c437505ba0b609d2ab0c40505b61162aafc7c9177155763fb8bc0aab31574aac555b9646014c5b25559a0fe1ec2aabcb6700a62c92aaac49f0ce13a3e24c8e8ea3ab475407455538d963efaaa8c34b030e18fc3d3845b08b20f0c1e2829b881a0a6aaa7c7ab134e116aaa6c2ad0f4a2f7c0aa863eaa9703044235549830618eaaa2c9c9132e257caa2863eaa8f05fc31f55458ffe11343d8522788120cd4913554385b61eaaaa0c0250042008c836553f8b92530636d94c0953b0cac54e8330a6470cd447589d121ba429c18d93230b2954f63fd87f707f61d3c7134e438dae390aa9dd313164554e64109537a6ea2ceaa9ac6d320a954ce3698c50aa63170c501552fa8662db2a96c7c7168d54ae36a9104aa530754a6e821984a6093c15f8218aa4f3e0c70e5525a35a2ad2a91cad917a22c3aa90cac51632547e69c8d4d1a0d515ea2b8b76aa3b0784821551b8d1e387c4b88d5c9efb251c23b8f7caa332e8c3968bb4aa2f1a6463b55159a9a2a02a89c80b167554464058b769293001c4a44cf58d1e1d443848cf4aa1f14642ba550d9d8218faa85c80f177d542620092b2a5a3209c5db52978fe64a5a8a8c72d25a139a62d89150993f16d464f4c338d6a30ca0b9c1731cd141e61f29078aa0f1cd497655058d2631da5e8c69b17a1528e3cc94a2a1ff0f6c87f5227863603140619226a1cb00348724f4ba0123d2a9dec7f32779539e1ae94e6938b0cd44e24c1d8b463072a1dc027287545e68bc811e9ed312847b4544f8d1e513a64fc6b5193d30ce2da8c32a3ff1abc8ff4e6980f639a290bcfdd242d504634a94109c83018472051f1a3e2040268cc6a51a312a261c68a88a94719aca51510b8a3a442a8b2c5a322c93a6e1c68e9aa9b3111ca6c4bc785ee2f1aa81c35d19a54bfe3e692fea17b13ec85e405185460142a7cc86110be2f7ca7c883eaa0320445df54ff810e022422d54fd8e5a198aa7dc60b02fe18eaa7cc75d03e307c433954f78eb62f7aa7ac1f50ce553ce3048e3aa9e32d6459f8af71f722af2a77c4031b6a3cdc959526983aa49a2736c7eb1cda418a9a0d341163553b60eb8662a9d7074c33154e99aae3bdaa73c1d52692119c12954e5a9ca1a8434c8ae8a9cb2d8434d8adaa9c72c8c6fc8aeca9c32c5c6fc8ae0a9bf1f245e054dd839e43aa898c5c72261536e3e48ab4a9b3531419f8ab4a9af0de488250e59bce4392a6ac8cd133d439617090e4a9a74c7c15a8702a9a33ee477f8590a99f0dec7ee54cd88762022a65cabb07fa2adaa64c3831fb9325664a8d07867e341aa63c48d0a9e134aa62c33506722aeaa61d38f1729) (ReplayFast.packedGroup 6 0x5c661b186510dce4a7438987150bfe235c2e088231016445c2f296179f5e175c59b810907ba50bc1d78e7f0611445e5dd8b4d06c617fc50a8a5f1546086c373885f10c6585cb0c945d13a227243fd91170fed585e5dd85ff142a297c55193ad25e249345d389c9139e07840f381eb1aa60ca419694212aaa0fec05a886b108e05fc088815ea8bb0d8c315803f16c2168c49c80b518e204149f7d45d2c2d0b5e229845505ae4fba606ccb917b610a46064e2980c631ac71442eb8b7e0bac1be80392e2f02bc0814e73832a39cab8acbb717522fcc5d842eb86fa02bc8b14205840a0bac128571397062e4449c8b72ae23071c0ff824eae1f0b5c1ff8feca74b1aec330512ba2564e947f2512b816244ac18793a5839e253a895d16115a25c345a9912b02962c9419f8b6700be0ecc831909917822cf47ae8b7929ae4e944a78b8917f616ac35c81cf11d2547c33189b711aa1c1c1cc85cf0fcd052e0588363199a0c34185865d02961632895d70d16a645845688b670162017c2d085b9172e061cb878b2528de0d8c577830b06aa00c4831909917123b2c5e08b3d0bc618ec4af8967111a2154074912b1f115c3e2dc8b9716f21684b868b5322c22b44058805f117a2f0483187db06155c361ba8ebca2c3592c01f90f381620dec2e09161020d302619e81ed1812357280dc30b21e602c41508062917b18ac5c48ecb0bc63612303c09b1712039480d893889371ed43f841f983f222f4460884300da181c24d8594ae171f2457d5709900620140ba57078c262caab82c7c317355c0e0f08686ae030dc4882415582aa054c18d56ff86ee54aab7ec6bd22095bee3e18b9cadf30cfc56656f78f0e51b2b6ed209086e5b72b7ac6bd20a93e9e0a881251f4d2536003894cade72b641ad8abaade30b8c0f48fa708b15bbe1dd8dd900b301643f354cd902e53329c1d38315e15bb66e69670add7229c2cd56e991aa4acab73c73b0f7d5b9635b8682adc72d245ae90ef15c95386a708b8cadc30ddc12556df83620842b6ed2090efe10e404756db8d2e19cab6ccb1f06762c12b65c86310be211cb6580c3206d33b60978cecadaf0a4c13a56d585c21c3c3d556d3876a0ffc12f8f9b1df15b46384875704be34dca408c10a3e72f6c10396cf23e63052b67c20723f95a1e0649686ad9b1c3c16f87aaad9721ac41f80c31d694bce9798b18aceb1abc3588adaa173061c55e46aba03e2edc3558b9ca03f330c80f8aea8d5342e45db8b9d0d522d8285cd0b92cea2d8ab3bcb2f162e0ff45a250b98d4659da305c60b21712f361a08bccad933ec4aac56c7893e12846018598ad8b506c83f8861076e114ab61c3b710c15b0640b8092ad7f1ae4af356bd876647eab5dc6c721695ae65c6869d16b159f6b3e8b5d0d522e62b5bcab32a3e2b52761cec3168d5ad63e58b46938b0ed44e256b3ab222c62b58c80b164559e62ae84951a2659e431f566dacda2cbab41d68316ba1abc5d356af901a4892b56c07b00fe57ec90456ab967250945a756a98072384a8b6c20722d940c62df9030ad4f1d1c6dd56a5886e4cba802ca77200a29cab51d5af17311aae3558ae8ad432e745c58ac515c64aa44eb8b46a2670144899531d8f8a3dea5e4cbc717922c1a1c8c6d50721080e21b82029acb4c746b28ab48acf159c2a0864f01ee1352b4fc6bb2b955a76a31816b10115a6e16982a4937f2d3c1d98187137e1f9ab4cc187067e285ab4bc7c116ee2b3c73e8b22ad2b05f47605693a82a418c89956918dbe00ec26b568f8faa26b464e87c328a10af633187bf057a0ad2b46cb2916625414595568b83ae3d02b44cb6b2a0a2e2ab43c36106555a163e28af6ad071a5c34e8b60a42b1d44385921511f55a06b408ba4a84b2c84a138d07284a2baab40cb7116be54145cd567f839a198ab3ec6910d3a2d6ab3dcc6b00c61fc414f8662acf305fc83f56778d5e2d6ab3ac6a5173d59ce5dc86a3174159c65dc8aed1a6e2d42b37cb3f1622421c56d566d962e37dc5a2566b8f863deab34cafd160a344c57b5667901e49eab32cbb1173e1c445de56638d521aac56d5661840a47f2b2fcccd24e959760c28454acb74b3c1ec8293075d59660c38ac4acaf2e545918b7715da2cec5678c9587fa32548d654cd8f125332b1ccbb92c722d32b2ac7ab296a594e3e592a8aca3081c8e9564f941e0cc2b26c3491565592e2e095c692e325c4aef56498f8e2d6ab23cd831d75591657b87cb16b5590e3e58ac4ac8358ec93a5585ab462a34ac2443f893210fab1fd52d16a1483e4db920eac7b58ec01e95aaac7716f4645563995962c7c5c88b73166e58de64a8bdcaaef4a74abb8baaac6b360c31f563389321574a585577977255dc5d05571969a55c45a5563199ee2b2c5d78131163e58a4574562f96922aec5a08b3f2c5b2b64b148b0ea8af515c5d54ea79d4e2b0aab8cb49168a55c45a0562b9af631da747c5a70d363a3ab14c49903da0d0c05f8d731e4142d63c190b4ac4f12acaf34e21840e0db454a8e20ac4b2ca459b86b315ad588e3838661253958863c18704ac3f0c6458f561dab322d2ab0dcb5115da2d945ca8e69159d58661bd8a28ac2f50d40cf4433886637bab0ac8eb2b1933866708006ac272d442048b22ac23151c2a58682a0b7416c1d8560f85860afc342560d858a0b24342560b8f96)) (q (ReplayFast.packedGroup 6 0x17ea522c7fb0fee3a4c9db83fb0e9e389c522511dae4e2b127fcc3b92d853b8e5e08603170d3406a388b4a99ff39bc37e4cdd903e20aca1194c322aa28b401e86bf19ba333c40f88131056508c67f925f235218244a74cff99fe3fe48aa85a1103e204c24b882b284620b46808f511dc6499a7a8d11d159d3b8e416882b092e204c40f8ff90b42455467f8d0128463b8c31d8f51139227448bdc7c70b322b1405f8b189ea30bdc2c895ad1ea23684ba74ee3a84620b44ad8c490f8e4ee2680cb7916822c4cba28cb3185933fe8bd8cdd903e20aca1194c30f9a1afc17b882d284620ac24b8ff91026207c8aa8a2d19fe3b2c2d08cdd16da2d0456e8f7316aa5d141aa8031030e1ab46804cdd905a508c40f963f0f9a1afc17b882d284620ac24b8ff91026207c8aa8a2d19fe3b2c2d08cdd1dc618ec0c395e09dc7257c4ad888d13a231243fd83fb208631c410680b5146227cc04d975299bb2bbc66e8ad116ce0d540c380310c7634064af888d13b634040754cff8b425cfca618ecb0b425d2c67f8b4116265d146598da099ff3b2c7a88c850bd65d5c4e88595091a33fc4e389cd11ae36542ea85d70c7618e427c8125030e3b8c55b4cff99fe1fdababc95f139218ec62d974f830e2ada7a8cb5115762c3c7a88d38a2af2d1458b8ac31a0e2cba88ecb51223a2c8a704d5e522ad125e24b836328465d3c35f8a2d22aa207c409882b105a3b2cb9d8eb11c122a54015c20d0055382666685a106c6410c638820d016a28c404d8e091112312444887f70b3a5d563a78e489c135d4cbaa85e3159e2bb47048b50aeab2d145708e0915855d4e5608b4315be38261aa8e089d633ac45e0573bae762daaba7c49722f71afc7104497892e1afc62885c1103e508ca9d86bf105a508c41584971026207ca6183792c7600f4667973b2e9e45ecba8cb510bc62d0aba7cacf0bc62b02b9dcb770bc62da28bdd02d129d44765e0925f0c0d424e595902da89a316a71bcc5b1aae341a303d44d1859125e40984968bd72b3c5768b9516a22c8c5c38b6516ee061cb938031017e407224bc81f105620b424b8ff906660dec2f58607159e2bb45a88b231782061c204925f16ee03742d380bf0b22241444489c908b203a44758221063d181e24b85eb1ff20dec416882b0bc63b2c5c48b1516d22b045a195ad289a1fea2f6c7c716f917aea11973a892f20b4415881f284616842e085bd2e9e424c71b94c30b8216842f58b53164a2de45688497190a061c303830e8bd7178c5a185e30b82321458a85eb0bda16f42e085a105ee3b8c8d44ed78062061c44688eb1bbe03a48bd84bd1e7e3cac05b846f1dad3b8e2048c5b0c1227244e689cf111a23ac4e88d9510aa003c7718a85156628ac55e917b223a3f7c4318883108e02a40618f6d10e538de5678aed172a2d445918bc124be2ddc5b2902d030e0cfc01880bf01ba38da849c5bd0d7e508c7799145035a0a641508e0721255d3e2de94230d7e5d3414f91451de55d363ed857f06195d2e5c48b1515822d0cad6833f0b4237c45c48b6915822d0c56f8a5d006203740c38e369ea327444e48f50ae930ebc1d4816b21c14c3e1fd83a91ebb3d7474d930e9d6f3adc5914e999d322f02ba3cb7d170e1c445c0574194ba2da2ad6cb1508122d0aa11c82b2e82073c79e87390e6e1c1c35f94dd06f60d8c1998c17105a204c3da8d9703c2535c058912b061e4b3c76583b31d2627244e389cf11d626dc42a966d28461f9c2f18b1516d22974ad65745957e2dac6af8b40ae873a6c18c57418d7e57daa11cacf15da2d44a118b3aae7f2f045a98b97164a2de445e8ad0ae7b0eec3f3534d9c362724475831f06424d32b9dc82b2e73207ca6157378db23142b9acbc129521fda299c917123621ac0278533050d41863a788089ea326ec4a88af506263a4c3fb85e30bae04243e087c7169e2d1c7a89061076642643f384890e0e1982830c3131d2641843fd5615985a1024b0a89c8ae672c5c3018b149c37386c98787f8ae635cbcad68af1156e2c3c7dc8b0cae5f2bf45a28b1708125632b96d31500c55cae5a397298f962bd27dbceff1f6d5c9e05f85a7127142062e08107020616340a29080a2831c648a0572593a242cab91c92311224592b90c1d700c55c7ea8f8b24ae3b06b477955798e6e36eaaa4c4870b7a163404d866528bb06d417f53ef87860d2c22d82e1177644fe40f94dea0bb123477844978b8241745bc44938926125c5f0511790462f02122c5e52a9108f61b79071015e17046c487dd047a09141948e0327de041a632d579222e2ebc1b785ff0ca231942e0880b10462eec5a6913f13922744a2e971ba0e202bc3f690632e33120c2c6513f8ff63f243fb83fb166e1d3c7138e6307ba44fa632c5c118c9585e3638e2098cb54fc5b0836f0fba434c346880b174e49245dd8c65128e30744bb83fb2a3a19d288bc36f0bfe1b9c2e087dd0d1a1f1c5dc880b222e2ba4a9f90d316c2168c9285117ae3617041b7896b0fba1a343e38bb92e32445c32b847720e202bc3f6858ca22f5c6c2e0836f0fba1a343e38bb91016208c32888d70dce585c0da81bf0612445c27b9062ae375c6c5dd880b2af15c6e4e389430dce17fc3fd93ad07f658646388b61016a168c2cc4c6586de54fc5b091650b462e9c49c80b518c9585e2f285ff2c2d) (ReplayFast.packedGroup 6 0x24040893728a63aa4af3874f0d7625240138965088a024c0a089ab1b9a43bc49a408f80163dec03896af242101c60058f7b244a01c4222809280e301c40038aad0c8e03640058f7b122a3dfc1ab814113463124488874f011d050648a8f7f00163dec0a080070f86367ca298913129124463fc83fb08120cc44c74647800e2ab40388f39131e191c548921100163dec48a8f7f088a024c1ab869f02821f544d18c49000e26844f389108a0300c42804f3980163dec48a8f7f088a024c1ab869f02822a4490887d513462fb40f68c869e630d140f688749523002c7bd800715223cc2420c9151efe002c7bd8aad000e01c41ab884101253c0e3a895de9c1b1cb47de4a9180163dec54892249b3b07b44d589770d3e19ca548c9151efe002c7bd869f0282204404983570faa268c448800712262524548880f208a29468b2919290830ccc1a28841131d245648a8a5095331a746ce8da694a3001c49b94531f0a07540138ead12c924de005966a85eb0a7417a4935901e411248ac00b2639191e1fd833088fb2fa43f8444580163dec00387c10f8a25942228f848103002c7bd8007005a01c434686970d120362013d76b0017001c0059045219e2454908847d01262ab449b8f852b4a42c420480070c8e002401687df004e3dfc19e931901025d6c49a4081a6322ab449b8f852b4a42c423e80930fbe009c7bf8915242210244d080070c8e002434686b90da203647068948804f24dc7c2847d0c8e001c01383792b461b4c04049378016411441092c0926b52f406c493183da326248ac00b102a411243cc11302f6100430a80bd2dd221e226dc9f30c263c0a23ec00b105e411200ec6131b65002e005801d129218ac0038647005a009c4058a9908fa136c368922088fb00742de8948801700744a480070c8e002490888f501b21d640038647003a252447a80d90012002c347847d28a523d636295f68017268490886090fee27246a989a12aaa182400e8949000e050447a800b155a01c43fb8f69139227442cc86731806263c6108f85274611f63158647000e00b401386d10b7a136a00ec9a1000e191c004801d01b21a6423e92110eb24eca23ec0070c8e002400e80d90aba18ac4d08141152217fc8b289d112be18e4528907a803b001c258801d2bc6245200ec0070c8e002401696bf1262268449b801d24222a442ff8e692d81007649b8031000e191c004802d2d7e24c4352855d1342050447a800b003a18247fd89351e723cfc23e8d1d139627346e68d95050e1ec47da863f05b23f1279cc6090d4a157449189291bbe31244b089970ffe3ed41438f3b0f621ea4430954c926b440c4918934926f24dc003802d2d7e4f340038027155a569486a4e298c0632d4883484188560cba323c9a1108224dc4099211105a024c32390b1205a38a2420c81f1532001c323802721aa21026dcc5ff1b0927fe35f8f388c8f2ab40388c211f0a207c9604141828236e4a4f882d0c8d0506323905f126e05041bd8f850f9236e4a4f8647000e27fa0a0d05f126e36e4a4f85a1000e009c5568105020650ec0a08965104a067a82fcdb9293e001c2d08647134200b401385ab0b4e252482f90449b73191c4d08db91292488c2d185ab208a24dc4108a99287716840038027155a040c0578840a44736e44a489a10b4616ac82289370c8e205490887d9000e57dc06c882f0126208454c913106f60e0c8588f851efe07b420483c72be136e63cc86470b42001c01680271b721f6426c84db1042121c9114db98c8e287c6dc80931046488a6dcc0070c8e287c4988aad00e250ec4c78c211b7150ee0038647143e24c451680d90b421f7436d8f7f067a0b8c0f6943b126e5dc49c59210aee3191c40a90450b4e2682a1dc4470c8e16840038027155a041408181770282067c40a9211190e1024475890908b14f663098d58a0bf1b5c82f4de187f6429a52ac0ad032e03fa323c5a11ef6001c52a89a10b5a24dc013802d27b22ab4a1d84d51bc2191c07f4de1815e3782a1dc007090e3cc2915c80f245529662b48a589c5320ac8224dcf8b52464a489c487005a01d403c8077004e244c2db8a9109b213544d0868d0d761b3436a854f101e20a406c80091efe484404982e3129b184c3ac8dce922755e403c807500ee121c0149771129a017c03087411c523714333868d0daa1b4406c8f7f03b23dec22288fd14aa024c48983570faa268c5f68df90fe2263c18090f8929b5dc403c807500ee121c4d08009208a00b447a8027001615d4a1d84d70b4216f42df868d0d761b547bd893701b23dfc1ad8a9109e21f544d589a312ee224490589391856127c05c80bd14ea2fcc4a6872d0cce563ca69577180f201d403b84870486572c3a186d10cce3dec0eb8de0aedf312ca79576d80ba09a4834576b8f823deabb4cddf13a224d47ef8be0aecf0de466e576589323c9c4d457638fba1b6441c576190562e527a8cf5116ed38f62f88e3caebf1c3c7f9551d87f65472baec7c7170d5d6e7789027a04e1a22bacc03b09b95d5e2c5830eaea72cac18c88eb13921642ba7c36d1d011d9627187650de14f2e9e58062ae9717fc58a4f0b9e1627328a4cb1b164a1d648a4573fae463a3ab61c2e30d32157401881870c82257c4b088c71bbe37346a184bd0cde31b2a38c759276f1a649d9515580ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43babc5c811169d5e264e8895f21395e1e3748d12ad2b18ecb4a863891331d3c12cc6fd176104661cc83971eda046444c889b108e09644244f0b9e163f22bc2c0bf068634e46a68ef6af0718246ac577f891a5dfa847c37903aa5bd4129829d03aa423aafbc6b32bed42e685c8b3eaf0319ccb71577f8e9e3bc2bbed4d32ef757944ac56eb9586455c58b88ef017e5baa02dc49900b5351e5a68d471f913a2605f8e892e4d0bc617887beaef31c3c12e86f2991f323c3ea577581565dd2bbbc2e318115dd61b0830aaeaf5d5c3f85773aeaa12f2bb8c6031a655dae9a989e68c431d0ca76461f8c3e1882b9ac1e11de543be35990eeae5b12345ed571786f6171c63056e99b8635f46f156c1816a136a9f9c34f01d2039c0be93f2ad7f00b40c385cd0c7d5abe3699104acd726dc3f3544da89a1fe277dc7251df5133636995291d021994266803cac6317fca8f55f7a1de57c66be8db4abcf35f43fb5585816a3152310c621000d431e86387f691f331dc6aa9032915f0e642ee88af11f1253e4a7958505ee5694a6f55e392b2151437f55a58e5a53f433094d313aa25642a28ccaaa331b9c5d1894f2b461f24a8c8bc0ab4709c4330950d12b243d2ac2c1c929fa537a45ec7dd0dae20e2053c5a71179025607480eb012a029aabad4990cfa198aaa6cd2b215a15243c9552182ca058c19854198d1e1d6ca0c87a8852301f41484bff97fe3572a86c6ff0a8a1c0aa50c6ff0e0a14542784a5d8b2a166c2ff8a5ca1cf10b4873549f85c61a9c11754538b820decb8b543ba1de2d4a9f7c07d00fe1102038c2e30d66379c38380709e0b3c148b24d858db616f43ee963b1616469c592882316a6207c5dd882107062b445cb818716f202fc2d3833514d628845c48ecb2e4e36144a589d10bca23c442a895f206e43749f7950ca86b208c5a953cd816a30829d1d64916c9110e1d783a902d6110a9cacc311acd4ca63ac9032a63b27246d05319914e24e297fcd8319794b063d49257933218e2016c55d0059493eb9a8baaa48f0d8ca6e81d5248e032c87c524786c643e403d816f29410676a1a819ca44b09c41d74de183660ea40f08de0a447474c03d9584a44301dc90ec48707211e0e0b1814c85a3001c105826d0f060b42755c20b1d561a128d5d2ff16ea2b342d58b62988346ac56680772052073c5b186bb188146ae8d586bb25fd4846331866103ae122403151ab80ee4bfc0e78c40a2db2b443a98ac8a27b0a840ed4aad8efe2ab4443511980fe1e0488c46f98a2a39bc37c474d85421d32867c9990f5d42c69198ba28027004c504442388460ea283dc423000d0c4602f805d07ca02ac188874c9cff01ec73f5077977e2dd426d8b849c9b1a14aec879285df0dc4177874587ce415a361c753176d0bbe03c851b1b6e0dc403b8201038e06cc17787450df6393493d42ef8d860bbc125505f86e2415e1849045838e01de03a807680f30dc475e83e32e5901de03c8077000d39165df8acd170a2c8459c8b750c26391474846f98df21a0a815c5cb0b191dee99483968ef31dec3bc8006a01b184c5c34ffb96662d2458d8d07158d3f1656286a715653ef65c586a715c13e165be86a715bd3dfe5d086a715d93dee6ab89e69eab06b41084f3993ce3aa661889f297b3184c5ec89e69ce33c445ff8f309bbb06a46084c7f886e10e48b68006955b1e5c3824a918da63882522c02100460c7451b49ef8fee0ae43fd49a18b4a18ea4c7c6d519812596309924e92931acc63789291a8639c425d49378c26282c52246458da2287c24390cd09ba19146ee858c926b1e7422d49118872001a420c7cb16f9191e5b68b472a422cc2222c2430b064662148c07f088509d61b1830a811f2b2458e80818b4e361200ac64711fa0f7400a8c6b0e8202c480d87ef0fb6197c2c640159082191c47e881f07ba244413a8291010200540318749016209c47ac4015888a146c28c808f007600540a04081810223f4383881f1016208c4108445122a023c76581410fb2335c6668ef3248e55d492b92f1272a44f4b188c7e922b2fa439980b11a690a461ee82c5036239847ac80b117d109d640f8823052211141ee87db0fae16f4184901b007a06bc8ad873304ea0b1412849118c8e23f440f880b104620841ee90fd075e05ac48890a90615244e5638ba7171a34a45ae4911875e05ac1b190cd0fb21f6cba48443243a01fca878685220242a447ad0390b19210632388fd00ba0a5c049464787ba40ac12182930b060c3a222c3dd20e1024e1ee809281030f748388823103e202c5a98821168a2aec5a186030102177c47e808f02820d8c587844500be01746d680b1259e076ca9e8b411392169c80644459046202c5a98821168a180c7aa87f713922744b938b4082830f74184830b22b603660588093a32243f2047c3dd06f246ac98a830b203602c43999057023a01ec0b5827521f902061ee882310422d144058b53103e2d3455d860301023cb459f8093168227244e885bd011e5684b938b0e8127208c4058b53103e2d3469987f716963d4ca9e88f4811f169c30189c9138e274446b972713e6175c58780b502120d8c6108c71075e28b40d889ee810325744ad88d718924292038d0771eae3cfa016c1870b621902013cb5b0e122d7a003c007005a24547bf864701b201c49088841011e) (ReplayFast.packedGroup 6 0x41644a38dcd26de58b65a4962d15754dbe3e4966915a54d065ac8b57157a2c4459f93318bc64b562d38db8a54702b42e080fea48f16842d185ab158602b407f5059a6824cc42cc8cbd017e2af27c4cec711d627448448cbd1ff53b1e6428abb15b20d0c587414b82962c4a21dcb2f162e2d14561951f16d5052e5bb8b6f16562b7482c8b408017052c39794d7248e10ec84c800b00ee073cab78e272546085a005c7870f0a1bec0058435075110ee21d87d927ed10eec05924729ae41cc39687250e0e1334199837508763b1c03b81cf1f0e0eccb1c92d5301a24244cb89bb0fce5cecb17966f2dd62ccc5638b8d26de3e22b37d66f16515bae24c980f2f565baac07c5e30aba5e7456f580d91d62744a7093c321123fec2d1849914b944060e781b29d8f20540a5443b82962054266837529ae602c923814b0e5e1c9429e8ec7087616f401d91009d8f1c94397814b248e13341ba853d29ae602c01d980f0fb63b1cc06580fa9ae602c01d814b23a260363ed91008a7b15d429e843b23a1602e83994cf22c1491e1b193f7099b537403b414b8e5e052c84c9563099a0d8c68b93f7248d60263098b1308122d02bcec69b1bcd13360a5872f21321334bce8076b00f274452e579d84e2073c71c92a308851336b869072829741ccb8690730e5a1c94266814b2f2716e441c44cd899a20e2a4dcba716662dfc5728ac716922e341718fec899b44ac05885f50b721914266949b0b1a19643ee83332c5e5e4c599979d16362dbc5638b5d0b56547abc9cf5d300e27243fc87592f25601ea7288eb1aa651ec84493c30eb231da266c37903aa13342e38e80b00b1d646ae580397822cec5918b7715da5e1456750b5a16a0242911d5d924454ba697e92e8af5f5ebc59453b78eb24edc5ca57f997822e545d594a9276f2ddc9db8b64afcf2cf45948b2f28e22caa136c26d2c41253e4a78b0aa8bb4e748f28c1282930ecca2e4091800e1e0404840938292090c1498092aabf17fc5c14aad93ba2ab2966c2ef2de949963a084890bee147a632d55f160900269668bb910464b345dc8b8300122c14bf38b1f24ca2ba419b8c651042202c5c88bbb0c065fe2c00c5f704861cd498582672a1a13c2966c009259949961c18009160a1704740960a80135f9c93280af21aa2f5c00457eda1e6018a86ac03f21a95f9e2e0926518ca0dbc3ee97e7160a02bc96d8009039e2f5c37057e796e65f9caaf926518ca17041b787dd0d1a5fb45a68bbb174e2d845c8925b0b462e0c8b28c1d24a2274420189c9166e5ff6a9e8076aabf202caaf52db815e4b6a7e9cfd3139149969328381143e5ff2bffc1ad04295ff69328823278d5f9640a8b830bc62e42932d7e524ca1f24a678b04a4cb4994bf257fb938e1feabfccbbb174e2c7c87893eb2fef355c5fc57e597724e16bc1938516095e0e2e4971aa70b582c5a685c918ca2e9cae38053101620845748b1f21e22eec92d81ed270a1fea632cb7318ca1684bf28bb910422e442d18b612f061f2c5ce97f59b8a121cbf9c7e918d65fc6056858cafcb31942d087df2fc95e0eb0c8b0498cb31942e388212fc93196bc18c6517215fbe1f7830a98cb2c141bd961916e617040ee8c61007e2e0c5ce8c6521a95e0ebc197e79046557abc1c7cb173a2d34bf38bbb0b8231841b78b1f2f062e44bf6c8212abd5e0e630833316e65fb40f09782afdb1ae46c686890e9e1234a2257eb815a11f2bf4c54318255f9e2e0880b2fcb2ee43e48b0506f631849e357e387023184bf0c82324e955161c1837f06da2b2c5a68b1f177618ac92d954516e55f7e9888b94a79f4f3c5d957dd815e420abedc5bd11793d8e5c68f63172d5f660c2863ea7672e3c5d28b5f27662dc2bebc7c729195f2e5da97cb17751186672846123bd015e363836d00ad5316a628ab715e20d2c58757d595ea1024585574b962e5d2c58957d3a1a249d20eec5c10706434a02bc05719ca0a640ee57d1966a2cbc59b8b2715ae2ca43a990d71afa43ba982d0d726095f3e1b690d2af9b017c6d6941497af0de45eb57cb96ce04c45d657c9828e0a7c18383f0aa8b02fcb0a500fa01e5512be3c63f1b0634e2be2c2cb042d57b63ac95ecaf8719ac57a8ad316163d9cbe0c40912615efe3e48f64af7b2c0c57a8b051cee2bfab26d7bd1576593455a57bdaf7a0d3c1a58ad8af7b2bd41aa8ad2af772ee45a88acf172a00b45b257b98f0a1e1c00357b797162e3c3848b90a7932e0c30193c8a98b5364a628af4af6b180c71d518189c64602bd9cb73157e2dac7348adcaf632ad457c949121815ebe55c85b1165d5eb63e58ad2af5716ac561545989325162bd4c5ab1b5d5e9eb148af89bfb37f400357a596de404c5b857a395b62b7465e8ae49f6f3d745958b6b157e2be45a08b131f6e30b2b8fcb3d15a25c7c5a957a188222feabcfcb4308062cb2690cae715b6348456e5703891a5c0abcecb6f0c262dfa810d02116f95e6e3e58b18af332c2c55a8af515f62bcc57c8af10c26547ab34c2e30f322bdc3599668af2f208459740d987ba03643f757958f8a2b4abc9cbbb166e2e0c5b986131f9147661ff8401076e4762bc8c5830fe10e3e17181870ea23c0caa78995133e25fc42a86f3071e46b2babc72d2eae3e5a813d0270d053fb62018d251dfe3fb2429c85300595e3e84e978d9332)) (q (ReplayFast.packedGroup 6 0x2ae2101ccb70e5a2ddc0058bbd06222b3c2d68b870e4a2ee45d590730e5e1c1c1a689ab134637346249329178222441018b23068e02fc54c859284071cb43928bb917562e1c0058bbd16ee1cbc8398311069a268c6249329178226ac6e68cb7159e16b438382031b4e164e2cd8b65091a20745a88487244216dc576803b1c625e72101c72d16ee0c440058bbd17561cbc839872517720d344d788551346312410183fb22d610ac5a8923f0e5a1c945dc9073016201dca3781cf15da5af4187434d96ee2ef456785ad0d2e457c9eb834d16a1080e05a872d16ee002c5de8311159e1c945dc8bab0d2e080c8af8b5118ba4902101c72d16ee0c4456780bd016a002c5de85ad170e2eac6158cb70c561c945dc86971556299c38389a51356268c46b8dcd12ee31249948bc104061ea43d592dd18ee19c42c98e12a5bb0b6c40e8b509c27212c49f8e1284072eac615862b1556299c3ae9061109617f430f881d127e32f45a88e132f3a080c5764e138abe13e428185d4996f1cb40058725107a1cb4c078b950e4a002c5bb8bbd06222b3c2d68b8717722eac839872f196e268c6248891249e24e473e80b5164631f49204cb7977a1a5c9eb834da48202c496e43118e5a1c945dc800b177a2eac34b8b8720e60d345ca980f25a632dcb6381951c261f5492083450621384e5bb8bab155628744d1889113f630ac49c9309093e02d460189ad1b2a26ac6378697015a16fc24396a91c2604042c68aed005e0ccc2ef8d9d046a1e8431c56c7996e0c4c396800b177a0d34969980f172a1c945c38b7717722eac34b8aab143a41cc5a883410faa268c5f6889113f64c24b6390af015a16fc243858d00a204fc8e8d22500ed32de3968b23069a002c392872d107a1cb40058bbd069a4b4c3928b77170e2eac5dc9073032a0d9c0568cb7178252a426d93b7016a37f62df8100996f10ac61a8dfd23a232da6fecc3508560d9c65b87850a861c1419481b100ed32de1b38dfc986b01fc03d86252ded0d363968bab00162ef43929073069a30d45bb85a10b5217d45b24c358b7630d2188c31115d930d6839872d0e4a2e1c61a85f5815a17d465b4c3596ca2ddc5dc801d103a2f021a6cb7717722eac34b8b51015a17d42dd858d0cb2121c03b8b650b52126461a80b515320ccc1a694dd161130d605685bb0bea163423b819714aa040401783331869603e5c38b950bfe2dda69fcd3f1711493e771924e9a7f2e0c5bf8b7b16ae1d6469f580dab922d92865c5e32195602e57d97e98f922e1abeac5ff20b227444af96eb26822d92b75c5ff0aba427431f85e314f9536e5c18b8916fe2d5ca388b689b732cb4bd78ab90bc636e2005c0cd24421b4c005872d0e4a592c03b81c90cca11dc2be974f1d020dfca6d8815278a5bac5d58b2316ca2e545678b770aba126434c85b1017e400ab75c7c92bcf2bec5788af715fa2be457a8ab50bc616c46dc55198bc600b2a6dc0cd0da601dc0e486650afa3a041bf974f2c964884005872d0e4a19449b794db1616253ea8c894ea9b74684c0593eb1392274482c94db0b5657263e48af6a6df2ee45e08bab170e2d945678b770a9316ac00e40cda6de1524b7595c90e4a1cb43979073019a4dbcaf3870729ca5f54bf48bab29524cec6be9670afd31c943979073019a4dbcb7597d52b92579c00591a12fd2602e309970aafd353948d092bf1392354c3e48b011ece31dc57b52bf8fee4d8c95f57d58b7217d403b97ab2faa193c2b985390a7e304abeac2712faa04f408d83a90c524794bf457d5a73a51742a193e0af57050c09c9224add75724392872d019a20e2ae4c7250e5a0334af3800b0e0e20bc0b394e52b9259a65d58b8729522d94b16c8f916ed5726a7295c8ac27002456555e78e5a033400592c2a97b2b7ca5e8b7ea6df31cc9b781678da216f4243957b02cd4dbe3928c73105e0334005872d0e0e5394af38bb917822eac5c394a916ca4dbc5ca55e7a9ca4864ae4c7c9160a2bec7b38af715fa4dbe30195e71a2931ce39680cd0e4a002c63992930f9242026c0d03309323602639c08318e64dbc7a98b4915ea2b64587833712614dbe28b95930f925f0c5805293ac262f02840d7d515e1308e5b7869b15b929f65ca8b51030e2b3a066c0cd102a002c39687250a92308c2e08a7c98471c9440a872d019a15240058c230cb21f741b78a7c9847033440b8549007e20548398c23015a0dbc8404c23819a152461152479a2a34dc59f4c238e4a2054005872d14fb574c53e93110f922c1457d8b0115a62ad4b9f8af694fb2ee45d58b8715da2e545b2973f159d1526029853d8da216f40d0c48702cf00ec83340cd902a002c839872f0e4a205c06686d1143e16f424383851e36199405681af0b1a014409f92250a7a134c73784af0a921c12066c00b0e5a574c392872d20e6002c40a8817019a02b401f870702ce4a8c05a921b14fa0fcc0d0814d1376308c2ef92d921974b5c3f34a7da43601dc067816f273906864e888eb278653842d1893915be2dfc5968b151bf22d0a0b3c7250e5a41cc0058817028604e403b92252525033638395d3248e033453e81a1028604e40b2816710121bec1d6937094fb491c8658a7d2c5a2cfa53ed74b248e4d0453e85ff171a2b84b148ac294fb2b7c5bf8a7d1581491eae48b50a197432c01f9341248e) (ReplayFast.packedGroup 6 0x29fc51d8c7b17be2cc443086b918c23634331827906f651360d681d8966b12c4597879902ce14cc0ee962528fa157456b8de70e0e0b8c2e08f07088e1fcc2ef89f114fe28ec4ad896718922154a26836f18c220e45988c7b0fe210340bf83b308ad14cea3e8f07165e157425884470f32059c55c803d2f5e061c29986c716561824816863f161a256c1b68c492ca2370cb5d8b348a671574258879913e229fc51d8ad72c4a569c6f380310ec2551c4b3892d1c5212f463d85331cbd551e1aa803105c6061c44988cd10aa03ac88f89d722a60be43f283cea8fb2cbc2ae8993133a31246ca913b28fa2ae40c3981b0c7d51f62588b2f02ce07742e0803f289a0dbcc0d8c610c7e2cc40bb8d772a9551365978b0d1b422cb289dcb2f0b462caa783c4b10f322cbc0b3860d0ebe3c1c89d96252b4e2cc44c98c491ebe2c34a2685a12f5e0dbc630544da2062caa89dc75f09621a94ad389931656168c8814f07965e18342ae84b102ce077455c97af1656061c881913a9c53183caa34c7b8d4a157483f95590f661d84435914092930d540188c6f12923c1c88f461b8c3631ea0b3d47d1666059ca26882f06d220b45978a1f166e60e459497af0aba205c4118b3d16761d647148b2cad1b1b44660544dad1a208459d936b28fa5a3440a8b3d0b7220ac59b944d16661914594803f165a2cac24c8613265215244e48ab913a2514c05a859ead1b2c9c0b3947d2d1a5d4c1b197e70d9633344099826afcf2cdc597968d289a2ca40b3947d166660ac59e97e716555f564058b3caea75d4c593944d2faa059ca3e8b3d305a20e2bf3c5a309322cb44fd89d112be202c84e85e316755f5640f936cad1b059ca26947d00a616f424386d10076137426c853b2a1e1ef46604167a89a51f4599968d02ce5f9cbea85bd143e121c36890cd303b137426c853b2a1f543c66057d595ae5f5458657e7a89a2b5c5868167166651f42dc86452fab2ca486a8ab92c522caa0b3cb33289a2b5cb468b37161a51f45799753167a5f0459381672faa2cbc599968d166e5d4cbf357d59666513456b8b0d2d1a2cdc5799753167a6074be0c7592f815d4e579880b30615a36409944d15ae2c344168b27067a20ac5978f5d167a2ccc0f69752a89b2cacb4697d506f22bcc1c18ab906fe2c9c5998b0d305e2cdcc1a8b2f102a2cf47ae8759289960d68168b3d165a17fc04095138bc6544ac17c81f30615f56b46947d1666287c5948b2b2faa204c416882b167a3d7460e8b2eafab51f45958a1f16522cccb468b0d166e5f545978815105e60bc59e8ab90eb2386cb9289c8afab18ac59b947d143e2ca4b4685a3306a205c4058b2d2c965f52c1acb372fce2ccab46d47d0da65d3c1b691a72c9616e45948b2b2d1a609e2dc8b2f16562cf43048b33165212642d0947d304e2cd400598298afa1982c13ce3b139227446a9859d1192326abcbc5e31a915a36597947d2e9e168459988171026202c5968b372dd6573e6c191649a9317fc6a49164a8fb2cc4c13947cab530db4bb1547d966251f440f95cea8fb51f4596554b8f962bcaa3ed3751676208c59e8b3326ea2cecaa58821165e180c59b875916621a3c4f88a7f14762c9cc1489c9138e272c6a988d71b9a3cecad4983515ae51f417194110e361c243d88b2b0aaa18c4aaa85d50bae13a4499804f021a212aad4cb2f1572169c595554ba6ea2cecbcb93751676208c59e860316662cdc3ac87f71392354c4758b31164e552c55c95a916565a3454291a71619552e5988b3716664dd459d8b3d0c061d643fb89c91aa6272c6e689cd1b2a60ec2f28b270d1e3cec4e889f114fe28ecc1a8ad728fa0b8ca088feb0e361ec45958ec110c624e4aaa954ab0772c9c5998b3d0eb21a3c79d89f114fe28ec31d8639030e06140bf8555157241fcc1a87ab15ae1c6ca088ec0b07320b459b83811666205c50f97e78c565f9ac1bc823167560d659e982f165e2cb4599881f305227244e88b2b22ca54fc594582fb05e6092c19c69911f160c63e48b3ab05f592c9ba582daf2e60ae5968b33166e2b5c34d82e30eb2111cc1489cb1b9a1ec4ad3854f0da2014c2de84872eb15f061a497c0b053180c95f452790d6255c2f742af8aba34543d98527055e21aac13c80b2b9d56a659b875915ae1a9c171844713e228ec3fb89c9139627344e78d531b9a365442a941128fa1ec412291ad0e3656a2c12c82116753ab67569823839e01dac10c7ab0f5e1abc2af4e15881a3852c0fc76108161fe2c0ec82f164d606e3048b2ab0331af46068f6ab02f1a9c1718cef025e33b443591411bcd1a8e58c86a3163d60568399210b0270bbc82a581186be4902be3cb950aba2ee2bd8d11f005a2b82b78c33d2de153e6a0794f885af0d5416b512f8b4644baba1d7b116013ede3f98fb68bd73b1c2f553b7a76e2f029a6c31326995cc6a629730a7d71fcc9f5444ba9ca112ab7bc5a72f8d33de34c8cf6ac571a64b1540a7a05a029a54cc5a915315b461899742ad3b05b4b4e56c78d4e5b42556c77f155939c634f8e70ad8716bc62956998b4e5a62b5ec77f0df9112e5728ac716ba2e9c2258b489c632ee47188aecad532bb46198b64a11b0d5484652dd86aa5b0a91fcbb915da2d44718c44b16c9384e5678aed193e2d922c9c2032a190d364078b9286232b2c55d8ab31df2))) (q (q (ReplayFast.packedGroup 6 0x35e61c28d7915f22bc457a8ab5145a2bdc9c5881510262bec57e8b050bfe061ca9bc55d2ded4e2e55a8af1145a2bdc2d580bf1616420479c8afa9af32b4c5788b01070a2bd4a9c95370b7a2bfc3ee86d7160a4e2c585880b1af154de5788ad3160254dc55a553996022ad450f9537af4e2bda85bcd43216e230aa89c5b918c24dea99ec7f3267953de0e9824ca8fb04ec63a537b904249d299ecaf516022bc4ac997c2a083410447d52e78eba53da1dfc3b3077e0ea40b342cf859e4b9a950cae3168e4aa46ec89a70f553b5e1aa8f169d6f4cf45b94e9983c2363265cc6c71971284e509807721ea09c4aff93e1000e487c70b4e5b9a6e29b66be90328e2317041b7882d0fba390c36c803f1b7245d211ec7df0f82599438887df0f825994536823d1dae204c415947d2c4a4a8474c937b205a3adc36b85bd199a45d26b8c40d1cb508f63ef823d24f531e633a82b70ce130b61b0906e847b4dec3ef823d2e8d1c46a898c78847b29b4ba987df047a3adc38884992c4a4a8453685a32eaa27ec4e889c9185a54da11ec711096258949508a6d0fbe54e43e48d7106c6551ca3e97472f2e061c63c8db9047a00fabd7c7c717355d562ff9746aa8f20ac536553994da168cba947118e2229b43ef87c12cca20aca3e882d25425d5474c95391d6e551c63c902d26f5551e3ef87c12cca29b435f954711fd5d5653687df0f82204cb32540d87f650344f95753905651f2b23cc911b3d1a1e0188f1480e71de40398686aa731f7c53687c12cca569ca9c56258fbe29b441687c12cc91c465cc8711174956ce93a95a786c63372ad2cd571901552e3a784daaa271f343ef96652a26551e1bd95398f9235c2a9bc8131d31544e3ef966514da1f7c47f8e43105a1b6401f8db924e951f65c58711171d4dee5b8871116d93b5e5af871116b510a62138429000d36e605785c121e620ac8414d71ab662bfa63ccac90e222b1263ac16902392cf60e5830e957318e431d850518e9276654a83288edb1db44ec4a3b8c3210343fd4a2986de28a214dc6c51ae1059e51d8af3305e059c59e8b2e82cf2cdc63c8db900762b5c0b38ed70d724dec5938ab9053618ac9ba8b292f5e488e016913b929225826dcc1671dae1ae49bd8b2718f22ae414d913b103e20845958b2f1b722c348d382072d9e0db401e9222a6f7208c89d53758d7216f424384d909ba12a4a87536d9b065c9a89dca3b26d931e651d8af302ce170489d836f18c231e289dca3b15e644ecc184fe5836a3f9289dc16722763b5c971c5c12fe944ee0b38a3b0b825f8c51d8af330625f5440f8b3d164e2c340b381dd14761024be88ed70d72569276bca3b26f52cf651d8af30f92609251dc167227628ec59ac1dd165b586486a4a3b9476208476b4a3ba27628ec1ba8ed702ce20ac59d93750b72205459e864516522cdc55c8b0d165a2cac97185ab1669197e2dc830503ae197c813d0010b193c1ec1186629daf28ec1ba8b2722762c3455c8b2f05362cac6dcd2d5165928ee0b38a2d1652337459b947d165e1574bd78ab922762c3414d8a3b15ae1b1c5958db9167a3bbc304895f12b627446248ebb2eaa34726dcc29b102e2cb496a8b269477059c516947d2f5e2cbc55c913b161a28ec405881716762c9c6dc8b2a947744ec586821b02ce28b45948cdd166e2cbc2ae829b167a28ec41195370d7253748138b2b091a3bbc304964694772cf458683430d662cbc2ae81670cd627c451d8b271eba40b48d68f071dae2422a3ec1670b723184a9c513ba27616140b38363145a4dac01e8ab92276337414d830b061a0a7ca3e85a10b723aa4a8986c723be3394230801aaa272ca459b8b2f0aba06d414f847715ae58940ed8f3f091224b449483e3119a2584bd88b26a8fb0d8c186830b053e43446308ea903b54dae1b18a2d03ba170405792db20e200fc081829f21e635dc064806308d2067c41092aaa2770d8c0b3936b0b8202bc89d858c9d530d8c1068ea8a6d7424c0b3513b80ee160c015830b061a380c3f681cb2109424e1b1802b1d530ca484d8c2085370a6c2dc8ea92126208459d8167199a1ae49ba5093a6da208414d4ea98536208459d936b053616e44108b3b1d5219149ba4ea996562c3414d882f02ce16e4868882b166e205459e8b2921aa2ae497185ab165a2cd6754893685370a6c59b881f1676059c24b936a85372cbc59a8b3d21260a6c2f08b2ca12717945964b35965e544c596462f8d66379a14dc29b164e60dc59785e3165914ce1ba92748a4f1c2cb74429b8fe61e6459784470a662ca441c852715720a6c56b91a721262c3214dcb2f1572061c0b386c5145a27c451d821b05c600ec59585a70c1240b4586836315e60a6c59a854f0c7e18bc4af874f198f27447248594966b059c516836315e616f436284dd090e31e214dc2e3030e26744cf8d9510aa18fc4eb91ad07860a6a293c167145a0ccc22387f303ba58641b78ad715e62c347ae82e3166a149c2aa875f198e272c6e6862f8f621ebc35387071b8a2cc2293c16703ba2b5c17187df13e229fc51d852708b2114c31783c310c22f7c0f48d588a4f242448288eb1892321c6d081e90a4d2cd6677890911d643745954533965e059c2ae8f0728fa14cc0ee85c1166a551c89d8e28aa8f059c25887992c4a569c2ae8ad71bce1c1c3b0874f13e2) (ReplayFast.packedGroup 6 0x4bc40dd88211ec2180c4118f4d175e1da43b596131546285452f8015199a059c2d085bd080634946a38b732c1227244e785e50bc23ce44e88e15016a02e47ef886b17be476c610884310be2ba40f0825b036e2272651c1bf00124bc46518f4d105e3c3c78f89d11c92424c58f4e49837e584c3f98f6116e6169c92d92f103761d3c7248eba9e3f06ec9788ca31e9a3c3c1ba81bf2c261fcc4178f6116e6169c92d87df0e9e257c4e487fb07f63c7c74b8e8307a21a14c2285e30c764f1c0bb981303ae46f42364f1f837e4bc4787800921253c3e3f997be994706fc5b981bf0fe6111c3e48f650376328c66690f1163e4bc43ee83332c261d3c05f98450c26279c4e488eb13a20c7cb81859e99471fcc22387df2f2506fe3f981bb0ea606fc5d98ca311fe0e0441c87c71e9e328c3a981bf17664bc43f997172f7d385670a8c312249328e0dd92f10ea63c3c5c785b90fba0ccc4178f4d0fe645b40df8bb30e9e1f1c3e48f4f1eca19141b183791b1a582458e8ae703c21acc0188c871946350a787c7f30ea606fc5d997bf1e3e3d343a981bf176606ec1ba87dd0b4258747879435220e2e02a1ac7530fe645b478f8f4d25e206ecb0e803d06ea50d45738461163a257c4e88b712e4e2e02b0ec1bb1e3e3d341ba85bd0fb950d63f9916d0ea606fc5d98a9f1422296c3af87612c121acc01894351252377c4cb961d12c23fd43048b70ac3b1acc16f871f1a2550d63a98f0f2c1206ec9788f1f1e9a0dd43ee85a12ee53c7e31581bf0fe6111c41c41bf8ea64bc43f9874f10463d344108f61037e45b478f8cb903761d4c4118f4d25e220843f98f61037e45b478f98450c0600eca1a85bd199a3d949ba95998f96581aa1ac75315ce1fcc8b68f611e9a4bc4b0495990b623d3c89d959e9e3f2c748168b70837f61143f992f1037620847b0860310463d343a9874f11fe0ccc1b7837b163a3d943e58f4f1d3235620ddd435037e06ecc234ca98b565e120ddc1bf104250d497886c72c3a1d4cb0986c52c121fcc00498450d72581c7b0860303762c7c81697b2837750d4b0e87532c261fcc7b0818725e21b14b0485b1308a180c3638ae906aa00c45518a1514be1da43b58b73203a02f4435887f0376232c63788c7193a36544858f1f048a3c744eb80950786217a0ddd4352c3a1dac3a98a5f0ed22a8cb09984525e21b1c57486c52c1200c41aa85b1030e407405e806d118202e405a83130c061fcc50a86b92c0e19ac3468f151e3e5da40dd87cb046632a47b24f1f92be272478f501da03a27cab0ec1bf308650d497886c7088e1b143f986b92c0e00fc315961d2fba1f2c7b2584790463d3278fc6030b620b7481182451e3d61165c187531701610e4108b8eac3b2e04301961caa2b584c5c18b912a2a2dcac20cb4d16961d445a4583fac262e0c5c88b73160a545658f95152e4d353657d8ab515e25c9c6a68bfaa86b50d440581beb07b02f44fb57af97322e6c3a88b9ca86b06fc4108bbb29461ae4b0386c516ce1b1c01f81bf17123d84a1a8ad116f245862ff9160a86b208cbee9242a2c32eec5778e69286906fe8b086b9037e5ebabddc5ab13e506fe0df97bb102e4e827e3c5b10bfe3ed47e357bb837e205cbdd582f816a31f2bddd1610d7260ba0dfd1610d7206fc40a97bb2742458435c81bf102a60be3e39606af772054b0387c7176506fe8b086b9037e5ebebd78bb2837f458435c93c7037e49d2b24cb7d23ef1f2c57d41bfa2c21ae4c1786c70d1a1d5ca6181bf20772bb4316c7c715c506fe94e803f2c9228745558b8717422d945a8855d0c5e265c4ce899f2fba231c6ef8d9510aa586c567911f2f7646b431681bf0bca178481d91f6ac935924c1dc5e30bd95926a9682e3306257344299648b06300fcbeec37b0b8243ccbee5161b05e1a34978982d306260ecc1e86d3007e528c40a983f181661045d28ae516fe2d2438585e305c6214c9aa9161158d610601f875115ce2d2c74e92dd15921f2458191618b820dec8b097dca5bb16c496e54a3a9462eb2c1fd83125e260fac1ed83d306160fec1f8817294560fe40b8bacb07b60b4c1e9377305960f63a897aeb0772d743a88b5eb0731f241b18b04b06f1f245545831ac2660bc5b092f1177620545c885b1305a2e0c2f18ba730622d340c398359a922dcac18d2f1102e2eeac17c6d1278e1b44362982d2f5e1b44362982d0ea24ddac16cbab17721d445d9582b8d7249fac13c821278d52a6a548baab04b2c5c5cb8f6117c9607635c8660b037157488357f58ea643ea811ca3b10d643248114897a302176c2ea81170c2e225abf3c5ab1acd5f8e3e087c30f8a2d445a38ead15e95f562ff8b42afa3184430a886e92eb25d499457c3890e1b442de981caf631fcc4f386131eba54f49de57a78b5236ca886c4990b563aea190c0bf091a443419057559e36199433081ad0f6a3632ba9c5db07261bd2ba3c68b06621e244884c3384860fb4ba348c9993e232461957478486075c187824303ae17e4635858b0ccd589656a8b1121de2c3a4e2c7c515d62c845a78bb716720b8c1fe89c480df01843a0806eaa8f0784b68538b9af2490457d8d79160e2ad45788af90b5a02fc9c58b0b21023ce29c5d38b101e2bf29c5caf9017e16b45698939114e26b49c555398d623e2c39b8b04a717203458286b124e1)) (q (ReplayFast.packedGroup 6 0x12340f08c3d11de229c3e38e11174619145b34a5d84b620540698b25096a06ec3e48b0b0b72333225ac0d304b620544108bc084b7034c12d8b792a22096c25a82dd03761d3c3ef892b2a5d1e6e63f95e884b7096c3cd84b505ba034c0dd8a5c9c93205c5874a5d8e9e24ac93388172a591e6e3cd825b096a0b740dd874f125658648ba479b9e36096c25a82dd03761d3c495879b30761f1c5be8ac525aa2c623cdc25b0e9e06ec16e84b512564e3a219c07f00f61894219425b896a0b7412d8a5d101628b41b191b316125f0c3cd4de998fe477a52ec0d304b62f0406982dd096a3614514803b145a0d8c7b297c32b31096e12d880b14ba12d416e80d31ec23b2cb0387cb1616208cb0c8015198f2b442d3971e94bb12d416e81bb0e9e24aa12dc74f03760b7425a825b1257363c144c4871bd201da12dc25b17661d54c078b8701a62f040dd82dd096a4a7440b8ba116461f2c5a88a2d066616f45d08aab14ce28745ca8b092c3258ec8668acf14fa2bb47bf972725aa5bdc1718943129617942f0854f12d623c442a905509ba116c144943e8f370bdc93144b5925606ec12d82dd1c92202c3cd8b7116aa2dac5bb973b16821c2c2ae95d115f212d401e8abf005a25846e687c70c5e2db48478adc8f3724ac3a781bb04b60b74724880b14ba3e8c6638b9516ca603cbe385a3096a498c778848d0b2a251c7a689290f36395cb114f4d928e373431781dd15d9331e0dd8a5d198e1f2425a8afc998f297416e8f1b198e1f240ee90d515ed331e3a7825b05ba3c6c0dd8a5d1e9a168c2ff85e3213a331c4af4fa396862d1459f8b512ea25f542d1909d12be27442ca87c7091a3bc45a34a5d9256096c7248f1b10163a749a08a5d16862d145878abb26da3df252ec25b1256392478d880b14ba3a765ca8b651646603c5678a7d2a6d297601e892b03760b7478d93410f92579c52e8b7b15823a7456f908f0bd929763a7825b05ba24ac7248f1b10164d047d185a30bfe3df44af89d114ba41748bd4fa39e36096c495874f03760b749a087c92bce00f458b8ac30b563e8c4a3938f211e25245705055817e0cfc827885e9f4738442468ef1271d3df62d196ea9e9b077486a970a9e3f16846f88ac11a522d0a78dc74f037642b416e4e9d84b616c42ae82dd03761d3c0188355126b1acc34189350d09392649582dd04b6034c0dd8b5316ce3d845bc855d0b4639245778e9d1e1e2b440c3883917123b2c8b0863f22762e8a49ac48d03c224d2787c36f11fd3a7612d80d316ce392457786b3007e3d845bc85a30aba24ac5a982dd03761d3c5928e9d15a25f747b287cb17463b2c7788ef3091a37ec7be85949d3b096c7b080d30aba061c5994e4981a62d9c7b0825b0aba24ac5a982dd0e9e077456881871972351e5928b3396f23b2cb7b492b85ba034c0dd892b102e208c5998b0b05de415493f4b3381a6537a495c1bb05ba328c12d80d30e9e2ccc7788685091a07846a3833306d2205c4954dfb8cca06b478d492b96ce3d845688aef16f22c942ae85b10d6600c405f831d125612f26a3c1bb05ba1d3c6518b330d0a0784778848d04b6034c63088170b422d9c7b08ad115de15743598031097a248c5f6802b1879328e1c088fe9667034c5994c3d96f2521c5924c0b902e2e8a599c8171323208c93f4935897a30f46a1479d8f922b4a16ec25b01a6528c16e880b30590b7612d80d329460b7440b899085bb60dc12d875103760b7425a8ac885bb034c12d94a3102e61043a88b81102a302c16e81bb01a21e740168b5f0b7a333458e92d516e11e7612d80d32946205c12d80d329462054605875112ba26dc3e397af12ce21544b08dcd12be2744564875d05ba06ecc208d010f922aa4599879d194637ec49a89d7066644145734ca384b6034ca51881518160b743a8895f13a261043e48aa916e22b245c085a70bfe023c49c836308623ba2599cb811422296c3f383b307920f2c9348b7115ce169c3138ec12f392646c20825b01a6528c40a8c0b05ba2e945bf870b13222b1c0c38b6f0b4e17fc96a863b163625744db88d72e7a1f9c2eb8b330766042464649918f9206ec55484b586f623fa16ecc0b1d3a178c3a88b7e84b7034c5dd8c6501a62eec5c18815172206ec5d7880b1772178cb098817169a061c12d8ccd0b422dcc2ff863b12ba26dc46b85d50bae1ba4084973d0fce264459b425b81a62eec40b8b4d10162ee45c188151722178cb098b1f037f4b545b940d38fe606fcb098ca31772034c58f8b7310423d84816984681a706fc6518bb9308a1fccb0988231e9a20847b081870c06034c12d83fb0ff627346ca8e490c75096e06981bf19462ee4b0987f3308a4bc44118f4d10423d8412d8f65113a2cdc30181870e9e2dcc2d3863b12be25744e888d716e65c4c72c80b50bae123470b81091f46416a069c1bf2c261fcc6518bb9308a4bc44118f4d10423d8412d8f650696180c0c38313175e1da43b58aa3142a297c33585e50bc2351c8118a3b0ff624ec42f806d07f60f0c46095e915d20b740de89d71212243446388e513a2365417f8b730b4e39644f9863f01a6158425a8f149a8f1fcc0df8ca3177220847b096131a8e39262d38b729a8f06fc4e489d10fe6096c7b28b73308a4bc43f9874f1cb212347789598913b52bc692425b837e328c5dc98450fe6) (ReplayFast.packedGroup 6 0xa7c0a38062a4cf10244f34e0b8fee3d4c3fc476fa8221dbc2058e0aa4b754bc81086132eb9490e368914f86ea13327e7cacb169a2c7c6838b729ea76024ad644858ad2121426e493195b22c3c5a48f53126137ce15a807f12b1336eb6683c3037a265c47282fe998f1a6c4e489cb1aa6373490996cd10d92886a7e872d13aa1984af1870293ff2ba45658b1f2f0a2dca17cd1bd05f227fc51081b918e71b445da872d1981288617c89ff0da244fc58585bd090e287c89590cd0e8e13746f9856b2e4127fe5d1924313220be44ff914f05f227fcb0c91bd144127fe4ff927e94432b445bc8b2516a62e5c76580a7198e00545e049ff93222e8c17c85bd15de2d4c40f8bbb05c600540b391bd16f22eb417c8b97155e2884535971b1d9601dc5688b890346169c0c38355096e091431f8fa50aaa1c4448491ad23b2275a388c5a70d2a231c4e88d5313f624e424f80b9187a004466d44b78b4e257c4b389d110aa27ec31389392e1e4ffa17cc2f916162bbc8de84b70e2226445688b67172e31cc5bc8bad105a2eecb9f8b888e230be458584b715a246f45cb8b6716f2168c5a981870e222f044ff8c731d632eb4bcb8b8898e7508c35c81b9225660524ffd27f0e232d4c25b8ad1237a2e5c5b38aef103e2eec3888ba31d9639a2388c2f91d5a2c2a17cc2f9227e06e217ccaef096e2b441a782f716ce00c48de8b9716f2168c9da87c91782207c411872d17762d4c3888187125a224c466885501d6447c17c8f128e2312dc56891bd172e2d9c5bc85a315de1c445dd86b30aba3a3c4ff8f3e8e232bbc5b384b715a200c48de8b9716f2168c3888efb2aa6275423b84bb0d422eb452ec7730dfd27fe52e8bac8e23123424c89ff175912de38884b721aa56e2388d1bd096e2c9486a8b0b15de0cdc5cb8b6716f2168c5dd81b90d6615743888eb1175a07b424c87cb174631cc92d866708ee3b2c7e7525b95de2d4c17186b3036a275411786ff118e1d3c4cb943a9d6306e425b90d524b51c4625b90d510464b0a25bcf0f096e207c3658711178112de01f91bd1d625f745a98f0f0d1a2e5c5b38b790b462bbc5dd81b91072157417187df24ce2eb43708cb709322e248b294b1128e1d3c49486ff096e275423b8f96a4cf46f475881b9007e5f7492dd25b16153ac67878823305620b45dd8823237a2e5c5b38b790b462eb47658eb125fe356a92dc7cb129d314e5cb8c53177548660c3835501d146f689d882b177544ee4108bc1227648624a7cb0b17461ae44a7513b80ee44ec5d191bd039e198c33387d90b0a47228dec799037244ec5d1912b20e533fe03b82711fca543467f516180ee09c45fa9224a27720849524fe58dfe1c0c2a284f099ff39e47d140d38e9e034c67f868294db29b43d842cb87525d2422182cb0d093e8e1d4842f085a001a314c07f00f618a2662c7f306262c0457c8afb21022b4cbfb89e6983306e400482dd00a617243688bb5105e33145a892930c8a287c24387f916120e0c4e78aed010621546e2892b0cca57d47e58c18998b1b445da882f0372002416e80530b92191450f848707061f245788af521024cf456987f91b8a24ac33295f5139e576cafc89d510aa0ea46ec81669833059caed95f9183131fe61193d0976b331489241b983722ed493f41b9904206e25dac1b910422f0490c8bb517762f0438581b90b720b74895864516ce20bc5a9953315de31fc3598d370d723184b8b8997133e4844666833315a2231c42a865f164a00c46ec86651a86059c24481e10e964eac03b4c7f837216e43228b6717762eb434c8bc1105e2d4c5da8aef20822de20dccb9703723e8c5688c7f224a44ec8b08b6717762bbc359855d006216c416e8bb517821c2c68a89971bbe12fc23b917b0d723f928bdd8230cc945865da8bbb17821c2c5cb86d316f25f2cc098838a27706e49615125943e20e41bf90ad80765f0a7d1c1b91782499c0dc8bc11f460dec90c4fa39f4617045da8bbb03722f043858b9718c23f96be58b789f4706e463f8cc58da2328c41c4c7fa4fe06e65cb8bbb05ba06e45d68c7f198a2bbc6c28b6716f23b2c78dc6991e3533165d68b9717760b7434d8b791d9633145b38f1b8932395e2d18dd2998b0b7441184b117761a6c5a982e3198a2e8caab8fe5181133162e087cb2e362c2a63fc1b9175a2de416e8bbb15a231fc01d8aef17122e5cb9f85ff16ce16f46628b0b002a208c0b38ad1172e2eec34d8bb516a6331c1aa8ccd0da22e8c384838e998b5f0c9da4c7f9b0a2d9c5bc8ecb198906e641181b8987b02f405c8be083732e5c5dd81b90d8a2d9c2ae86b917461b1c01f8aef0d1a2e245578a2114d62ed416e943b0f9626544ce8b0b12fe365400a97dd182243ec0b38ad104ba097c2718fc716f106e616e882316a62e5c5dd81b91b0a07745b3803d16f23b2c568855d030e5bdc592836d058732e467282c32ca106e60dc8f0f007601dc754820d16163bcc3e59375174506e65dd8b2517122e5c5bc8ecb187a2c2c3e58ba3037228b4971838483732c2c5bc8b5315de0cf41718aaf144229ac5b38ef30d6650ec2d1978f03c2265c2f285e1118e23ac4e8822f21ba3f7c0dc81bd2d9530f600a8b2d198d297623b981c85bb034c12d88150e9e06ec16e84b514ba1f2458585b90fba0dec5688c5115de2de418986830d0a)))) (q (q (q (ReplayFast.packedGroup 6 0x53fc895890b15563734a4391e1154549fe61b8aa7015e29bca5785a1225649fc1ba882f0fba46f43628a86a4ff17245559487154647844cf885515060d54a7f941b0766345c53d8409155e205493f512b986e2a9c2e4881f002a4efc5518a7f150647841aa899f10aa506c812912aa77f0f9c9df54af986e2a9c2e494af23c22a8c40f9487155547860218069008a019c02080652b7e1e6416e91e0a95f02bc537809b010a021c4cb888d01d6038c199834306aa02d41848a7b1506117462e51e18112022c3d790090e0e1c243468663152d40961d983e729fe2a0a61bc7c115561f0c32acead152d172632a85c9155630dc8f094af204a4a92a6fc3e30be25c62812c08901160dd440b9487105e1f7455185a12962257c4b08ddf1b9a1ecc3838717152e490cc0e8477204952c62d08a93155e4cb43048a8aa95f4784a588aa7105e52baa58c5c91b0947862e48aab23c24a963e08aa6a3c31724555806900ce0194022804100864a948f085c9155630dc32a948715462a4c541821b29622a1c01f91bd2fba29bc91185e3151d52c6a4394a2a95f17245558c370caa521c55186a70d662a5c54394a392561dfc639548780d2019c03280450082010ca1192a58f8e56f293fca9315062aac54793311515478661b8a830caa20ac55185c723c21a9c3598a97150e170c32245c786660d543ee85c714dd47864158aa31506172455591e129fe506c1d983bb07f629fc88bce3900ed40661a4845a838307040448085045a0d241a88a83105a2a9a7c9c7c9155530de2e48aab14bb1f2453b46218e4a29722e4c5c9152e19543968c370c4230cc47e4621a9fa1884396866129a614441219414986f086c32a85c9152e19ec88b8aa68cf72884396866129fa0054bbe45c98caa086c3e18aa710462a0c33d833306920d5441087dd14ee29bc2e4803f203119ee3e18aa710462a0c33d8aa30d4e30dc4108a9323c253fc1d98f93151d478632a8089010a242448588c71b9a08d462c90089f27005453f8089010e022c7c987070f66265c4cf88c710aa3d6c22c81b522570ff48f04f93802a29fc043808b0fe2177c40582f90c06100c31e8fe12835310e28987028cf7207c66746558cf63e4c55388210cf6195410d86c5007e310c53b901990462a0c1aa9018988719ec32a867f8692208c541467b80860114032806700d2010433d867f2b791956021804500ca019c03480410cf656f410d8f93154e1b14543803f0caa310c895867ea3c3345c53d51bd952644fe2d18a8aa257208c4108a930b624066bee8a6e9887010c022806500ce01a4020867b2b7a30de3e58a768cab3e4c55386bf1546010c022806500ce01a4020867b2b7a1a3410d8089010e195480288cb18de231c6ca890b132e310c61b8aaa8cab3e4c55386bf1546010c022806500ce01a4020867b2b7a1a340448085011619540f08235119631bc4638d951216265c8959019155544ae0448087186f208c541880b10421164804932d0fea0be232acf93154e1b1454386bf15461a34042808b0caa232c4638c37132e12f4246868b0e9e402232acf93154e010c022806500ce01a4020867b2b7a1a3410d86551eb5310e044808b203119fe3e38aaa8cab1a3436281b50d7e2a8c32a87d90619195654381b50cfe022404280870116026c8959025097a1954246868b21aa1d3c53787ad188603aa895c09b010a021c496889301d63ac233fc089010a021c0458d1720860d8c61083b307f605bc33f848d097a24b442a84511c062a0a7c9c043008a01940338069008219ec742c7c32b7938962d68eb0999f1f0c553467b8d722a9c35d8a870d6e1a3433d8dcf199d19ee35c8aa706b619ec5374ccf95462a9c04480850116367c4d58dcd18de24a47ad84bf036a11dc71286668cf719ec35c8aa706660d5c1a28a8314f63a14015867f8d164784196467b8d7219fc33d9119171229da33dc67b091a1aec54386b9199e3e4c55351198f8a2a9a7c9cf93222f1f1453b4f938d1a02140458dcf097a24a44d58d9f06660d6c8e48eb1815e29ba6c2c7c11555333e255854113ba44625c4d56f00ed0b9680382e496cf2e0c72c8b7296672e1c72c8b7685f346f417c41b9974626440dc9073001644ac4a7499190560be617c8b971322333c5dd8b8903ba5f3c8698ad1164a0dfc5a98839030e36145b3855d16652e2666781b905f22e245d186d31a8f002c629c663175b072403b4b89975a333c5dd82f904361a3c9528d8510462d9c5bc849917762e5c2ae85a316a629ac5578b891d96314c8b28dd302fe061c4a3875d0eb63e4a667c2f913225cdcadc4991999e2c2c89f87db1d620be40dc96bb0b7a2d9c5cb8bbb0aba1704568899116a6061c363803d2ca2351a667c2f91d621b1c2de85c1007a0de4667807693230be475886c7222e2c2cc0989909d633ac441182f906fe521c58596af24fd521e88b8eb098a7314c5cb4eb1972e17045688b53030e2eb42de8b6716f21684758881f18a72e2476591651b06314a758cbc10b7a17045cb85a116f22d9c5688b53030e3ac288bc7c9222d50fe23b858ca8771c1c3314be194c628645f054358eea1bfa9ffc255036237041cb53b586fe3a029b6c33929d23a429b3c245017253e297fc6612b961d2a15dc9af10aa324416d89df07fe1d5c12f82baa5874e249b3832aa4d3) (ReplayFast.packedGroup 6 0x2aaa2e4caaf0b1e2a9c33f88130b9119fe2c78aa7010a29cc32ac37914b917265518a8f0b1e2a9c55788151526178c32a85c915062abc2c78aa7102a2a4c547808514e607745378a8b25aa32e453d46558b1e2a9c40a8a93010a29cc044806900ce019402280410116010c3a7877f2b7e1c2c3d7899d1b2a50ac2d090d28b932abc2c78817154d163e3e087c50f862aac32a8a76845b17fc54741c186be54aa070d0451b1102160708aa7010a0d441a2835706b629dc53d8a8314de2a2c0e085a10b5216947128a871526537c61641c195160384553808506ae2a0c11680870116163c54986090c7e25846e681c10f822a8c4138aaa8b1f0384553808506ae2a0c4148d84838308b40328067008601a40208045038226e40708aa70d3e022404587590f6102160708aa70b1e02146c2458f845a0194033804300d2010402281c113720384553869f15461d6480489971326354c6488c490faa1fdc338858f151502160428825152502160328067008601a40208045038226e40708aa70d3e021463789ab0faa089e2d29192810b08b40708aa7044e29dc0328067008601a40208045038226e434f8089010a08d47ad81ed036a29ec2e38a830b9240941ee890514fe31246928a8e8b930194033804300d2010402281c11372022404280e1154e1a7c11a81ed14f63d6c0da808706120c3c1b0809b14de16cc65087d48b8f0f9c941422d955e08b455185c7101a2aaa2e3c0e1254908b60708aa71b0a2abc4078aaf045a2044541422d81c22a9c0328067008601a40208045038226e434f8089010a0d5c1138a770b9208d42e3822c8b930384553835700ca019c0218069008201140e089b90d3e022c63788c71216265c81287c31bce2a5c3838c330fe1171e53b80e1154e0d5c3ef806500ce010c0348041008a07044dc869f0112021404582351eb6079c0da85c7038622dc4c485c9204a242c6e687b1189e379a2e4ca930b8e2a5c0708aa706ae0194033804300d2010402281c113721a7c0459757061256fc1b0875114de414c2d98c448b8f03846674227a23203860708aab23c2089c54743bf807e208cbee4227844e2a1c89f8227150e0194033804300d2010402281c113720384555881f15461a6c54597231535089e0708aab24fe089c549806500ce010c0348041008a07044dc80e11556207c551869b0fe61d64804899318920efc54b8c73151e180c9d643bf80ca019c0218069008201140e089b901c22aac40f8aa30eb21a6c80489931892265c6a988c70436194465f8d5d03c229ec1df8a770cfe40121dfd3df2085089e0708821155503860328067008601a40208045038226e40708aa30d361f2453b8a8b044e0efc2e187c70c8a2a5a1dfcaa315262a3c04480870116178c2ff89b30e0e1c5cb468a96844f2a2c0708aa300ca019c0218069008201140e089b90d36021c54383bf1526089cbcb8a8e877f0194033804300d2010402289b90112022c40a8aaf0eb229b4547422d83da29ea113d1bd150d0386a74821b088e1f2453b80e106660d545378e43007e36e2070c7c914ee070410d80e129fe506c1d983bb07f629fc1138a7b0812204c55742279a2e410c0d6821300fe0b147d140e18f9229dc0328067008601a40208045038226e40448085121224144638c4901c21a343508695150e2a5c2de8813155e089c66681b514f607b4116422780ca019c0218069008201140e089b91df656fc1138cf114f5089e1b190ea81c3231c4468a7700ca019c0218069008201140e089b9011202140438f5b046a06d40f081ed14f60d8c610830d016a026c0708eb083830efc0e08aa700860114032806700d2010474241c18b92010c022806500ce01a402083bf2b7a30dc0da81c1044e1a9c551881f1556521c52e4227808601a4022806700820194adf808901163d6c46389970f8e2aac40f8aa305ba1c243d641c1808601a40228067008201942e495bf077e56f40e0868d0d7e2a8c38487c715562a3c044880b10422abc54986031c8d07061998043008a0194033806900820efcade87dd0b8e168454981c11196365499687c71556202c5478603155d07061998043008a0194033806900820efcade90170d4e089c55181c119ba29da80bcc37036a0224042823103c20ccc3ee85a100860114032806700d201041df95bd010a022c3448685091a1d3c80b84bd145a2a1a80bc0890116377c4cb87c70f622aac40f8aa2877f30dc0da85c90112021404583bf150e52bc55386b929aa2a8c16e86b3277e3d6c118833303c21f7434485a1091a4d4480445c78b8e405aa6ad4af29aa2a9aa74c82d15055356a118a77103e3e4aa57c7c10f8a2aac7568a76877f0efc35d82890d114efea6a9008877f44ac5518a8b0d7630dc2e480890116121c6e295cb0e0e442c9df8aa705ba28b449585bd0666163403b87af060a2a3c0d78997132629dc4728c492a9240cc557880b100a0efc55553bf9b8a1c1c8958aa3095230dc0da808901161ac49df88c7132e1eca9dfc089010a3d6c1188333068a0d5c0f08a7b150610a4194512b8d7624ac3da8dc4986f30dc53b912b223147864108a92a25744ac555881f15461724547804300d20114033804100ca56fc8f0899318922a2c505927f90162aba895ca5d186f172461b8aa724fe0c34187833306ea0dec1d98a8314de)) (q (ReplayFast.packedGroup 6 0x22241188a43148e06e452b8023004212e451b8597149e007c515961914660cd418e88eb13922a2c62d8a6a803f007c0108187067e169c07445978972230c0dc8a570462290c011801f0b86208453387c9146658644158c8b190a297c5178d430c8a1a9c52944b9911206e452b823114861b14523801f0042469c2de8f0f145e33345158a3314b6293c2d392188463291c0dc8a570046007c33c84b90b4616ac5278a2b105e2a3c0ee8a3f145e0b8c2cb88c31a8608c41a4833d036a28cc96d8a368b2f291c2cb8a6b1526224453b8a468973291c2cb8a6b0cf212c40dc8a570042009425c8a2b03ba28bc3598a45149e18247e88ee4948b19e40dc8a57097228ac0ee8a2f0d661704011801f004220bc51f8a450d7231848988333216e28da522c821148912e62cb8a6b148e12e4549c61314952a3e2dc86790d6620845178a9314cd12e6523867909620084012859d128e31bc4948a8f14662a5c5278ee50d4a12e45294a978cf206e452b8023003e20bc2dc8a3f21a228bc1aa8a96951f009452380210b3a251c63786790372295c011801f1ca628dc5478a4f105e16e451f97cf069628bc54bc6b31a852a3e0128a470b2e29ac010859d13a227244a389290cf212c40dc8a571dca1a943598a53145e358cb6745978cf212c4523801f0042009440a8a4b149e2a0c2d18597128e252c49488931dca1a943598a53145e12e4b258817146628ac51f834b1e4519e652f881f14ce2a3c40f8a670372295ca118678952b257431c4a45948a294a549c1b914ae434433c4a8f8f8e294a52dc82114b512e60dc8a57003e0094a118a5f0d661574517920509710f961b88c470d9e07541f28c169517202c52d4a7f980e350a52dc7c914cd06e60dc8a468cf31f2451941b98042009452581b90cf229ac52d8a83102a167c52789d112be202c4098a6714be178c6ad869b0f92290c517963b1465296e5318a7f03721a5c52f8679101a29aa348cf7103a6090a33cc1b91496008c01080250c26167c4a389771936296c33c8a630d2e1a743488a5f1486294c543c7251b7519e60128a4b0042184c2cf894712ee19e452f881f14ce1f1c5258021004a184c2cf894712ee19e452f881f14ce008c64d8a5b037219ac529800b0f925a345198a432a6a1a8451741b99496008c01080250372298c541906b0b3d2a0e30985ff05f2205452746759fa64ca20dcca4b00420094aa085a90b4a290c527940f12f2229c2cf861314d648ac33a8651090e06e253fc7c114cd29ee3e08a628cf3008c01287590cf129de01080250b3d29163e38a668ceb29dc5298a4514c629fc01280230d1a19d44bc88a70042167c2ff8a4a94ef2914531868d0046009436586d114be29ec52793af14ed29ee5228a630d96297c34680230042009440a913b0eb219dc4bc88a714f529fe52787c71042299a53dca4b0c26167a53bca430b463b92522ca450f8a28ca522c68d00460084012906d148a1f0c5294a458b5a28ac2d28a4f0b52290c2d08487148a29ce057858d0cce44cc8004a458f8a608c51941b98cd6168452990670cc2199403b81b50cd616845298023003e008401281cf039228cc517803b14e6298c50180cd00a60ccc52d8a37148a23b468d89770d36326c0048813037129ce2d08023003e00942d283510d3e293c11985f511861d1c8398c1f14be35bc52d4a6f840e477c1af8a9494bb2db45628cfb163126e676a8afc93671a343308bc4931309c403b494d80f601f47d1844290db2e0c40f8b848e2f059c32a89c911d61f24974467fa01a2dda32acbe52e961fda2e4c93309d1163e233825104a608048a1422d81a2584c5bb8b51301e2d94be38f4d0b29022e363877f0d0a02261008076810f434498840858b4e394a034cb95170e2d445918acf25aa2dda033c0610f2d019640597de808b361cb1d93a2801b01040068fe3006d010e020800d003e21b2020ca8f0e2e19fc5558a8b00ca019c0218069008201142e489b90b1e2a9c0428a73010e022c0448a93045a5bdc2f185a714f635248d38a868113163c553808910562a8a044c58f154e2054557867f15560214539865501111c5e537867f15562a2c0328067008601a402080450b9226e42c78aa7010a29cc0438a8f0e2e2abc40a953f15262a1c3d6c5a32f2d1c5e547858f154e0214539838301122a8c36c88fe811319fc555806500ce010c0348041008a17244dc858f154e1f1c0448a970d32287c543467f951e163c553927f0cfe29bc2c78aa7103e2a8c545806500ce010c0348041008a17244dc808514e615243098089150e1a3c2de91a7152e29ec9da9533017e2a0cb0a8a768cff163c553881f1546021453983830b8219fc5578fd7011119fe2c7880b154d0226545806500ce010c0348041008a17244dc8089011625322e4c5c90fe60214539858f154e1b1c545867f14ee3144bb385a115461eb454994b1045a1c5c4ad83fb1892477c69987f714f62a7c3a7841114fe232e71380768f5b163c553808514e619fc53b86c70b72314233fc67f1f251c5e043808b045a39d42c8467f8b1e2a9c40f867f1042208c5418a930b920214539858f154e1b1c0ee8a2d14de2a2c01e902d058629ea33fc5c9010a29cc2c78aa70112021c199838306fe0db45378a8314f6102422c890911d62a1454545c98b1e2a9c55785c91016) (ReplayFast.packedGroup 6 0xb9c35a856092031f0c3e689011e6f4084770880f24dd24063e191770fe20f9c5a383ed282a23f418a87cd09be24041fd92f325f649bc407880d17162e745b68bc309f6323c4af8f3716b65b0c0c38ac501c24b6c1b091469e6f120c28f854f0c7e061c56280af1a1f16fc2c64c8f8f9a274464889390faa02d4490cbc523b6407a480c3150f8645dc3f883e7168e0ecc47e8b311412137c4808ba31f92139c4e385d111aa235c1cb8255125e1c0c5cd49018f8645dc3f883e7168e0ecc47e880f101a2e7403b8bc309f614b4070864706be07fc33c452d8f9a2b8c80f8c8e89f70d641ab8ac501c22b8a273cb31168e4bec1cc8f371f910c5618a841b8f8a1f0c57d8ead16f90c563e08b8685671f143e187c11a6614b486b83fb02ba0c54159884b152e24cc2738a0b16ee2db44fe8c6b024613ec43043158e0e1f04699852d0ea61fcc379897f132a0c54803981f0f561ebcbf186af0abe24ec1fa84e714162ddc4148eca862b1d4c38386f312fe26544c0888d0f8a1f0c3e08d330a5a168486b815d10d6212c54b831510b221fc454891712762484499848109ce282c2e98b7716da27f42538c6b0246218420d86af0d621f442af80370f5e313cbf1818d012a20a457e81b91585106e036890110d624ec42c86f312fe26544c388b1130232446ef87d50f561ea4b6696d5050a157c1ce84bb08360d1c01943158b421f143e190d707f634cc0ae87070f821a5c298875910962a5c49984e71416174c5bb8b6d18d6048c4fe886109f61bcc4c0898712fe354c64888b1132a343c3ea87ab2daa0c54142839d0cd913ee12a825d2e0e43f457c448189f61202298c7590a621fdc4e489c71aa625fc338852b1d2943265b28bb917561a645d993e51a3e4be441792408d870b7436150b78e9e5b3c9785079a0f2001a85ac7390cd130fe22f8c3ea0ff2b142d68b6ca0f310bc82d506b97622c0c19d8b1c8d871b0c5d84dfda7160e1c6fe93329f2b0cb419581e11f2941563ae9542a09f2e4c5ba85ff170940fe5ba8a19159a293461e9076a04b07ec45f886e9d9f3b3c57594891641408e0e7903ea02f2d1c8168b8a814f2dec0538b42a01b1d6465a8f2ca01311cc29585c9809e1722802cb7f197a2d5a7fccffb16dd3fd60168abe9fc7298c5aa4fd3a25a2bda7e8c3c52cb93e561fd8f949f8f20fc42f4fa7973a207c5d04f9390d6217a7c8c33d17f13e3e5cc8b4715c65f0457f4f83a55e293a7b7caf915f62ad4bf38af69eb74cf43e480829e972b7456f8ae515d22acc2a48ada9e4b2d745b78b7f158e02fc2d584da97c307b47c787f6863f02fc1a1831e808301045f04ed980824d9a663c0411db1007e00f8041198d3c8e00f80412fa1225e020801f112d12de02084b6987b007c0208c3c8e23007c02087109573007c0208ab89e13007c02090229dd7010400f90549dcf007c0208fc69dcb007c02092e6855f007c02082ae9dbf010400f918098f7007c0208c7a9dbb010400f98168cdb007c020866c9d8301047fc4eb1803e476274bc04127e53a1602091409ca7007cb4a4119803e010408c4e258082007c7b74493803e010424947718082007c3b84ded8082522a0fcc01f008207e216bc01f00820b5a280c01f008214026dcc01f00823e9a6d4c01f2d893626020801f2de133b600f8cec9b0b010400f967899f7007c02096c899e301048724ccf80824c8a650c01f0082556264dc04129f121160208844990b01049134c73803e5542627c01f008241fa1e6c04107993116020801f1b51310e00f804128391076020801f083930de00f80411dcd301e00f804121910f3e02083ce9807007c0208edc97c7007c0208ede8023007c02080109157007c4554bdf8082007c8274a79808229e2557c01f00823fd2555c01f1e952a9e00f80411f212a8e020801f1dd5062600f8188953f007c7604003803e000a421c01f10852a6e020801f1e11211e00f8846907f007c41f4a97803e01045ef486f803e0104437486b8082007c435484b803e01044254865803e0104432406d803e0104036484980822122433c04110cd013e020804e90c7010443148618082218242fc04110bd29d60208a74925f007c020892e952701046014a8f80822f8a545d02d15692a0e40f927494f70d0c3164a77968a5f545a04a6ba80e2e9434c8b5e94cf3554a824a63967e40b455e4a5f9aa6274488695051589296e241851e94af1b2c3a3921094a71a8463b4a4f95da2c8c5d58b6527ca1a846f64a4b86661f246628a3c948f0f442114a45acc63c945714a43835e310c7f24513a1ea144c7f24a3f835a0cb4194816f27de57ec8f686c1095504860b581208cf30cb433c8328946f584c5748b830b5628ce3099784945f584c5b99631172128ae61090430cf310e40654597a51e0ca225cc7050a86528218bc6c921690a6e74b8603308908c634f8ba683731f34057837319a601dc8e4927a82530f9c83c847c810b0e5c1cf81291f0500964f9831713cd008e3578d14803f008c533801f14c61f143e18a331d5a294a011c01f14f500861ee8c2c803f007c4488a47004200945258a830b3d007e00f8a3f105e007c51f8817003e28fc0dc8a570462290c0118a3306ea28b2011c01f147e291c5278a6b0c1206e452b823114861b140118025105a16f46518823053628ac0428a36803f))) (q (q (ReplayFast.packedGroup 6 0x37ac6168ae3203e2f34b2d8b1903d21f549798bee82af1f0c09a8b9d054202a42f98b8b12422d1c5e18ee116da45dc2fb90630bbe1f34648815711ae25746ad89a116b605dc6f58c2d203e2f343ea415785aa1f0c5b680a90be62f0c18a8ee113a216642ca84730a5623ac8bb82a1015e03445c58921168e090c13c85f720c617e42ef84df0bae04247b6965b16623ebc0ab84e117362fa4b5e92ad185a5a8a0abc157141230dcade885f110a031c1a081ef1bed0b5605485f3026a248489b4135a2ee0a8405787c3015217cc5c58921168e2f0c18a8ee116da090c13c85f720c6177c5048799101a2e8c09a8b9b0f4e2cc416a8f0b1392271c27c852313a2235c2ca8faf08e61722150c7c3015217cc5c58921168e2f0c18a8ee116da45dc2fb90630bbe2b14150835925aa257c4ae895b1632235c6248c8f101a2e8c8528d251661323e6478b9c924302a42f987c317860c547708b8b048609e48bb85f70bbe28243e68827173a34345628811174624846564d0d815245dc2fb906324f132b603c8ae3203e3432490c9a3135a31246ca89ef048a394a480cd6d0b5e32b2150c2a117151e9e3d38d311cc504d63e18b47171609e48bb831509c6138409a87a7277227bc8528a3b185a235cade8ac514ca257412247a78f862e2c8bb89c7139a235c6ca85d70212596c05782a1958a29946af4135862a13843e18b4714121f0459890eb1f920ee44e3885f009e235c4bf898d0bae24bc3918113180e1bca054c7c30f9a3cdc3e18b6d120245dc18a87cd01520f7409a8829104e204493c8b8b17862e745d18ac505422c641a380bf2e4e136c45394a7135a2e643ea82ef203d0a861ee90ff2a06479c20f928317d242a473f90fc826b02a48bb83dd0f862db44808707062a1f3426f8b470f4e2e74150926f101e2e2c5e1813512422b141148b19191a10c450783311877392c03b4229830e0d0405f97272dee252c453855d112623c44d680e917be0c748af8859045200da490c3dd015e4ab43f7807722b643f41d78805231e304c6d642a18f4e1f0c5a3917707ba1f343f9883b124202bc0708c2d0b761fbc2c682a122b6146c3a497490e0924863e18b9d16da45dc3e68ac520fe36bc58c87d30fee136c4e480b5192224848af47d38e9e3d3c3e7cc1300ed1e9e8bb83dd0f862db439f873d194a2034393849b104a1eec3de901b01622e8c5cd8bc30c464b3c3d38ac5202e2c641af915b228a3e8c2a695d9091a2e6485f89648f4f45dc3e192ad185a451434290bf25351e7e4a88909030e3ebc22a845b0802313a054c7c322ee1f34054926f10222d1c5988b6d12021c1c50483150fd6203c4068b8b17862e7409a87d3121225444af8981132e1e9c7d787cf013602bc05884f90aba2b145f48359030e23745cd894b114e224c4d680eb0f3e457cbbc86b100191f4e3e18b9d168e2db48bb8c910fa62b143238359191d1f4e3e684fb01c2407c3ea47a78f862db45ce8135168e2cc45049177062a1f34484895112be265c7d787cf09f21f4c3d389a31122237456280e115c6407c69b48dd8c4e0d640c38c4f11b91f4e3e18b47141245dc3a7879f0f42268c5f68891241612343e98ac506b2061c46ec4591d62116a3e9c07701c20c3c61681ad2b5e1a2c5cc47cf973a282431c863f0bc205dc0c3817f158a313c3d986a91bd6407a3cfc79f09f61f523d3c7c316620c544a88faf132e257c47b8b6d173a04d45a38a0922ee1f343e784f9089e1eac3468bc5203e29bc9568646889f1e9c62787d50802044c22783988f9f18e431f87af0bc2139e0bf8c4e826b1f0c5a391770a5e14ac2918595128e27446e6895f00461ebc31f8b5b255205dc0c38deb158902a63e18b3116da24043838a0922ee44340548b9b0e4e2fa43f58b9d05aa27244e588c713a2373427387d3026a14bc29585230b2a1f3c3d447d38f862db48bb84730b2a167c187830b0b421f4c3e78bc320fe02d40da837714aa20a457192a9005e08da273c7c322ee2404598910d01522e6c16a89cd1b2a271c46b89c919221c9c5ce87eb17d22db418a87cd09fa3eb4084814d02ee26845c58829032e06445a38ac520fe191c6df807722be071c80f42d596621fec74892fb2a062c6209ac123062a13a449983f511b2013c49d8aa713ce271c4e589cd11aa37346ca8135073e09fc1cc41358212044c2e8814d109605dc3b082d513426082054c7f30f862cc45b68901141245dc18a87c509ca138c27080a918763294413882502462d1c97d90eb17162f0c69283b711ba3ce44e489c710be2b1447588d52eea2a8c58c8113186e0d04b6881ef10d502a618a84e109c6139437387f30f862cc45b689010e0e28243e28b9d2c0e34cc4e489c711aa235c4bf97790de624bc12f82610ba24464068813510be218c551883f110602a443941358bca04d45c5882909cd44665b68a09158a41fc61e84daa21b1fcc3e18b6d0e0e28248bb8315015e02c4562907f17d232945cd8b9d2c0e13942718d3309b6271c4bf86f304be098461e4aa390be2a8c1cf825f04c221ac060883ea1d71f0c5988b471f92271c46b88d525f6282418a84e721cb0e5c2e8892e91bb0c5427084e30f862cc45048b4725f60d640c38d251392271c4e689cf192223546ca88550faa18ec31f845508b217441db8ec10f4e0e7c46e893d04be) (ReplayFast.packedGroup 6 0x1f349208b232d2e0d1c45389ad0faa2486346917a8f3f07545764701a34601da325c7c10f8602a45d084870cce0a6e3e087c317421f34c119240847f075436a8f70844f10040898f9d23f5040612a910081ab534c33340a9862a1f1426f80a901aa04042438ead15fa17cc8c992212af220a45698e0d101e2c147b28af52a720b8c585903314da396c4e3854f0e0e235416a829b0fe104060548ead01aa1f1457e85f3047e1fc43e280a901aa2bf42f9823f1f322c0c4078b0b02022ad457b89e9044e31ac39b8123160a3d94357864b10525f8a33cc8d511ae25fc55186f28c970c541ac87d51356268c6e68c492daa607c51d8ede847f1f140808af7044e1fac3e280d515fa203c5858ab50be602a418a84df1052209457a8b0506b21abc3ea89a513462354624864b230a2bcc11f935c8c97122428f864b0912017c2b5c0b30b190a6e3e280d515fa203c5858315230a2484579823f8ba615aa080c7c501aa2bf457b822701520c543e68077232620a408087eb104a2c1435783150f8a035457e880f1616184c57a85f30152137c49084890a3e380433386610a9e43d40e4829b14da0b8c5694101905216ec2f98af71f321fc440788251eca31ac5858b0509b602b40cb801d016a163407f8b01020247c46fe8659047e3bca2b5c3b318ae33e41cc422781521f147568dcf15ed035611380d523250a6e5858f650d6e362a114c60305361fda0abcaef1a4a2b5a06ac0a91d5a137c05483150bfe055c4e8859508e614ac2cc8c911aa61f144f482290f3e2c2c2b58b050cf2111c5e18dc50e022bdc27e85e50d5e1f5406a874f0dfa3d9206ac55d0d5e1fdc4e589cd1b9a365414396c302a603546634bc38f8a27a405a8b0117a63d9c3ea867306660784549832d15e11c062ff8dc515ee42744ad8c491a661fdc6ea8b028ad7209c3e280a9062a17fc0ab89d1192208a43cf8595091a15ac3f882430e022c048968af70d9a1a44569953924e11c063e28f3d0e02074c7c58ad28ad71f1418a85ff0152137c3f689210912147c4b1856b1fa62c02490c3b30f8a2bd458589e9062a4614579935f0806271c46a88d707320e5c2e88255125e3f9458148f791aa235c49783968f3f1f144088d230cf3165424687c50cf2371438087438d5e2bda33cc7c515ea1e642ca848d16022f4c896927122be23dc57b422981520c542ff815713a216542468599016a11cc2958c911aa623ac3e28c6b0e821cb439b8b050e86315c1f08af515e608a43cf86788e871f140548737160a1cb45818c6b0bf2048c3a187410e0e27a418a85ff02ae27442ca848d08e614ac2cc8c911aa618ac3e6892116163d9450589c71396235446b897f1b9a1bcc011825515ee121c5518af3075220ec1d7841f0f1e2bc42c680bf0b7e2ad2551c4e12ef224bc2e88aa292431f14582881115ea1e7c5e992e124e2457c47bc4870daa40c455a479f8e0254e43578ad324422bda380c7cd24e21f545ed8bc88cf327a45808bd3188a19cc3ea8af103c20ccc19642298e9e2aa4341868d0d7a49c20abc3150bfe02a43e289c902ae5f8c75682290e5a1cdc5818b051a6619e2114c4df01520c542ff89c902ae5f8c756895f11ee1f1411483b307ae315c57984890bee147c408854f16163bbc3fb85d10e9e0e7412a86ef0e022c0a114c0a9062a27240ab97e31d5a257c3e28827160a08a457b8dc516024ca433cc811161508a62ff87c5160a42742ef88111f322c2c7b287f682af02a47568229062a055c2f284fd0bbe111c4e485ff01521f1426f86790f3e20349af8b0b230a1fdc4b1874f0dfa52423cfc1570bbe13f418a85e5045219e405487c509be2c143cf8af71b8a237455487c507664884223899712122b4c768911091bb121c4c78e0c8f4f14bc2958dd28f3f272418a85ff0f8a137c3cf852f2142138c5388b0b16065af4580479f92be5b0c0bf86af13d2265c26f844f19421d3c37486fd160519e63e289e9088e27244cb83150bfe02a43838c6b0e5a1cdc0a383e116062c149af84e30cf2113c57b4229862a055c2f284fd0bbe27244cb895f0bfe02a43e28f990fe21c1c63587371d5a27a45818b0509c6282c585844f15ee19e40568ab5030e08a431f444f932e257c35796c309ce344a114cf991392265c48488f70bfe1f143838c6b0e6e3ab44f48b03160a15745058af7161619e409d80ad156a0d641148af1191a2bcc3cf88dd1d62229c22c89ad089d19e624384470f8a1f34910858d00ee2b4c2df8f0307164e2c580820d0cf1055e4af8951062a17fc05487c509be175c31d8639021205dc0c3854f09f2148c0ab8ab518660b5483187f118d602c40a642d589121d0428f415792be17fc31c854f0c7606144a885d7021253ec3e28ead02ae0b543f58243088e27244af87a716164d748c284892b1d1e9e1218447101a2c146ad8af7090e16fcac7858d028e0fc216ac3b313d209e415183df052a21845798a9707fe2a6c3818b0282af1f144af863b02ee3ab44f486390a9e0614a7d89c902ae09e44308a9713de2c2c4068b051ab62bdc150c48703df51fc03b4157848604d463580630912147a09ac0ad029902a618a87c30f9a45dc50480a90bbe17dc12185f320c609e45c58b6d1dc22f0c4908b47054202bc09a8b9d02ae25444af85d71ab62684a7d863902122d6c0bb8185153e)) (q (ReplayFast.packedGroup 6 0x1f34920807916a22b3c1ac864b007a1f0c5d081d50506026c058807700c6068c04c934906be07fc124409981521f043258b65159e16d450e831516465a5c05f85d3206e40d404c88471e450a0e0ea946f259e2c8c6838b3a844f1f3405492410f821f0c5d0815303aa199c05487c10f9a49043e18ba102a6075c5dc8db71756192c5b2892103aa080c5d9919311f625e44bb88a713561f541998bd50f822d945d58da7016a12643e69241159e4dbc708915f164631f4bf141d78d9e45ea0a9c0a90f82192c5b287c3174228743e69241062a137c5768153044e24840eb919305061cec39290011766163427284e30b7601dc8bd8acf27ae068c35b835b13562eac4bb8a99242630f2141c7c10f9a49043e187011741075e05887470cce075c80080630ada147a113c58502a6089c3e680a924821f043e18ba1091211dc3cc864b007e2bb43158b65062a0aa456793d700620d6c4d589a3135e31bc494889110aa3cfc7d484f90a46158c49d893f05364b3c95d8b3b16a20a0c39d8f3d27ca2eaa141ca1d00c62ddc0918627009e21ac1ff828285531f043e18ba10f9a49042dd98230f822bb43e6924125b64b3c18792bb164645c459d83b316a2367c1fe89a3135e2fb442a8d0521b21152113c0a90f82192c6e78b6482a71f04054864b16ca373c05487c10f862e840a9848908ee192c5b28aed17720aa414d852f062a16143e087cd24820c3496792bb061e0ccc59d8b510766367c11382e3135626bc637892910aa421c8fd8b2307fe4b6c4378acf117e00c47d48f150cde350a0a9c0a90f82192c5b28aed05361f34920892102a6367c9eb833317a9054e3e687c10f8602a45d0864b16ca0aa414d86672482248418a89ab134626b4637892917da224464e8153061a0acc15dc5bb14e50ace054862b23260ccc3e087cd2482192c5b289210a5e2ee457687c317420c543e28acf00623fc41598927046a06943138a9710d621bc44088b5115222fc0e18049012a0634223917b07121b8c189866b03f50ace05487c10c962d9401883330a5e1f3492087c30f420b8c25f84bd2fc611bc240835d122e2c8c4358f812185054e4d68c9d135624a4637852f17722bb45b28ba1143a026c05780b11c262b3c839803106b62ecc7f880eb09c21d440a98a9710de2ddc48c88bf017e397c3d08f14855302a43e087c317421f3492082a930461c1c3e087c301522e8433384890f9a02a492087c10f862e8438386670566161495d42b381521f045dc8aed16a20b8c1ab87c317421f34325870716ca490426f86630dc60acc6cf8c41015e4b6c967830f16462cec1d990f7144e1bb44828bb318925af470d927685671c1c05483150f821f3426f89a318920acc5d996bd24ee40cc8c942b3935a32744d58c6f06ae13fc05487c10c962d943e18ba1143a1f3492087c50e1e1bb4159809b015e01dc5678c41034600c488f80eb0386060445b88628567269446a83570f8202a450e87cd24820c54967830f16760ecc11382bb073a043c76f42a98f8202a4576864b16ca1f0c5d087cd2482137c1548bb30566196c490866720e61cbc058830d0666367c95d96ed1355196e3e087c317422d943e692410912196c39894ed25da1b8c59d96bd24ee2f0c9428b2315de312c5f24bc396a257c4b38465b8f9a49043e087c317421224576806301620c3495d833316ee59c42d49647132d0ace054829a855302a43e087c317421f34920982301521f043e18ba10f9a490415982a90b4216ec9eb89ab1b9a59c460d866685530acc05487c10c962d9415487c10f862e843e692410912196c5778b2325b62b3c2da93d68cb726ac32d8dcd00c659c405892ba95df1f0457683451b9e367a32dcbb9134a26ac4bf8dcd0de659c43d5825507c65a6a159c31509c61394373864b0f821f0c0548ba1143a1f3492087c52ae60acc244806304f20a8c14b830f013602bc03b8e13159e196c0d191011646078405b96a9107e22cc0e142b381520c5427084e50f822ee4315864b16ca1f3449082a90b764f5c4d589a31b9a3124b3882b3103a49da154c7c10152192c5b28921062a138c2728bb90cb60aa459149218b522dda154c7c101522bb41a283150c962d943e18ba10f9a49046cf89a5135625fc6e686f30f565b341548a7323262bb45b28acf00620d146cf89ad193a268c4488a1d0c4e02fc76f8e13025a03a232dc7c117722bb45b28a1d0f9a490496d8acf0b6a0d6c6cf89a5135625fc6e686f32ce21eac154835d061a30e404d8b3b1c26098461e91928c971f043e180a917421f3492084870c961c1c49085b715ae1a3432d86cd0d761b545398bb91756080cc168aed159e00ec5d991930b5a4f5c4d58d9d1b9a25dc59196711ade4a142468a589243192c38387c10f8602a45d084870f9a49045ca892115ae1a3432d86cd0d761b54101982d17662bbc9fd80af061e01442c64aef95da2eac5dc89ab134637344bb8c492ce22f445f9924f164607842844ad7890e45ea490c0a90f822e5432587c31742121c3e69241062a16842df8b77301e2b5c0e08aef14fa248401d8707090e4f5c4d589a3135a37344488d95241618fc246854f09ae1b3435d9671040660b2577c7c115da1f3492087c317420d7475e90730e8e2ecc5dc86b127ae268c62488911b8624e4c17927695af1f0456787c31742) (q (ReplayFast.packedGroup 6 0x2dba553cad915c22b4c56d8ab315ba508c0c38ae513235e5c56f47af8fe65e4a111cb3f0d662d320dfc0a90f921a343ee81bf102a20bc41582f90446121c56b8ad3160a2bd457d869b05c62c046e2892b2d3e1c1c57c874f062a40cc2c689cb1b9a1ebc2a784dd110303ec01d4223837e205417c882b0d1a20bc3ee833301521f240448aa729ca29cc2448ccd06f63c1c32f888104462b6456a84091322059c5598adf000a184c2d596b684471a343ee8f070cbe333440a82f9105620bc199808909be1acc8788b4d163e26440b382230e9e1b0c8da868484472c7ca018c99139e088c42a8ec491032af456d8b6116222cfc17184091102264696780b100ee605403186c32b6e4eaa440cb3f02ce3b1448488eb1a0e2d520dfc68d0fba02a43e48881132229cc666837b06ea20e45ea81bf17ca2fbe9a08b5497cb1acc56c8ab315be2b542f192d515b906fe5658b83169a2c7cbf281be97ab2d6457086b317212f0e3508b8c932302a43e48881154e2f0c244868d105a204c66687dd06f62f5452b80b12846264403b8ecb039e440477d92cf061e09549cf81671eba0ecc9864bd5a8462644bff8a5701624b3c0b38ecb000a38644e488eb13a24f0ca70912d1ff52f0e3468813132220b43ee833315a62bf457b8af50d422c04325868503c201dc1068afb15e22bbe6d08d57190d2a9e3468aa722f62b4c57b97550d422c02553c68d22f629ce5698af70d662c12440c68d0fba1f242438ad711022c048958a27a6ea5a7c01d831501f61632440c7c90d1a2b5c56984870fba0ccc335869b160a20b44098b0b20ce33148d98af081531a340448bbd01522eac4408a2714e62bb4350869b17722d942438fbf176602245de882d16a220ac5ca881317822b5c5848bab143a2e1c27284e32f6a2724475906716ee00ec642955a94e72eac440964b2e9e4ed44908bb90d3248845b24a2781122ef40548bab0b7a16e42e08b650d421a645768bb9105a24644f7cb77172a0db44098bc1183a253e1fd8f8d00ed249e2b195aa910349d45d0868f0d261a549e38b6515da16f4b9b40a981122ef40549275174222042de8b650d5a1a945769767278d220693a868d21a233343ee8f7f06f60dd449093c6815302245de868d0152592c44097cf276a22dc490c82b1233204c7a848b781122ef4440922116ca4ed4be78b232c962b3c5dc88b717824a4c5bb80bf122316ac464cf39170d0a7614e94f6916f02245de97cf102a3a745bb48818b7a211e03b858984023bca054c0a90d1a16242de87a19de615f46fd458981522c243468589105620b44098b9516a22f04325868503c201dc1068b231b2623ac98e8b868f3f0174b738299182d192e89587b51e7a5264779458998c22bb4054868d17721acc5b2848719825a7c33289d5062a16341a292ff2ae6146405980fb09b90d165c3892b0e9e2ddc6608bb916121944839877f129e528c0a3813b206620bc1d789cf16a24be49b48b3a862b330480094a3221502a634694231772026457686b315ae2d9204cc1d521a20de46db8589061902263e687c10f860c5405492411742192c5b280990d1a1f4435a86af0d3a2bb45dc8bab03aa158c4b18f3d0e4a2c8c3a382ef176602c45a884e509c235d4967830f007a2cec1d983fd068a114c169808904990d165918b5116760ff450e8909120e23ac46a90af072e0e6412e81a9186d0a0e72e94f481330c5405487c101322e541a28acf05062c8c3258b650b5e0d1c3ea89a311221ceeb9391928cb714ac29184bc8a5f1ddc6cb43458f8202a41418b230f862e843e69241015e14bc19983450f3e0c32297c0a90f821f3492080af0f862e8429797e306e60aca297c0a90f82192c5b28099172a16bc3ea89a31122312418a828316461f0c5d087cd1b4249dc2b680a90f8202645ca8315177214bc2ff91928a5f02a43e08099172a0c541418b230c962d942d787d5134631246d089ad1b2a22445f689ab1b9a287448096c31e3a17940bf8b7722ca482c6c2852b194239743748770850702a43e0864b16ca02643e18ba10f9a490418a82830a5e2ee432d866db0464b6a32dcb51172a16bc5678a7d06b21f544d68d95005a1734b61452f81521f0418a864b01320a0c5a88b65172a16bc3e18ba10f9a49042b18aed06ae1f544d188910a5e15b65b28b950b5e2ddcc07930924161ddc24696e48a5f02a43e0864b16ca02645ca85af062a0a0c5a887cd24821f0c5d0856315da0d5c3ea89ad1b2a32744d1889118921f1493b8ee3147627bc69287f7167614bc435887f0ada0d848768963261115b65ca8acf14fa00c412280948ac71b3c237c35f22090a0e3e692410f821f0c5d0835d1d7a0a6c14182b3a39201da14dd72125090a0e3e087cd248202bc04d8b9516ca13dc14197c7053631f428480b51c260aa60ff807685371f045dc87c317421f3492080af088e0c4c93b829b30324dba14dc7c10f9a49040578acf01362d942d78a1d0f862bb470993fb006226ac4d18dcd125231247768e5f2142317c48c815b154e19b2141c0610f821f3492080af159e1f0c5d0809b06ba3af43a38eaf01ae06d44648aec8493160c8998700844f10dc488415394a630147d4409981521f043258b650f862e843e6924102a6089c244807916a2038456785b506b21f544d289a317da22448c980a90f82) (ReplayFast.packedGroup 6 0x20845c58a09158a2df477094b9113a169c0b387d3206627344e78d9510aa31ca02bc68d104206fc5c587df1f4e52e46618b5b0d3215745cc81dd0b122b1401e80571632208c66acb8b168e061c77096f6998720842de95a12a7e202c58c8ac51046405c17c41bf9042207c3e58b0515fa1a943538af715a616f4ad0953f10163ca45788ab529720be48168af4823302a43468089037e2e7c08c8bbf101a2e145db86a9178a330c80f86a5102237a459086ad101e28e60448b75159a02fc5a7833f1726413c52681872e4e5bdc4a58523112623c45ef91d48d5b02bc1bb85bf0072458c0814119815206fc0448b9f1432137c51c8b4f02322bac80f86ad176e2d8c537906319aa177c2fc82430be62e1413c8b93209e37ac59c8fc9138e27344e788d71b2a21547d78dfd159a02bc18781cb00ed37f6b878c429bd7418c6d3917900ed369eafe807699ab02a426f8089037e046480f8bb7173e2bac3568b6314de418c34681bf173e2bac34a8ba9203e2edc3f8873f194a02c4187914509361a12537c5f70e7a120ca0b4119811202a40df8a3909be29bc1d983dd20c62ce427b85f701c2046466a86a9090615a4a1e4cd5904a02a208cc089159a2d3c2018b7514322e4c8278a4d030e164470a89c9138e27344e888d51b2a16541cc863b08e61744095811894df022405481bf14722d3c5ba8a6f181602245ba80a9159a325e0448c97104a2e4c8168b2106be4c5412187f0992f329403b81c71f0d29be0df8b4f0fe61a345e28a6f16424eec6058acd150a23ac4e489e71709302e05792ac947302a40df808916ea1a3426f8a39170a302c4138829176e2f1480f8a6f05d60bbc5908acd149a1bf405f954a981706fc605901f25a1302e0df8a390fe62dd434682eb159a209c4148bc50d8629345379077017e2c8251cc8270d5127fe7608a9689d713ac3538a3889d72ba434a8ba6837f1a344118821103e06fc27585bd0b822ac466b803d06f2202c17c855713fe1a945c88b4d16e62e9c81682c3163d27fe5ac8b3f16aa2d7481682c31621155e55e86a52c2513ae0df801502ce1a344118821103e202c3ee8c51199a0be41bd8ec30aae13ac7e296128aaf2b743538b7289d713ac5c8955f0b4e27fa275c6a71f7a40b456a41bf8d1a208c41087df1f4e2db40df880b0fba31446668ba306f63f1480b8b18837f208c5a3882117161f7c7d3801502ce16842de85c116b62b142ae818710162e8c3048e751f9102a634680a90f8e06fc93d9275192e2c6466a83792c76314447f8b5b0b4216e4a978ac509d620b44099017174513ae3e38b8b24f62e742ae8da7181618246d88d392dee27440be895f1392155c8838dc3221213ac6f2c8d9152d33563e38c97163249ec93a8cd506ea0dec6eacac52a5e365c6dfc8151b4f29846b64d97aa5e1f1c5a38b1917462a1447589c920424ee26bac7c716321f1c1ba837b158a125c4158b6d1adb2e2c5a392d516f9335634687dd0b7a335466e8cd6992f49ec93a868d199a16f4a978c9719aa569c66b4c978f8e1a3466685bd16b63c3c01e8ac50b7216841b18371173a1a645cc846105850dc63e38b8b2ece20b45cc8b47030e5e5c5be41bf81521a340df922d06e211bc0df83710d1a02245758c9716c61a845d48cf980ee08347794c97837e02a467c922c86e302a40df922d0d1a0dc46988ad7192d34c6057837720c9325e04481bf015248b41b89823192d343618c831b03ca07a4670c0c3018a010264bcb6315d61a845d486b3176e258c346922d2ada018c01f80af16423cf4967830d0e4a2ce4199837317622d3c6b592e507fa0eec0a18ce114323bcc5c28ec9209e078464b8a9a99c3258c03185bb14aa379403b81712c2233821b8c089037e02a4916868d06e22bac67c8b630d661a845db8ba912c655b403180b11a1a0c3495d83889a1b608c9164cf98d1a2b5a1b8c0a9037e48b43468ad7037e0224566868d007a211c04481bf16c602a43468ba90d3202245908b63175248b4a94833306e22d3c0ea8bb7143633149678b3907fa10fc5ba4bdd81122d3c5db8a1b245a33149678b39164218ac7648bdd120e26dca1d973c998b02c460b4a1b891242d20dfc1bf29ae286a656c0810bc62bea621c1871d4218ec27c85230b6221846214a1b837e592c05487c9156a286c57a8cad102a16e417c974f15e2420457c8a8511d627244f38afa995b592c3e48ab515ea2bf457d85e315f2169c647d64b156a061c57c8ed525aa18ec578895f234e274457b91650b2a5cb45804a1bac961f24346837f105a20bc9da8a1f102e168417c87af15ee2c1455a86991602286c5788c0d95fa2be45828ed50aba34e44e8895f220e2bea50dc7af15f2205c17c93b50b42081cb678c0d14361d3cb608afa8f5f592c1bf8a1f007a0264a7395aa837f02a43e4868d037e16f43d7882d229e29ca5f2cb550d662dca3d7c1bf0b8216e42de80a90f921ebc17c881317aa53945398be5191e088a5f2d4e50f9229cc5ea8adb15d2424c5f24c8f8b8216e42de909317df30143598bee980b2b2c5b98b8326622c7a553cac716fe4cc458d47af837e02a426f87af0f9216842de85b90b822a9c3468c0515ee1a843d08b00980b1a34a118c051786182460d905913a227243fb939f188b1d3c00586fc98370d8c2664bc397862d62602cb550d42))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c34286891de6090c263858d015e02c4183803b00c65e4428c84dc898f12c424680770396090c0448b7509be16842df84c70b6e2b345c9904f0b2a250c4a389d112d637344e484710a3e5052238c74f00ee072c04481c715d606d45ba81a31d5a2e7c50c80a90e0e195c23f8471122e20fc05c8a690e7a1ccc5db8bb11b862efc4088e1f169d29a63a7824320c6018c24d97cd0efe41da4b4c08916ea2e1403b897d1d5a2e7c05484770b0a16048cc8a69036a06b43428ef30e9e120c831941509361c1c3a486570efe25a45df8c49206529a62c28089170a01dc0d184df12fa3ab45cf8a1921560c3c3f7830d169e0ecc8318b39066613dc28d848319f23bcc4238b2103c206c457583fd1bee1c0c47488ed1762235445084e5186e0e624bec08914322ef493d8f0712fa2d3c03b917b0b0a073ca6e8b85090e122418792cf066633e4779884707662ce459081e115d60ff46fb88e911d6235446b890907320e5c6ec85d30ba224bc5db8725176125f693d807722f616140e784892575046619e808916c62dd45c9904f1a9e316c29189c911d6274408c489f97262edc5ba8bbf159a293405f8d3926da274459c89c9246a370c7d942c3970a2c845ba8bbf104e49e45668a4d017e391479c907707f6398c36141fd84861fb459e41bf96422efc3f888fd07ce3a4c5a793bb13920cf447589d121b604667ef8d0c815302240df811901520b0c39b8bb703fa121c5b186b315d601dc5508ba90d1a16220fec089037e046405482c30e6e2edc635807715422ea43f581fd0d1a19940e481ad035e227c8c183af02365764afd489f8112046405482c30e5a1cdc0df8c6b0bf21a34332889f177e1b0c5db807716ea068c3f58bb102461c1c0fe8b0714322ce45c284e509c6138481987a1138e20a44bf86f32ef2097c81f8edf032a053c534489f811206fc03b811903922bac0d781ad036a02a41618737176e31ac5508ba90fd61cb45d881230e0e07f45838a190d1a20445c28b4f0d0a1a24171874f100a30541d4814f16720ed4b698edf2ef209744be889e95431a6434d8b63243a2baa3d0cb4f176e2ec450c8bbf0d8636d4a7789c7186e25fcbbc42c38d1a046405482c3048659fc03b42c3823202a434682c30fe218d68c284890cc10b0e08c80a90d1a137c16194d329f90b0e0548089037e2ec43f883b3167207f45838a1902321a3466086630cc22d8c2448c57169e2e141618b93101e20945df8b75176e1b0c2018613141653bc4e385d111ed0b0e04481bf169e046405482c3177e20345db86b3175a2baa161c089037e2ce450c84031a4a180c4e388d511ae439495c41fd82323ab405441bf823202a47568119037e48840fe42a98fd21a420fec0a9023206fc411964b1042207c3d08e5305f207f40b386350e5a0b746da8ecb1392273c475885529e20aa42d0974f1f6e168c73f42a981521a344108e5305f207f40b38119037e208cb2587a1103e18d439682dd1b6a273c42a94f1139a36544e388d5139227444758ecb007a39d4154836d0586244a31ac1fd02ce02a44108119037e208c72982f90f42592c40f8ecb1f9227244e389cd139e23ac4e888d51b2a2154a7886351f6e39fc2d18e748c6b592cba785a10552244c2be981c85531a6465e8b7283fb02a43468119037e208cb25803d103e07f4550836d0552474a0fec0a9103e137c34681191d820b747298821037e3b2c311882305f21e84b25863518e61f744e489c7139623ac4bf8dcd1cfe2a2caa28077108e0724256878d0cca198c24487070fd615e4535854d0de607f412a894c9d831cb487a80768c6b02a43468821023206fc4118e5305f2592c7658c73139218d44758e7e8c6b1a340548119037e394c17c882110463b2c63989cf10aa27346ca89c92c9653143d08635151531ce411881f108e4faa31ac11901521a3431a872d30512a2e5788a8b15f118d605488211d96208c17c881f0c6a31ca73fcac316d62c5c05f972e98e743c4a8a463581520464411881f277a272c6e688210b42592cacf82dd111a003c4e880891e3e31cc27184e1157a3dcc55b8fb51ab6182c2048c4f0c6939d676582f902ce3d747db979908765cc470a94f125665d042e8909c9ca7202c0544e15960a4c9ca8a4c59a19e18fa3d0c8232c961a34410881f15762d145a68b4114ee2cfc2d8869916921e8444bc80b05f11e86b258abb1522531458780bf1a72252c4e888f113920c7462c87f6837f02a441180a90d1a208440f8119037e00ecbe194e5112e1e843ee4dfd82ce100c7dc8310912f207c410803b2f8633e41c2422384462b620dfc0a90d1a208440f81191e1e002447f880b06660be40df8deb29ca2f5433d86091de60b749de81e113963734b128d59112e2b626f5c5c1103e121cbe180fb19bf16340f7c1ef0485225e3598b3e837f02a440f8009037e1acc56e41bf8152046440f800918464b8c5aa411981521f7c346808909be0464964881f104206fc7d38b8b15fe015c66b8ae319be16f434d880b0fba0be441183331d864aa46f580d1146a2db40f2c4090fbe3e9c50484df0c12316cb0a8d591392271c4e780c3018a07940f489d111ae21542528fcb1fa21164229859502ce05dc1d983c30c662df444b85d717360424a838243026a11f26f5c81f00ae208c761880b05f206fc3ef8fa715fe) (ReplayFast.packedGroup 6 0x1d3c4dd8997130202a41e688b7278a1f242f189e916063664b9e87e709c25de4379934b0782097c42243cda1d2353a1c6c09124ea037c315838d1af20f34729d12b108d0f3693a964b139236346f0874f1376265c4af80a9116e4f143e485e313d22ad476a8b031b322be43f385a7048a13849a58285191e0f326fbc0df012249d4315821b1af137863a7877f1a9d35e66bc8a279de6121c2de8a27143d35e68958ef29a9f0be43018d298fee0be266dcb050f963e9a661d6492d660e7cb9387cb156931cebd68ae2967b52e4af596b31016208c17c81350f962a8680b8ac490a70b8c4294a8baabe2dca4e2c55d24ae34524bec9c9139623ac6e68d151f9d25a6383939888a32afc5a08d2916a90c4657f8b0515ea2ad45698af715f6180c734405590461f7c7d392a915c63c3c01d94b9104257ac56285a7168e207c05484df10160be47658b7d1fda059c3e98a6d0fee153c2ae89c916b6274402a409188a2037c410881f00ee024478788231d52585c1068d2b29721a14aec848d10161d3c17c8ecb0fee27244e789d110aa16542cf80b51c2e0fec9f095eb0b4e0c4455a409181be208c06f80910b7a3bcc0f088470b8211444108ec712d235e43e5880b1dc22c645a38d5905f125a606f80910b7a01dc77981ad2e99079655d8b431d122d020c7cb19161e2c7c55b8ad52e9639a4588409188a2037c410881f0152202c3ee82f91d96208c199818f0122079400a837b02ce3d7474980051392273c475885522ae3f3c33c9291161d19e6bd0831913c22aec5608ab303c207a484382e30d0a0edc3a78ced14d90e7e5be911d163107960c787dd0666208c410880b1d960be440f866b29720e14004839f16fa2c645a38ae315fe4aa45c58aef03ca07842588ef2873f207c00482f900ee1f2c57a908115a61fec73b82e3139e2c0c42a980108a616341d997ea831f208c40582f900ee20840ee858918a252e466187cb15fa04d65458af48123037c3ee8333104620844058ecb05f201dc228881f0152137c04881351de607840d8870305ba4ef44e489cb11d637340c780151eba587cb3683192c49063eb598c99190e5ad484041358b021fc41d987dd0666208c40582f900ee207c241906301a64614ac48e0b02ce3d7475589c9138e23ac46a8679072e095438140918b02161423b88231042202c76582f900ee207c38390390a361fac09a81671d2627244e5809112da23ac6e6907123320c3c7e79145036a1a1432b874f26490246ac38090826b0b2c13882970e91024603b8eab10461f741c2881f270a1fac38383331042202c76582f902ce3d7474989c9138e272c47588d51b9a19e45f4809100fa063c09a8109073e09540d994a103c21d3c18c94b529de2c3a33cd6b32a8e3932228c0df103e3ab4228848719f201dc2be8ef3108e082c0d8880b0fba07840d68a2105f2208c199866305ba382c3f589cf261e110c42a8c992706059a228c0df1d5a19942288077039206b47798a1f25c6131e411838488a3208440f8f0f19f2585c85640df92d2022406f92c92482131c3308737176e1cb45d895cb04861d04635866508a22d3c583807719f2072410681af170a2dd46c78aeb0e9e3ff433c858d0b7e0e2c4ec49698112037c9649241098e198439b8bb70e5a2ec4ae582430e8231ac383866508a22d3c58380a916422f1c03b81c9035a06bc5c28b7515d61a14779874f0cf216342df85b7159a2e4cb938d37113f37344a346798246022450c80a901361e3c93480ad075e2b3459c88792da6336c76f44c78112037c964848719f2022406f92c9091249042438b6308a22d3c58380a916422f1c03b8ef3108e2e145ba81e1036206b45758fbb0cc62edc38393d905c62efc4e291851bc2203c476908b1725114604480df2592490422886790112037c2639241259220a441386612b9619943968243170a2ec42c684e509c601dc67c8811034606b42df8d8f2a9a1d3c153903e8cf3022406f84c724824b24414904f16ea209c5db8a190b0a1984ae5870718d61d04396878f024602b45d893ed149a2ce44088b85177e139427186c3141641dc33c89c6898f4b2458392411642227c2c28829209e209c33095cb18d6090c05684c6913f2c8492092c91052413c4138b0700ee1144ae58665048606b42c68ef30b7e131e408889e88a32dd44148b93104e2edc24384890b022d8c4238c571f321fc45758bb10e0e5ba4a8042c3986e175a06fc97d011201dc26380df20c60c3c7c3979100c60a5c0d98201041a35ac40888290585037e263896901122dd45c2807712fa3ab45cf80a909ee17dc55081e1040206c41068aeb01b22c8459c8b3d0b1a02bc56680bf06860c7447488ed11de23ac46a8c6f114e2424b938b93104a20a45db8b4f1ad60b8c6a183fd0766114406f83990ba634e259ec08916422bac5ba8b8500ee068c50c80a90b4215fc855830f061a2d3c1d98333071237dc1fe85bb0b7e23a447688ef209e2d8c46a8c6f114e0e6400b8fdf186d2a860308077098e3aac4b4808909be25f47568b9f03663bcc5378b3d0e662a8413b857f0fdd2cf653785f70fe223f428f83e71b3615a4b5e883a954317dc2c680af176e1a2424686850e9e09540308b750e6614645d882771c9a137460883dd101e00ec4c0934917262934c0344c792d201dc4be81c7035a)) (q (ReplayFast.packedGroup 6 0x12ec4ef811508e6010238bc59b0b3227cc24685fd24ee34b43c491ce8c97222c44488d511220e742e98598884f02245ba8b8524f601dc0e781a301221aec5b186bd15d600c435b80a9013602c42c287010e0e41cc5d884e509c6192c0308717164200ac8808255113e214c199835506120ca45a783d1084e366a44fcbb1170a068c5db8a19016a30f41968331054e1d5c181835d231e09dc5a78c8d10d3396c5df485381ce222c444897f11221bcc2cd874f091a1a2a38bc089068602fc07388e7111207a44488d390c4e174c43480408c97073c35d8b630d7a2bac01890e300c60ccc14b910103c200ac59080bf11cd0e36044818f012249ec35b8bb70d7a2ef4057866d05660ccc1b98aeb169e0b8c5908077039e35ac1d9831b21322ce46ec90f7121209544758ca722010c6e244858d0a3a1c02159c0af0565063e04880a909be1ae436286c70d7e110c0c793c7063602bc86a92db04ea4dac015915b1c060ca403b8d9107f64f8417c82fd05ba4a74aee87f90f8e272c5719581168d0c6e849831b105e192a18dd0930c96424c40b831b07a230e4185915b075e291c854431b85f254bc0b3831b0f8e2b3c5b2925f0b56600a18dcac515c62c645ad92331951063e04886c70d721b1401f86bf01120054411880b1042059cbee82f921263b1c7ae81831d96063c74984ff1392272c4e688eb13a237346ca8fcf063618dc00280bf22ae03145628abb157a3ed42d190db18f5063e17c8ecb007e208cbee801502ce137c763838d1d2627244e588eb1b9a3f3c0c7874f13ba1bf41218914831f060c054818f0f522b0c2ae8abc88871f64048438d83060b74054818f158a2b0c4f08abb2996584c5608ab3157a2afc56485a30aba34542ff978f05c6138427196c7133e31642f2885502fe36a454b418f831e2e445b98a8b169a2d842d1951e831f063c5aa8b5716b62b6c59f8b592e4e227c70f418f8152037c07f8b6b16d22d0456e8e690b9a214a0c1c18f162d03fe2d580bf01fe2d145a18d15113e24e207fcd0711da373468a8d3715c1037e58c8b6d1716157466a409181be024407f8183071a1f7466690d106660dd4866837b0e2e110a303c7c71baa2c62221d3c72a5e192c30387c708862b146df8b188c0f54bc5d08acf16462d4457688b7102a0be433f8606916f2b3c59180bf16a22e1c50e80a9172a01a4c078a7d0b4e5c9c2f296f71286252c2a7852312d6224c47884dd24320c745ef8477043e3a1432b471786f60dd46668d751241192ea9781bd102a0be42218b65159e2c8c33f97a916a1110e3e38d97158906f69e381bd2a5d0e360c180ff0122037c2de838d00ee3bcc2bf83c1835a0c321c6c5c10b7216f42d0837506c60de41c68d750bd50e361b18375278e0a26a9785c10b7216f40dece9d0f8e29845628d6d1631060e07f81830afa45ea0c1c0df01fe026456b8f070e0e508c04880a909be1f74666833306ea01dc779917b035a07842448585259e0c3c0b382a30e9646d43a7877f05f23d740028c99161e2c7c56a8e5b162903fe04880df015249d407f97df102a20bc17c882b2a260ccc0c187c916ee22dc5a883cd037a3bcc0f08077041a2c8c33f8d58837b20ac9e2881505f249d4b46892b0e0e602c3a78e5a8307024406f80ff2fbe20ac9e28815105e0be493a80a915f22bd40c1968d12564884383980b0e9e396c1e6418399f2037c04880ff2fbe20bc57a8af92a260ccc40a82f915e23bcc0f093d9301503fe04880ff301505f63e4813481ff18ac048927501be05f44e881bd01fe289c26f80df012205f44e881bd01fe23ac3159275015207841448dfb091208ac67c8f550422060c33181b100fa58442be87dd06660bf416e874b2ae60a8c08e83af299a059c17c883910ea328c38b8af085fb1e043824183a4ea0a246fd84ab1de21d3c24481e1278a0f34315975b036255d42be87dd06660bf43bf82f91d9620e43fb8ca308ca117c4e683a91b2a1c5c0c18b0885fb1c1c93a8ef10e9e4f14af7874b102e201415192470752265485789b7219508ae03f807b2c4d03fe93a912b0c563bcc6fd80ff16ca2ddcc0785a30b2a1234778864b24e903fe895803f0f92178c4168af715ea3b5457c85a30b2a166424680b51de21d3c3bb82f90fee27346ca863b02ee061c55a85c10b0a03fa0dec09124ea037cb25817d13a206f445b87c915f22ad4b93961715e106f6729927482fb024493a899713920e34144817d108e137c06f809124ea0a2431580a9079a01dc67c81ad041606c43318707037a4f141158817248e1d3c609825a84570be4765953d05ba34a20ded275105a192c4098c171de2110c255813d05220ec20bec09124ea037c1c689c912be059c0be87c903064f144168bf115e9060e14487c915ee178c84e8af882fb024493a80df071a24241e08dfb08ee0f340b389c9132e2c2460693c502fa2b3c7878ca316462d441fe8ef882fb0244315828916ca5f1c50e81e10152137c1a780310b623cfc4968893119a08cc11a81b505fa06f416c866319b21c1c0be81831dbe2ecc39887970e0a1d3c1154c0d82ce20b45a88bf19a4a211640982f8878349d4144964b040e0f0445b882d12410f06b25862b0f922fc455a8af715e2205c41685b1181a0be21c6c09101be37dc1c683c1079b1e7457643c182ce272493a8d8d1bc2) (ReplayFast.packedGroup 6 0xb8c2388443176213842728b07248202a426f8bbf0f421b0c5368b391cb6153c38382d5230d11fe0448121169e2dd40d184431762138c272809102324b2435b8bb70d7a2bac35d8b63160e4904054847f132e2724bd884a5069a2efa252c2e32f0e43ba23fcb211ffa2d3c5ba88eb13a2437468684052776010440780c317264a2c49c44718112046409092c92482090c03b858128fd110e04481210122046496486b7176e1af45758b072482137c3968e0d2d7a1bf42448bbf0e9e0c442c08f988623315c8c28b4f1672100c9b28ef8824302443eb811901221ae4362964522ea1afc66d86c718e619ac09081fd05c649d405484df0886544caf5880b05f20c44a5c855d2c9229b43a7825b0dfa1fa43998be9015a34d2213c7cb05c602a426f8a6d0fa6059c97d8ef91dfe3492188cc7322ea336c18896490f96180c5ad8ac50aba16c444e818702ce18fc3e9978c871b373487741fdae523cba090c11901221ae4bf04119812204843eb8118837f1c1c381929c8233022408c8acd143204842d082f7012219ac0548b75037e1f7c7568b9f00ee15fc0d18b85071a00aca818b4f07a62bac0fe84b10d8216dc5db84c91726413c171874f084e251c4a589d11b9a21544af87b11e7634dc8d689d7048a1c6c75883ce884f16642ca80b909490f4e0e389e2871b04842bf8077037e3ab40448b7502322b340488b21071a20942db88290dca2d3c0e382010fde0c3c0d98b390766095468383fd0ef50e360448b7502322b3459080bf170a06fc090857f00ee46642bd857d09be3ab42d080911726172cb9384b109a21b043648943128e252c4e88aeb12d6373447889c906860c740f084c914d2147c238830d21560e220fec5cb104a1b920dfc089012249ec35b8bb70d7a2bac08c81210d76172c2d080a900ee15f42bf81cf23921c0418783330e0e06fc015835d22022d3c12a82e3106a07f41d0956f1d162ec48e0874f043f1bcca408d3683fb09545a783b3054649ec59c92ab0e961bec8cb8717207906fe1c4881d07a2391208cc121012202242e080af0b7616fc5ba8b9316c604645de927b0d6e2edc03b857d039e2e147648701061e427438383b32cd625720c7c3e705de1fc208cc091011204842d085c10b7e16ec8278ead023203845b18b7515d61b94406882728621eec0df83ed07ba0d8496d8a3f03b5046675680af0112177c2fb824320c6050457586e5101a209c5df8b4f023230b45904119881204620a0c37724010486048818f071a137c7568121028202240578b85015201dc070919916ea2bac121858d03fa1b042618483176e418c031941523720c3cbe68707169e45140d78705110e1d3c43441fd95d62dd45b190390dca20344128ecb251606fa0a0c0af06c230b4a81906307de03842fb858d090600fc3728825210504860c7808916ea02240c78acd071a02440fe8a4d235620a43648b4f02422c841c481411672341c5c288eb139202240c7838d104a2edc414880f126e2efa0a0cead02810486044818f012207f48d586c915d60e3452685f310522d3c4128bb70152137c09088fd170a203c3838bbf1cb61d3c3e786c283fb07f41c6818f0122022421383dd043e00ac5c283d3286210bc5df90771e721b0c1fd9116885f10c4b278c8c87a70f742ef85f7048617cc5c9904f1272250c46b85d702120ebc325965a843f0e3421383dd0112063c5668b21043e177c12185f3170a2e4c82797271286235c2eb81091b4d087e044818f16420e3421383dd03fa2b347568b9f012223f4a188707176e087c408882905de2efc5c9904f15d634e41a1894b13a223c44e48bfb1b860fec5d890fd17ce0f4c399915b0f1e4aea10fc0891642087c5df93bb1e722e1210fc089159a2d3c19f8bb70152203c5c28b93209e5c9c0c3894312965bdc4b5889311e2148c2ae80e917be0c7451c821f122e11fc32b44278112063c566838d16722e142138b21085e2d3ca8f904f0c26542a217c8111c89109e044818f071a2e140fe8acd005604842ef85f7048617cc8318b93209e24e44e8895f03a210bc194835d1abe2d3a090c12123be426c8ed4121831e0e3426f80910056048421783310652032c03d9521084e01dc0d983050602072c2c687f1029a46da217c02b0242426c048802b071a063c26f832d06ba214c2174121941e048419841fd8112063c56684df071a024405a80bf164200ac8ed8331065a0d745a7885303fa0484217cead00ee06cc18283010396090ca1887f10b1a1b9428d84c300c61d24556814d2c4211040c8883a83fb0fec044818f15d6137c1c68ead173e02441ee941f075e10c42178bbf03fa2edc73b82fd176107f6854943103fa01da429c089031e0d745a783fb15d6137c1c68ead173e02448ad82c7084e0f743f7843101622efc3258243286211f45db8e771761192e1ee8852884f3ab48ad8427061e02c4325806310a70a5cbc8464b80c217dc23e8276884f0c0c8318d9b0bee1634746919a871b063c048808924f61aec35e86b715d62edc1c68acd188201dc0e78b8516ea109c18d830d25760c3c9678333169e0e241d98b3905c600ac8808255052a42142c684770c9602d4198871787f63e6c229464b81122ce41d98b4f03462d8c0188bb70152192c074921902f62e4c38b8943128e252c46a8c6f125221541ce8d430cb6))) (q (q (ReplayFast.packedGroup 6 0x5afa18dc1ab0202599a0d5c089170a02445d480a9177e1d640d581d791f22dd20d5c089020249ec0d58829169e18ac0488ba9177e04645cf8b85143202a426f8b630d5a2b3418d870716ea1d6430990331392272c4e68d5303ae26a218dc5f3282a120c75f41d788e614ac6e687590f56513c3d482e109f2157c49d893d123a21ac43084a3021a05ec20680bd10f906ae3cc883b0232040493d83e71816040493d83e7011202445d48bbf173e1d645c28b930c061fdc4e48d53135211cc2958cbf1396271c4bf811903561fc4383944f00f21ccc5d88ddd207d06ae2fb807882330224080927b035620345db8b75173e2e140488ba909be04640eb8b63088a54144bc88a722ca0d3208cc08906362d3c575810124f606ac4068bb705c609245ba807703462e7c5c280911752286405484df20c6505440787071726413c23f81190f5630b44cb899d159a29346ca8355030e1e9c1228fa50e2111fe124941520c61d3c3a88bb10e0a2fa48ad8f8683af0224080927b035620345db80911752137c0eb84458e9e1d445d887330df9075e241808906362d3c575810124f606ac4068bb705c6024436f8ba90152075c38385190f56265c6a98671091a134c2df969083af0224575810124f606ac4068bb704920c6c5a7811909060b8c03b8091175202a426f87f1101e147c1d98b930a9e15943d88997133e354c42a86731e26078456683610b2d06ae044831b169e040493d824916ea2bac5c28091175202a426f8bbf0356418c0eb8bb705c61d642218a6d11f21c1c2a78a5b16c5075e044831b169e2efc080927b03560f7459c840320c602445d484df104a29bc91e41ab81122efc18d8b4f020249ec1248b7500ee068c5758b9f170a02445d480a90fe21c1c3b78443176e20943938b931762075c27284e30355110e3ac8e5a8637040493d808916ea01dc0d18aeb173e2e140488ba9143202a441383e724f220a45db8acd149a413c4088bbf0eb225d426d8dd303d602f405c8a788493111403b41d7985a41bc590833303da2bba0d5c763207d0486080927b104a02245df80911752137ca0a88fd14de2ce4201923c82330b8c0448b2102022e7c0488ba9015235746048d530ca6265caef4101811202440d58101164204640908b63175202a403b8b75093209245758d31159a46ac05f8e1120da251c0f08977220231dc3a7831b0162161438081d720e6110c5db431b96422ea424c8d31159a38444a588f1039e0c34187932106665aac1d0843f04d64eec30f880884932ea45ba849900ee073c59096291e422b344bd80af0b760acc478830f06360dcc84c96aa824302245d480a9090e16dc9108b7515ae16343808aeb0d9a02bc05881ed159a41cc1a180bf1ae65c5208cd82301120404590809117520484243848916c60924057830d25764b3c1998b4f167204645ba4249824202242438b63091211dc5c9810116423ab40488ba901522b347438b75017e1264b14900315d615745db86cf01122e4c5de8799198a4aec5ee412181123ab45de8ec9020206ac5c2809101122e4c5908ba9015245ec3808b75209e048405780b1159a1d1c8399727176e3acc5d889470daa1d444bb93fc824302248278b750e0202a42c6830f0b420ecc0908b630b96516469881ed15d504862d0870716ea2ef42df87e7241e2b32080c0891d5a2ef40488ba902022e4c764982325b62b340908701209e29343838249061a0c3c1ae89be84931c043838a4d0112413c5ba8acd172602a4058857f0e8e41cc5db8bb10ea228946e98b63091a070401d84d50a9e4b02090d2db159a2ef47648b93170a2ea4243848916c63a1c9428b4f030e35245ba4101b04606ac0448091175202a496d8121090e07042db8aeb00762b5c2c680770e021b34058870720e62edc5d8875104924a0c5a78f03132e26546a9897f0ce61bcc0f08100849316dc18190e314b2146474f84af1c7a4f6c03e91dc82434b6c26f8ead01120484a37835f2692158c05883b304922ec49fc904709124f2a124c089176e2ef43858089176e2d8c5668bbd170a02445d48b75144a23ec2e6966b12e50486044809115d6048433386650f761b8a090c08916c64b6c566803109be3ab45c28091175202a423b8489250a2d3c2c28b7523560c3c9678499024212ec1d98b391762249449188d5183e224463b8cbd0e9e174ca14870483573ab42c09823049206aa178c07f0efa0bc2238c06122a9110e47d8bb08493092480041aba5ca17ec28e8666817700c40f683430152346c11980bb016e23144618c1f17da3c846ae82830dde06ac249412181122ef45c28091175202a424c85ab208225945db881924ed046624c83fd087e4cd45668d3115d502460448121170a01dc090808916ea068c2218bb109c61394048811925921adc5db86bd15d61aec5b19241015211c44148b932516157423f8b212a022edc3618a6d09b60b64670447f81120484048811925921adc5db86bb16c649042388829172615749458b750346110c5d884e309ca1af457580a9005620445df86c314da136c16c80b5207e0d9c19644718122048408c924101124b245ba81a308862ec435b8bb70d7a2bac35d8b6301522d3c23f802b08e2203c5c9928b209e12944cb89d11272165405a848d2d4a5d1a238c0890242024408c92c90d6e2edc35e8aeb169e) (ReplayFast.packedGroup 6 0x2e4c0c283c518da116c5b1834901c62baa01ac75109c2138c0448b4f0be62e4c1218279143202a44318cfb189e3b7c42e8b6301c62bac7fe81eb046a08bc01a82fb1e25075e0069241101a04020d5c3ff1dbd05460c2817f19f50466044800d24824b242fc8c6b0486137c985807681ab022408c8b39170a035408a81130ba2174c08087f3001a2c1c920809117522864054815117621394271812104ba0ef44068bb72e2a1d443879779151e2f8c4c3899311625b543d583970556107208cc089001a4b240a88bb101222ea40809241101a2edc0548b7511f62d8c24381192e2a07843a8881124422bac6ae8b211b2210c41c585bf024b4d6c2c64119801a490404492c90fd21fb40488ba9020220345db80a902a22ec43a88b7511f62d8c24380e30cce2bac4ea8d5d20922c8206ac1010112003458392c924822e140488ba909be2ce44078811169e04642ef87e9024a2ec42c080d4824b0224092411981120404006924110222d3c4078b39160e2e140488ba9023205445d88125824a413c2eb41518112003496492410e5a075a08cc089001a2c1c59c8101248220445a783b5101a2edc4078b9325922e140488ba9143202a42f281ab0fe23e643838c6b17621d4408c8089169e2c1c96480a9090e054403b80ad07222b34b26838f15d506ae0448b8502020034920880f172620345db881116722c1c964809117521fac0eb8bb103560fc40f782a116c507be044800d01222ea40809241101a2edc3f581d7176223ec5ba41d781120034964924101222ea405484df11ba1bf45b1874f18ee2dd20d5c1470bca02245a78a19015235bc0d58b63090e48840a8858d16ea2bac38785bf24262b3443c8ede835712645ba411996c634544ca88d5023209841ce415181122d3c05484872442163457585bf1ffa0e3c566412592aa22c44a884e309ca022450c80a9076a4acc1ce83fb08020ff41ff826104ba1bbc5908edf008219cc050887303c202d4198412189c213940548113186e043c76f876703e104663a884e109ca23544bf97790de630dc12f839908023b7a080c089177e2e140488ba90152137c0808b630242022400692c924822e140488ba901521cb408c4101811204045758bbf001a4b249208b8501222ea450c80a909be121c7068bb109ca138c2708763024a07bc3f8870718d61cdc5ba8123176e184c9948443003e404c5a7806b03ce20a481f85bf2fe10496044800d25924904abc808901520244006924125922c1c5df8ba909be04042438e0d17621d8c5758bb7062217dc16a8569209e20ec80981e103da380c590410181122efc0068b07259249045c28091015204040a892210249054650c870718d61cb439b812307c20fac5d892f1176e2ce45a784e309c253bc0898c4f0ba6391a092c08916c62efc5c28091175202a426f812183ae1d3c3b182588203022400692c924822e140488ba902022d8c09085df0bf2090c2f981d3024a1b3c60b4125815202245df8b930c06352c5db883b0eb2157480684470fee46fc4e489c71396354c46b8dcd0ce6175c6368151024a0aac0c44121811204045b18bbf001a4b249208b8501222ea405487f11f32046639b92f103ad0406044800d24424b22071c6d50551003604484df020249ec08c800d176e20344138bbf169e038c537906318162b3464b8b7481c70224080927b001a2edc4068827169e038c3f687eb0241038e08c8c0b015202245c2810124f600345db880d177e20945c9860301222ea45b18d4b104e2d3c08c8acd1d0e06ac59080e3263906ae1af81d10616090c0588141994a1fc2071cd5311d602245a78187177e180c50c80a916424eec6d0833f050627344e790c51b2a215454b8fa5048a115422c828510c10036080927b04920224080927b035600344088b4f06362e4c0718acd030e04645c284df0fe2505447e83b302822d8c241851f16ea413c52689410a9e15941af82270c7e0cac4af80b513a224e20a0c00d020249ec3f8808901c62b340d58811169e0c6c5c9879902322e140488ba9015212c42d886dd007a11144af89611aa637340a0867318da0784169824d060209420a0c08901222ea400684df0e9e1d4412c40e382020034044831b172604645cf8091175202a426f8b75209e1ab45b1928b0aba126477e8cf5113100de05782430fda0502006c1ab020249ec408870701120c6c5c9811902022e7c5c28091175202a45a7800d16ea413c3568b632516157424c9165128e27448978dcd12be12f468c8d1319e218fa006c089169e124c18d811902022e7c93d8b85012212c40448acd169e2e4c10d8b75209e293451c8b21001a0f4c03b400d81122ea405487a70e0e086c04d80b117d2038c01b8859001a09144af896113a2513c313886a801b00dc42c808917522ec43a884e10f3202a400681f72daa251c4cb89950c4e354c4bf886b2e2a0ac460840e381122ea45d8875109c2139459080a90f4e061c3cc821b1432128c12281f7111e251c0718627016a313c62a87ab03c2265c6a9971483ef02245d48bb10ea21e6450c80a91b9a25dc4c1944f2daa5c54608885f035222ec0fb44a381122ea45d887510f322864054895f12ba25844468d5312fe513c0719715182206a461e449381122b3418d8b93170a02445d48b631d0e11144af89d108ff45945ba44458aba)) (q (ReplayFast.packedGroup 6 0xa0e006882100d602441419378808f02a44e489c71aa623543398671072e0e642958473056206a408a8113152e2364421804709d10a0e03595eb001a202c17c828329722cf460e91a72c890a0e006880b05f21d643fc89cf10aa272c6e6882300d602a4639965505421f2c14142a1aa4a2bd2142d31708810a0e27f800d01aa208c373806b103e02a45048aff168e2b141a5880b10420be4a5395eb0ff227244e78d5310aa19c47e891152011099e433898b0e410356006880b01a909665ab85ff16b109464cc8d14843b1c245a341f1974e2c7c5748bff28f1075ebc183be81ab0034410800d05f2207c16e806b012202a40448ecb01aa208c9d689c912da23ac6a981d7002a58ec0b39783293619c4339852b08e607c45c8961316e62d34436947b15d2061c7f685a706c60d5410e822113b507c60b382f903e22e045a58ac915ce0b8c7f68b8e83e307840b382f903e24a6c7ae8ec72a461c2473b8013297e42245498ad483e352740f7d09b2085075e006881f01224eb44e78855139637344e489d100d6208c2de82dd0fbe02a466d93a92c9252e4af581d701a2530463996552d9a52dc3848a091f1e2e645a3929b248a4aa451a81eb084e0d240f081f083af01acaf5800d2c924ea43ef881f19b60b7404880a91986469c63996552d9a52dc3848a0917322d1c9228ac52d4207ac8d683c5081a3b7a06ac00d1046003476582f9103e0b74035809101524eb44e48d5324fa4ad408c87cb03ee4b8400a816701aa0406384968081ab02a476593ad1392354c93e81191396373479d89c712fe235c46a89d112da273469f940700261eac68a87a909ca138c7d796d50de6217c627892f16aa098441f81130c622a8c7bc887080d7003440f80910152137c75680d505f220847658101104607bc16e81d7275a27244e588eb1aa6373403587070fd2048494692b5023234fca0381f709ca138c68a924716aa27e45ae8adb190a5d3c5884121890e287c36890670b1a4884440406b801a035417c8101103e024426f88211d9607bc9d689cf10aa272c6e689c91aa6231c41181d71d5a1fc42ef85f7048609e403587dd2cfe048407197c31bd600ea090c00d05f2024476593ad139a36544e58dcd138e235c4e48d5311d61e3416e86230152137c94692b5023215e40fb825116aa2d5c4fc8b5d16be50846b795550bae3214246810902422c442a68167285e41e2128c55d1ab646fc5b78b7113fa1db40a841f7ac262d842d8925080d7003416e82f9012202a436886d30fb24a3408c806b15d22dcc5b08a53174d01ae04892b5001a0b7405496e30ce634840f081ed06920b8c42881eb00d61ec40f8c32907f633b20f7c72d1f321c0c121826700ed040606a84df001a208440f81010fae208c0eb872d02b1075e00685bd0b82168476582f9012202a404482dd24a24eb44e489cb139a27446a98dcd1b2a4ad408c8f1f12261144acf84e509c613844f98d672daa18dc55e81ab8c4e3b62080c3b301aa137c00688211d960be475687eb02021b4c0d588231c1a1bf438187d909121d3c12a87f7230a01dc4e3816711aa4ffc7ae83968357003408080d510423b2c756809101521fb440f86d110424a3416e86d307660be441187d9275a27244e589cf1aa6373442a92b5023206ac00496e30ce634840f081ed06920b8c0358dc108a506ae40f8dfd230a0f84244856a820300343f583b301aa137c4108ecb05f23ab440f80910152208c0ac82dd19824eb494681011392273cba78f0f1aa6215495a81190c6a37f208cd34516d50406006882301aa0be440f88211d9602449f589cb1b9a27246a988eb0fba0ccc75680a90202046473f4159a63e1c0ca7e8ec10569046604889c913a23adc6a9800d05ba4ad408c8f251635046608c8b1316222c542a48ab6823302a44e48d530ce214ac4e58dcd11d6022420490bb28e63f8ca25863702a104064118821103e571c0048a2105ba4af49e896252dc631dc9b940d590160032035d625163d00d60548c770932168c4b98dd311aa2a2c1cb855d0dda58aa006c0910112137c5d48b85001a4904964810101aa25e4453803517621cb446e880f16c611fc5c94035811200349208101069a02240488ba9001a490408080d510222d3c5c28979114e00d40f88b62806b02240069241259202445d48101101a2edc06a8d53132e00d43838f0324422baa01ac62b0112003492080352592413c5ba848701aa25ec47889791b2a25cc46a8101160e2e1426f87f1076601ac2e885e50232053c86e817f1642056459c8401257105663f8862b230a563c218854f0aca18fc00386250b422934a3682cd0249046601a800d24821fc41d9808901222ea4080880d176e1d4405480d51aa6265cb6a8b8509c2138c4b988d51432137c76f8c4f20aa1ec4376854f073a563c59c406b806a003492087f1076602240488ba9259204044068bb70ea202a406a8d53132e5b54315904f090e25e46ca897311ae2e1450c84df0bae01ac59c958f0a9e1ec431e82db030a05fc76f406b8226043c0d58a9a806b03546a9899712f621544668979114e25cc46b81010112003458392c924822e140488ba9143202a42ef82430be609e45c98811169e04645d881d7176e1d440f88b6301c62bac7fe82e30f6207bc01a806b0c0a33b40ac85d683e3022423f41ef8be6) (ReplayFast.packedGroup 6 0xc06a93c705c60034223821b062600d404882551312059c060938d05f22054b2b40d5801a000c01a8313189a024405484df00161bf4b4687030e9e03545678bab17722d940f68d5d006229fa06ac255088e086c189898902ce07c417180c1877643da01ac003001a024405485c100aa571c035803506de0e0406a80c0820b2c045818aa92b164d2a06ac81510560352060c00d006a0dbc00185c10152024402a95c700d60f3406897df018204840a287c9160228f457b8af91daa04120a2cb65301e2eac5bb8b23020b168c081c1ed28b10306001800d01520244060803481ab3d6c17c40c188e216041c0836f00aa01ac2e095c701a21f64330800b2b76204c17c8ecb1496570201ac00d0b8202a4048800300aa571c50f803f018200d42c19217020605140b18649033d00d60548091001a000c02a80d500ee137c2c2815f00060034054809100aa01ac47f80353016205417c8a1f0d96030400485c12b8e0f3416e81050e0e042c3e48b652c5a2eaa085caf51cb62be2082c00d01520244001805511fe1b2c16e80d50b0a01ac01a980b102a0be450f85c100ee02b406080092b8e00fc1e684df0cce27549e981cd00c6147c2a7864d020a31d41d78167219200143e48a6d05c62bd201ac0a90122003400180550b82035403b80ad018223fc36580092b8e287c01f806b079a137cbef8839301616140bc83f900c6057c16e810b0e0e147c2bb8ea50a7e01f4404819f023a0fec6a88c8d02ce064c5848b6516a22ecc5d58b77076a00d20bcc1cd0cce1c1c7a0810b85ba491c9f3899681ab02a4048800d000601542e080c111fe1b2c00495c7143e00fc03583cd09be485c081858d02c612b403b84890cb21974067980b01aa042c031819702725f7c41c8579191a059c0bc83290f2e3f9416e819316ca2d44be38bab27ca52ca0c9c7c90bc636647158af482f3089c40288070a99042e081816300ba4c2c84188150c9a190c3c6854d000e4bbc7d040d582c60fcc0a183f9023a4eac19393c0818300342e080a90122000c02a80c10216485c23480d4821702a4048800d0006015426f8817105e23fc3658a1f00d602b403b810b00c61224929815f80161c0c87a931f28a9042e0548091001a000c02a8077102e01ac41788ff0d96287c0e685851e82494a06ac5c12b8e287c01f88ff242e040c2c68193032a118c23580770912196432e80cf00c6290415240c18b8220bcae38a1f007e01ac2c1858108e2485c08181450326118c2fd80cf0a3a0ca4a26866680d70dec1594055a4ea02bc026927506f601549e3882b105a390cc184055a4ea0dec47f85c1015e1e64370906f061a28c40da829f035a011c2c694a52002290c02a82dd102e42146c895770f8e2e645a38b192552302457140558f3249d417c925b1072380c1e895c10f8e4e1a023c37b11fe120c26797ec80070034410806b001a011c15495eb1016003440f8047001201ac06a882301220aa4b95831b18e60b8c37380a905f201540018a0915fe2e64a5383490ff227244e589cf1aa6373442a86730f6234dc0f5911519d9000e05487cb13d22c047b3876f0ff227244e589cf1aa637343388feb1e7634dc295847309d21c6c49994b91daa000c027884b018205e4085815e86370244006806b008e0aa440f80090b825304a5c96451016208417c95eb00aa4adc60e83118f962e62154d783104202bc1df804d97ae01da023c00d01aa208c035881f0fbe024426f8821008e2e4466d8b4d174e00540b3880b05f2100c026874f06220aa447589c9252d0aa68da82a88623207cb1d8b73183a2d82154c1ef28f5013600680d50fbe207c035804719b6202c17c801502ce02445d38823169a584c50a882117221b9c05480891b6a27244e389cd139e354c46b8d950ce619c40f0852b08e60a0c57481f103d6308443680b524b2061c4fb804c8507207cb1d9380809b2a5c46c84ed09d23ebc02684fd1885011e006882100d6024402382830552225c02ac06b001a0354411972b07f61b9c40f809101521fcc206840b08125accb24860306222e64a5387f71392354c33981e106521f643ed836d00a90c4605487cb16023d9c3fb89c91396354c6e686711e7614ac2398de509d10bee0b392fb08065ca2154c3fb104600540b3880b05f23a6c9a792fb0eb2410c0f08cbf12ee272c150cecb0fed0a0e41195eb168a00540b3880b08060be2023c00d1042208c04880a90506005440582f905421d643fc89c911d6354c33981e1008e2dac8ab81ef83de3082023c00d0506202c17c809110460a843ac80a90ff227246a9867303c227440238b4316822aec2d3972709b64f3458740478122003403580d50506202c17c882305421d643fc89c90152354c33884730a56272c6e689c711ae00540b388210dce3b2c1548ac1158a27840238faf1e760edc2e442a9801a208406a82831016024403582f910460a843ac87f9139202a46a98ecb0ce607844e68d9513a200540b386e7055258ec17d8c1d0b4e0aac5ab958509b50bee5aa82d58b621142155c5a720b10aa63ac87f9139e21548d68187015227246a9867108e614ac4e68d951396373457189e515be2b7479d80470b4e60f41db8ed909b50a8600a816710422d245c682a11a4a2dfa150cac7171a207c4e689cf1b2a21548d68ae52c762dbc92e85a71225)))) (q (q (q (ReplayFast.packedGroup 6 0x4f1424c81bb105e33ca0bcc36d2d5e05e20c9c00d0d9620ac03b8145006a000c04880a9037e064c1b194dc837f204c00641a7959e2eac5b28bb316ee4f945c385ab12ca0be440a81a71026096a0ddc7c915ee2c0c57c8b0120822bd20d3cacf17562d945bb980f2181064ebef82f9034e1f245678bab16ca2ddc957925f218105e6ba785b92fbe05e492981930f92069e57b8ed52e85064eba785b9175627bc5b24179ae9e16e4bef85a11026205cc0582dd02f22eac5b28b77301e3bf20bcc7c90bc6323c57a416f97562d945bb980f28b1051602180350006003404885bd028a2c8c8d3803b02de1b44044416f80ee00340218003028a2c8c93a803503de000c0068043028a2c8c2de9275199a1b5c9e383631742469c5768091175600d456780a909be07840d681b11a2e0c340df83b3028e2e1ca97897505f2205440b8a7d16a20d54171954f0e9e096c609945e828b00342de8043006a000c04880a909be1f1c0a29275292e2c64562963b199a40ec36b93c72a5e01dc5be816f184231c40d681b107f6345c0df83b308ba2d1c95483550886114c17c8907102a26dc53087e682df0244006803509be000c021814524ea1f1c58c963b00ee16f466686d7278e00ec1b194970152032c03e816f095e0ca40f081ad03620c940df858509aa153c0bc87030a32438a0bcc1bb1af619ca0a2c7c90b7a280c0af86d115e2037e8d98089890e419a021c0030086037c93a83cd2442000c04480df278a49d401a800d012202a426f81790f922c0455a8af715f21264708894712ee0514944417980062d940488bab006a2b3c06f92750112003405484df16ee4f94708894712ee4b7c0a2cc4518ed037e00680df028a057e3688ad6828b037c0068089000605140218313006a024401e95ab15662b947638ad915b62ba456e9725087e257c20482f9102a2b7c7be8ae081bf00340448003028a010c01a8091278e525c81d963b02be1f1c5628b5b168e0cfc18980df2a5e205421f840905f1057e0068003008640ecb1d8091292e05141898035159e2d445b2833f02be2054949843f2a5d057e001803501120c4c0de41458112010c189803500060034048882f028a4f1ca4b903b2c76057c9db88170019057ea4b93c7105e1f1c5628b8b16b616c4a97849914ba27444af8ee114c23cb20a2c00d06ea20bc0448043062600d40488a1f007a56ac5708ae915b62b9456e94710183205c17c4089801a20b40218313006a000c006809110560224bef891901771f2457a8ab515f23b54656408981121b2c4158ad7007a249c5598aed15ca2b6456e8ae115b6061c2d3899081130c4ca97882b10260be47a887c71541010e1898035001a024410d8043011220b47638b49105607b40f28b448113010c01a8003001a02440548089159e2d445d5834303da2ddc05f831d11da25dc6ae881729510226044804304360c4c01a800d01221f1c05d8b4700165a34b1740bb8f9200d4001800d012202ec5d38ac7292e2c045b79243105e2d745c68b7f2e4e178cbc440bb8112000c00680910152137c417881705f202ec00586fd0e9e3b2c5f040bb8f8e530ca9794a7280a55f2044c00d0086086c1898091015202245a6882f1722205c9e482f8811302a400682dd018235744bd88f103da00d4001808901761f1c5628343063a02fca9740898152003416e80c11aba25ec47881ed006a000c04480bb959e0d0c18e80bf16ed0226054800d05ba03046ae8d53132e010c01a821b007602440448abb159220bcbe18ea6811302a416e8d5d1aa6265c7ec897b11e207b41a18bf9063a056c05d8b4b0e164d2c3d482d90a4621ac459893b011102ee0f680a905ba35744bd88f106860c7405f80bb0e162dc205dc0a905ba35744bd88f106862fe40f6831d02b6354c4cb8fd90f521eac29182d910d622cc49d8089105e5f0ca0340898a4613e40f680a91aba25ec4788343063a02fc04486370f9219444b9897f0de6035405d855f0c565f0c5aa40d5834e070a060c00d05ba010c01a821b0076000c04880a917562d245d28ba7158e525c3e3870b105e5f0c5c68b5d0aba00c42d88d15132e377c4e884bd097e196c2398481122e24741fa8f2b2e4e42f2021c035043600ec001800d012202a406080d505ba05140218bab174a2e9c563870b1a6e264c4ce8c491b2a057c61482f882bf2e9c40a8b7f2f862e34a8c8b5c808702a404880030182035400682dd028a00d41898c4d043600ec0f68d5d12f225ec45388f117f2321c203840505f22054be18eb71aba354c4cb897b119a07b41898c4d05c6350c69b8c090f6213fc14585230086057cbe38b6482bf354c4cb897b10aa4d2c8288ac8828b4f1ca4b929d2aca357206ac00d012200d4189882b0182313440982f9081203546438c9911d63d8c4e4859129262dba06ac31303da437c563902d16dd030610d800d0122137c06080d500161b2c77d87031e0e275206ac0c1006a0c4c626821b0006003404880a909be49d4a4b80d511d223b446a89771aba1d3c37e872b0e52399c058881305f2102493a814502ce057c1d9839704aa1c120afc30f22b61c120a2cc1321323d6206ac1ed190e2112060c0350006003404884df01aa4f1c06094970e060c4c62681ed2bda0be440a8707028a2e84a8d874f0e09051622387c714c22b146b6952e8183) (ReplayFast.packedGroup 6 0x222210cc1d50da60de41278253057e423c4a98d1704310b4636980d3170e592c56082d106da5d3c23785b915f62da45bd83c7129e3c02168c2d12c9600f40698b870f922bec04c95aa85a3057c57d97e901a7111c4108b7b01a60054bcf8b690b2227246a982d10da60de40ea83bf1cda311a1dfc6d303aa53f45c08b690f9a21b45ab88fb01322dfa168c44701a60054bcf882116f62da42c889cf10aa1f344368adf235a2b04a6783be81a7207c1688b7f0d7210743a782dd1cd61cb4069441d85a22dfc3f988211d962da457d8b7b083a109cae385a11522111c58a95ad066a3d7ca2289c9091a23ac64191ee884f1ae44108b7b158240b47108b14883b0b445bf87f310423b2c5bd881f0f9a21b456f87f7139637348778b572f864b8c01d42d190422da457d8b7b103e1f34436875905a22b7c17197c10d3658cc58a8b5700a642b2168c7cd10da1d645b487f310423b2c1688b152e9e35846f884079aa6545a168c7cd10da1d6433587f310423b2c5b48b7b205a3d7c56089c92b8e53244e885a12009074e2ae8159ac6a44b203fc07f00f6189208fc11f10523ab40ac411f8e5a047c61994151f3212244b183e7303a20ea08fc1591046047c0e980770056380cc008f98823f2efc5c98b850c06047a0acc72d05a2101c35c981d2ef60562168c41d0be63e6441288210e5a3714510868d087e199c244918505a21f14bf18b0b15ee2bec57c8af30c2616a42138fc8887f1a342f9882510421cb44ea86ff0e9e10fc3e282d1970a2edc1688bbe887f2c1c5858af715f62be46e79033084f312c938441d8d7a2eb4a7e4407a48220ec7dd8621035e01da0e9c7c50f9a49043968dc515ee2bc44138829160a2bf435785af080e272464892990d7a53f433081d30912090c62b8f98880f1f143e6924110522bf4585872d080e2bcc91a824315f65db43018d62880f20a457e841118be2bea1fcc7c51eca2c2c5818afb0006371438386f115f2260c4e5903287eb01fc3c5919687d75c7433142d19f320ecc396882916ea184c08f8ba926522724472817516c6121c2db898f1f2e16347568aeb036a026c5838ffd05fd05d63ac9832823f0fd456687f300ee2dd408f827102ea4904583872d30023f948c48f9907f254f424481b503920ecc1eb85bb13922bac7fe858d11ca026c17f41758cda02bc811956f164247245a781e106664f6208fc0771672047c920866d015e34c40e78b2123922bac7a1830f1d220dcc5db83b3139e4d0c5a7411f8e5a3ab46e2811f108e288208fc07730023e647568b070e5a37143f98b390d6e1af45db8aeb1ffe2d3c41483eb18ae11a422e84672516188c08f84890cce38340d784ef19960b443a78175016a41da1fac7f301a20fd45de872d1b8a3ab403b980123563e642038e45041a33e484f8e030d7a0e2a203c07730023e643968dc516c64624ad1953d07ae06d40e486b713922d3c5758bb7118e447a1fcc72d246a3e644b1918487eb03449168c4100ee073c1fa820d036655bc84f825516720d745a7840307764d821facb2101a21fcc0018b751c8a34e46d780bf12862d3c79c88d707f617740848be687e751842448078877b235c4a143919f5e3f34122438f893225921a6c6cd15ad0c6e12f825d1dbd0aae94e93c72a7655dc3e392a0854b1f1c5308b4716fa061c6a44285958217fc56141e583ca2e9a02dc05b18ed07965c68b7f174a178c2ff81bb8e1627120b7cb11157a2d545ac9637167d054e5d58b8d158e2b949538b48828b23acbd040a9817e23ac4e88a85167e5eec5a14091950a355c6da4043855641642d18abc806b48fc567400d98e657acb22972b2bee336a001c0a9012200340018035008605140a9953b03ca0a140b78b65159e2e542d89275292e54bc40982f924be06ea0b7c003028a07945b28035159e0a145ca85b102a649d4021953b0122525c05493c7054a2e1ca97816f22ca07844e8850912be3df2152d3c7276e525a142c00303ca0514048800d01522054415966905f107960018153008654ec0068091292e051401a80a90f8e2d6c0f282851716205417c94a72a5e23e45be4285a78e1f1c5ad94970c562df4530952f03e3573c84e41e58f8e2b1493a949710260be44158b8b0b6254bc0e6c60903773074a8e945882f34b747244153808605e40488035028a00f4006800316461f2457895ab15aa2c4458d8ab701522c5458984990b56054c58e896505f2204c40a8b1f2e7e2c5a0a9c145008605e45888035156e000c59187c915e2003458985ab01222c6c24c803d2b562b5405484df00161bf4380874f08ee054a0bcc0350006003404884df00ee05e400590f526161bf498f870329a606c477d8667091216142c080630326427c1b483f3034e0cc450787830195069e1428785044d064e1b191c882f3003403b8145006a000c04880a9034e05e40c982dd03760d8c0e791c9061202c42c28667238a1c1c8718519039a079440b8e0308ba0be476581e118e23d2c9d993ad249a5e9406590131c8e272c4e6814f141a2d745c682df1b9a36547da8aaa83cb0d8c1fb88391b2210c40d881be839b003405882dd012205142568035000602a426f8815105e0be43c683f71e9641340f081b1037e0fec9f093e90a9a272c2fe8dcd249a34dcacd41bfabae31c20ddc2dd0f920f3457b8af91602)) (q (ReplayFast.packedGroup 6 0x9cc06682c10bfe354c40985a52d1a0462139c6b90efe4824b568ef11b1a39ac73786fd13ba1c148d88273238208422d2c56b09a21a3434d8bd5294613622cbc06b0509112627685cb1d96204c2b584f90aca17243bf8c230dce3b4c3a782c116d6180430287df2e7613bc3288d53118e29dc26882e305ee165c1e484fd08925d2c0f68e3f080a08bc0e188b5152d165e171859713ae16922e5c5651d9617243c38785000e204c2b584f90dce3b4c40287df2e762dac27788eb09a229dc3e48f9113725d2cb4384fd157e165c78945c99d96204c2b58a7709f213443ef973b0bfa20241fd87c913722dac2778597235a16960358abe8b2f24346ca858582be01ac7fa8b548af7133c2c645659d96204c2b5856509dd15ae5458b908acb0b042b285e30b9a1f7c53b8ecb102613e426882dd097e1c2cbef86f102be25fc5ea89951a6d159625f870b14ee13e426882e31d96204c16e80030f921bc44dc898312fe057c03589bd132a1f9c9a584fd17de2f52291c4870b7a034a27cc4f90f8e148c770452b827a31d2291c6d30f92119c4dc846f2c7913f61d983bb04ea059c2188c8d28fa31c227cc4ed013213be3e38ee081eb1b1c409836d239a081cbe7879b2ca200f407a8cb9100a0cba274c4e919b913b63e489b889d3508c6ba40bb8fbe02ecbef44d9971a12bc5b744d195c212bc56e44c38006500225fcb8f16e212be2ff82c089172e345c88ae112e24af222fd2471a2a2b6a094c823105212bc22f87e90e5a2fa439981290162122c815445f895e0f9c12487f081b32d64b448b8c80f320444148823104e01e491a824304d2398c06c845f0126334a03cc72d17d21ccc75e80b100f2117c3f7915b21f912be4088823104e48ec9368829104612bc5838afd15ee2c0457c8ed52f4d12be2578823097e130c3e28b628987208c3e28b75003a2e1225fc8230f8a2ea2257c82910464a2a1bec0ad06f9129639694fd0cc2122462b8fe51f320a4c12144a38f8641fa249cf672065120604d943e88c317dc121918522f257f220ec7cd08c210721bec37d1ce511fe2f385e910c111863e68a4d015e16845e591930b4a11fc230858c88ff09243e092d288c3121c21fc7c3171510763e28a4885831184053c0a716fa5d7420e80a716fa1f34160886d2eb90b060538b7d05825d721dfd36b21a90b06411862b16860b0421f83be88e7005450980770e6a0834235c271229510fe0538b7d002a47da160c2c115be0d541a48ac103ae2bea1dfc2f92f3e059c1df8b1505822b7c5a182e3014e3e145be8a01087e2dfc3ac876f1b6a272c4e78dcd10aa577c3d8871b19d910fe17c862b014e59249b58ac11d9610fa1dfcb4305f20b0456f80a706260cf41df9649002a2cb40b38ac1192a2da2234c86b1d0a379a231cd711dfe33ba21fcb4305822b7c0b3979f24aa3f22160c0a716fa10fc1608ac108ce1b645c181dd16fe0e0c23180a716fa118417c976516d111860538b7d10165d72220c55d0b46126431f912f097a05fc019885d10dd0b06068846b15f60de4b1d803d088211a4bb386c723be118467282c12ca111a60538b7d16fe2da4bae87cd10da202c23982f888832c542358afb08d22da42208b87002a202c411816705f238dc5a1447388d2029c5be976516ae118c8d3837f162a40b45a1446b814e2102234c0a7087e2df2233c38311fd118e3e68b571be238ba220c0a70bd910fe5bd88212eb910764108b7a83273bb46be8412814f029c5a1882f16f620b44118817176a064c35c94da8327064c3ed84cd014e2d0c411980a8327029c5a188230fba0dd4c0540d3ab96198426e80d319c61d2a069c66109ba13643978fc2814f034c57d80a702be2d5a053c0d315f6535c05382f910262e0c20e8b7f102a2dec0698afb00d62b042d8818715be00c41aa843f162a2da4747892d112601dc075809b032510feb148b68883b029c17c881516f6034c57d806b158216c4258803d10262e0c2ae84470d72423c56f803106aa252449a888f100a486405a8c712e810b46369808b1a8d0afe03b95a304e2002c37c82fd0efe5282069c0a705f2202cbf440a7814e034c5c3806b2e15029e1688adf01a62e1c5008ac106aa029c4158b8305c60afc5bf869b0eb21074c0f87f90fee10fc63788c71216265c82895df0f623f6438e8861115510fe56082d115be111c01d80a7057e109c5ab803110562e0c5bf875901a610743fc83fb06aa0efc34d8b871a860784821970a884f1b442de8088883b111c06982d115be2b041aa80a710562e0c15f83bf16fe1d6434d82e3170e28044e489cb139e231c6a98dcd10aa3facaef8fd920a21c7443388b90f9220ac5c1865115f6070c1b1911f2a622d5a1dfcb152b5a52f215fc6b9014e0b4422385b918c20efc78382bf07090efe05385b918c21ae41688adf10562e0c1718ac106aa034c5c38447057e2c54ad683850c8a197c5ab86650d6612241df9815016201dc77992cf23625d040f0874f26990efe5c18b8105ba33f486b42bf814e16e463080d3170e0d8cb8540a781a62e1c3f984471072029ca11970a814f034c56080a73015094e4ea8cae849f033467f40a7888e034c3f988390d962dec0c382d115be0d545c3824f162a029c5b4424f96fe2b7c3f987cd06c63334a6e90f90b4237c45b48ecb016a00c424c80e910ae) (ReplayFast.packedGroup 6 0x1ae403480a717822ee43598ca3159e5c9c05f894709b624a43a7905d23e911c61e58b230d7201a40538bc116ee4ed441785a1172a328c3d78acf16125c9c19c80bf1296136c478874f1d320c72224c95f12b627446248e592efe40ca1e5c08107931ae467c4345905a0c7e9db8bb88107020403486cb0d725fe45dc40818106020436880690b7a44ac51684872442022c5da969f0cca2bb4322900113aa0e142c683451831020e04086d100d2020c1b691b306c62bb42de912b090e2ed4b4f8665090a40044ea92ff068a1632041ca2d010301a40458081010654c40dfd1b3084d020e2de806901021b4406f88bc81032eac0348bc116460204a9f94cf2af63f74576808316a20ccc0f6882b172a06865778b86810301a4040808b905e20b45da408196462ddc56780bf00d22f045a88f510b861914584867f2c2901a640a8b95011606fc1e481a11646603c5bb83cb00d2532440b8acf01022d42034c815011606fc1e483cb03420c7c409881700d2533c58492d9057f205409082bf08e2442c66043cb8bbe04862de81208343022c1e48053037e0c7c2de91a703410f26409808b063e0f2c2de83c88797022c2de831f0796314493a43cb837e205c2248bab17422ee4347881507960b02224cba1037e2eac5dc868f00a90f266669262837f022c1e4831f145254fc0df877f0d0a1a0c25494a1088b0b14b6f41bf81160f24b0c8813102a06fc93143c9902e2d444098bb9063e022c40a8b9505822b3c53e83c9301e2ddc2d3963b0b7a28b4576803b199a0ccc59196572e4e5bdc4a5854f1126215426e8a17235a3c4c241848701360fec1d9957f259d0f260458a2d102e0f241c2922124e90f260458a2d102620548d9937524c50c7e04586db15da1b145d5831f164607b436b8bb90da22e843468815172a0b0450e881716a20cf4c078b770792022c36286d10d1a01521e5cb77301e2bb45918b51067a07b45ca8a1d07932b3c53e80692e4e5bdc2f28503128e252c2aa8c6f11e2005c775431f902e022c3628bab0da21b5c5dc86db15da2d4418f808b0d8a1f6436d86d117421b5c40a8c3524c20d3e1e48d17061a0d3c0a384311b2231c41098c7527390f268ad839b2086201438286ff0a2a1d321cdc1ad04250d3e68b830d028e4aaca2f83f721c61e1414a8dbc863f2ecc94e82d79e060a164ca897f00063a5212cc4311c4d022e409808a845b00c490c408b902e022c40a8b9516ca08b456785b12f8e29f45ca980f02b22dda045cbb916ca08b41428ba10d4a20545ca8acf0b625f1c160881716a2022c5d982dd253a1ea44ca899d12fe365422290fa81172eac116828517422ee440a808b301e586a116c2d716ca2ee41168bab0d3220545ca825905ba603c5bb93e51cad09665b28bb9045a2eac34c8815172a111cbe382c116ee4f942d19165128e37344948dc9097a11dc01797dd00aa096465b866715da27546ed90ee845b205422381dd045a00fcbee9274850b09645768acf045a20545ca8b6517720b045d5973f16ed08b612c8aed16ca2ee435988152f8e0a1458486b9172a2ddc77985a303c237ec23b822d159e00c41a78f3f125a23346a182d7902e2d42116c6b904b20a14779822b03c220545ca8b6516ee168c160980f15da2ee435997c71612287440b88ff1e1e2d441998b231eaa0b8c33187071a2608b47a68997133a124449c88c71b2a030c1178fb51e3a3892142c6b904b22d9440a8b95102e01ac56785b1183617aa12cc6d3108e2ddc40a980f172a2d943698467159e16c440b930913a2257c40a8b950582204c7be8bb8837f37142438a1f2f8616f4b4f803b01f656ec2c640cd8096016640b8eca80971f7c16080590bc6530c16080590bc61f7cb9d804b132e242453b84f909a23b2c409856b05c617f4276806b019a0a143f1815f06aa114c5ea83fb20c234da066c4f909a229dc3ef80592e7601ac14283550582178c50286110c2a17a42f3804b12123b2c409856b05c61c2c38f87e5097e217c229886b07f610141ff974b02ce26240df40598096257c53b8ecb102615ac3e489b900b212bc3e385851dc1016653b804b13760b043e489b9132e254448484f909a23b2c409856b05c628145b58059271e033412c8bd5000601ac2ed828502120d5482885ab05ae1f9cb9e8d370766059c8e882dc85af0b0430886150096242453b84f909a23b2c409856b05c617f4385871f0fc212fc424885f08a6116c139889b10d60ae426c83ff1db6016a066d38f0f92057c4dc40598fbe1c74a61815f04b21564317404b9d96204c2b584f909a20b0453b85fd11d6159427784490bfe1854502827309b21694772874f10120fec3e489b900960eec1e483cb09fa059c430974b21be13dc18f95630509012e76588130ad629dc27c84d1058215942fe85a50e9e20241fd839b0f9226e42778273019a1bf426f84490c22185426c875d10d622a437f8ee50bfe28142e780590096172448382d70b2d172646b85db021e172a02cc5cf05c621842e4871d00b1173e17180490e3e01642e4439b9d96159427784f90bfa09cc06685a50e9e1bfc12a880907f60b0422486110c2a204c2b584d90eba21ac4548ee50bfe281453b84d105c6173c2f385e910c20f242e4890711aa0e6c2e5c98902cd1726229845706aa062a2d2c4490bfa3b2c27c856509de))) (q (q (ReplayFast.packedGroup 6 0x1c65a48529158e202c40a8b8d16fe2eac2f180708a5301ac580880b295901c640a8b8d175601c42d38b6e80e320545c6818700e2033431d4071974e257c4ae8961118e377c4bf8dcd0f922c040388ba505ba1c2c28ac0030de101c640a8b8d00165a34a9a8b5d15ca157403845038bfe268227ec12d031913e603688de89df1b3424385b70ade4884bac44ed8156305a0dfc1bf143d12fe1388e391cf23f9224bc81505f2496c9d64491abca12aa10ac215042e5f141668e26890300ec8669064873f0cdc56c422d873e2db20e5c4fd2a59062e0298b3e82671fec3fb83fb0e9e232c6c54111971a2e44570869b171e0b74385848a81bb3f245a240a790420042040c0dd031501a63b081e91931004605380832ec2020c0e58acf010200442d085b109222d92008cb77010645bc0888bab01022e8424085bd16ca1a4c0348bc10c12352c9f281cb159e28740088aed045a0784099422d86da427a099c111175602045d084810b7a2d94349806917821824a2c4011830e1a4c30483550062215c4ad88c31112248c7d2822d01d6342405c80bd026629d40088232890301a45e0860902222eac041882d0902256c62494f30b222ecc97c8c492ff912060e58acf010620b45a8862b00d256a4576835502222eac0408ba10d2a29f45e086090c76177c24b8b6527ca00c442b8889124603ac2408fa8892f020c04084918dae597a088c08301020444ad98b22864b14a416fc86b2825044618980a7814e020c0e58920814f20b4041c0a7105e020a06ec8651159020e08881cb01ba424c04140dd85be2bb45dc8b5105c601a45e08b770222072c56780811646581494980bf01ba1b144888b6481bb01a494981cb159e2bb45a8835516ee2f0419289890cfe0b2c06e83b3120a114a192c06925262c8c5a881cb159e059c68388eb139245aa16fc0a70b72044404097d2814f04440538aed0d8e0b7c1bf831f108d0b7e0348838814f01a4053883885b3569477b40a782221f340348bc116ee497c16c86c317721d7c3b0874f03962b3c5ca85a701022e8450e80a705be2c8c1b48a2d16ca5f1c1928b33091a11c66968076864b1a9c4a389d11b9a257c773871b1fe50b7e5bb8069014e086c0e58acf172a169c92f8bc1062602fcc018f3907f6232a16cc1cb159e0b6459180bf172a169c4a280692ab90b665dc808117421a9c0e58acf172a01a45e08111143a0da45168b652f8e169c053903314da36c44e682df05b2365477341119772072c5678081174201a45e08a1d175652a434780a7064a2bb40888b77265225d44e481eb03ce354ca109555105e30f45ca85a709b504460e58069022212c49b74111864a2bb4034808117422f045d58b510ede2ee417180a70d1e52a40e58acf143a11c47f58b7724b64ca45368443284255544e78505187a136c2d3855f127621ac41f811102f64482238cbc117561dbc5dc82e30d1e52a44bb8d531396265c9278cd11476387c3d8886b0e32402a1e5c55f009e24fa192c0812c82072c034936e863f16f471741cb80d2072c0ee84670db21a34a9f96691781072e04183cb175601a4192831f06de17040408bc1015e4b6c51881cb035a30848218b770cfe02d41fd916b139227442cf93e52fb6011c81343cb864a0c7c1b78f0f0b82020403486c50d7e00fc41c8083077e02bc96d945321e635dc518915b18ea19241d8858d07f64f8481c950d2bb90c9618f8f0f01020c94362927527360efa192c31f105e2e544168f0f0d1a0dbc040806917822eaca549275015e41bc7718a311c060c947ca431f95da02045d0806917822c8c1e58bab03da0c7c4178b95105a2ee465f89771396493a18fc3cb063e02040348bc10106435436b938c879702045969274868b062431f431f91fe0dec041d275010301a45e0808116ee0d145a88083063e1ae42dc8c6106660f2c8988ef3164607849ec8b8687970c7c35c808119f20c7c041882b17722ddc0408b65159e16ac1a28b510d720f2c5768949139601a4949916a87972ddc0408b65159e16ac18f80830b7231841a2806917820db45919293017e232218fc069068a0c7c949808117564f940418b6507962f0218fc08117564f94041834500d22f045b2831f25f20f2e4158e0f17710c7e5d58083068a2ddc0408b6500d22f04053831f0b4216acba7882b159e2ee40359329049e4e4a18fc069178219fc0408bab27ca020c0348b7716ca16544a38977063e44c434686cb295231da18fc083010201a4415936e8343274465e4083868a068453e8b7701022d945ca85a300d2497c5e080a70106352431d84491755020e03480a7068a068453e8f51159e2ddc0408b65172a168c0418b5117820c7c237883906c6537424b8aed21f20d5401880b520390c7e034834503423d44040808319f201a40538bc116ee0d145a88b9503422b3c584889d16763d440408b650b46497c5d5930913a22724a798bb3196e33fa0d0c08303423c3c59141a180d20d140418b511782102418f81a108ce2bb218fc069068a2e545bb808116ca2f0441c9423183a2eaa0d0c34516a20cf40418b95010201a45e0831f17563bcc0f081a0863f0d145a8833d043601a45e0840906260204335831f149e3e0c3a78cb727c63bea1a2c08100d20f2c5d5882f06890f2e417882d16ee02045b28b950b4611c457683cb1646) (ReplayFast.packedGroup 6 0x3e662e90ff18ea2f9a07bc35d085211b40ce816323c503be30f883c81a70b2416690e7075214ac198409185821f045c24083890e5a7c35d8ad7010644ac0488cdf0b1a0c54920409181224884243969f0d76199456b944d1b1e1d3c344848d0b4216f42db85bf1d9e034c07b8b2116ea2b3407780bf20ed03de89586bb1982488456b809101a61cb42df83f90f8a20449c540ef96ea413c5668595017e252c4788bfb07f6460c59c8d052f15034e2de924081234884243969f0d76199456b944d1b1e33043da851701061aec91084872d3e199456b944d192601dc66080910076034c2de838b08520cc4065807b24821cb4408954c81a7121cb4f86bb19be163480080d28123020c91084872d3e1aec3328ad7289a363c6608f0f0b7e337c2c6900122161dfc4194083a442121cb4f86bb0cca2b5ca268d8f192633042bf80ef0122020c056935b20e6089cafc40838d76330491084872d3e199456b944d1b1e15fc07780910a2e324c01d80b309ba153ca878083104220a41c540838e9e1c1cab9877f248220bc17c8083058260e43e4879d15f22bd481982e31faa272a077c4870e8e1edc0569758812315fc91084872d3e1aec3328ad7289a363c3a789d5198203bcbf98741098e00ec7cf907d059e0ec4414880f27161f145908bbf16ea2b3459c8091169d03be2bf92210d76121c56b80ef01a600ec07d8fdd248103be35d8ad72442330421e88150116287c07b838501f603e407792a320e510f635d8ad7248103de2bf9221090e5a7c35d866515ae51346c78c9319821e4cab992ff0c5202cc24280f71c790b3e2bf9221090e5a7c35d866515ae51346c78c93198257ec16784dd00765fcc92042cf82ca05ac16789d519c61edc2ba9269075e5c2421e88292481145e35d802b13b109e638186ff262e151454641d38eae2a5a0c1c7c515e105e623b8fa88087010c0e98b22808717240c18b1b00862b540bc8b1903a62c8c40f8b1f014e2c5c3f98b15229227246a99411139e21544e68d952e66169455b89ed0a2e177c12182790a462c3c29391ad1e263a8400a840d153e0f14578452383a63f0228bc1d31646208c0c181d31646207c58f80a7162e1fcc58a9149139e21544e58dcd16361d640218ad502f22c6434a85a5156e2c3c69b8d2f1e25074e98981798b4a010c0c181d30a7a2c4455b8b130b562c6c5918179163e20ac4168b17161e061cbcb82c082f31694021818302f214f45888ab7162616ac5928b1b003a0b020bcc1830b4a010c01d8179084e2c420bcc1d31026010c56a818316362c8c40a8b17162a178c2d28ab702f22c7a0e9c18316361694021803b15aa2adc3ef881f014e2c7c58b81d316222c54b9f8b1283a71f7c053881f2f85060e0c1882b105e172a0c1c1d30f32060c28b85232d61145e40b818383a61e6428b81831f82170a293cb0f164a010c56a85a5156e2c347ae92551c31060e28b8b23164a074cba58b1700862b542d28ab7030600544118b0f1eba495474941839646074c3cc80430b4a131c7e08182898f131c51645178fbe54ec0e987990a461f7c5928b171626010c56a85a50d7244945888527163a145cb86981483a7074c58f45cb8b962c440538b1f0b9e1ae498945cf8b4a2adc58985ab102a029c59287df00862b545878b15126e272c4a4953a8b97029c2dc87df0b4a010c51683850c8a54ea2e4c80b1649170e0218b1f0b4a00ec9ba86b9161e169455b8b17030e010c56a8b110b6215744a489612e9618fa291cb17008616945878b1f00762b5455b87df26261ae42918b110b62172491141d3903e2c8c274881f2b61010e02185cb03a62c44b1d85c315e1074e0e9974b0b4a2adc58b8b130b4e157402185cf1646208c58781870c7e17444058b2508920b022e8cb1903a65d2c2d28ab7162e2c4c2d3855d0b9e2c8c4118b0f030e18fc4ad8c4910162c945448167002a56422e7c7df2a76010c04c85168b972c7c40f97672b61010e0218b1703a7029c2dc87df2a7654cc28b40438086074c2e48fc083a7010c0e9963b15e2177c090979a83a7169455b8b130b4e18acba58b0f030e2c6c58885cb103e074c58f45cb80862c8c2e4c5e30581010e2d28ab700862c3c0c385c9164618acba58b130b4e18ec4af89d120b258ec28b40438c56169455b837f105a0c7c58f974b16262c440218d831e5917262d28ab71626169c315974b103e2c7c58d8823161e17240c3963b03a62c422e4caf10b4a2adc58985a70c565d2c58781870c76257c4e890590b874884bcd45a58b862bc42d28b0f104656c22e1c06b0b864354bc1953a8b8702bc02645a58b4a1f642e085c30da61b6418f90d316322c7c5888b1b0a522c5c3e38b2310162c94bb28b128b87111c2d287d90b825e6c50f86cb18c22c7c58d8529162e170c4058b250eb258944c98c4922920b022e1c7c9164516962e087dd06f656c441085a506f65aca2d2c5c110162c942d28b1f162e0e0c56a85c30e0e1cb4bf98b1d090e2c44b748b128b871704660807707d6207c3ef80a7162e1f74405882306f60e0c5878af105822c4c58d8b1f15aa1a6c1718b250eb258cc5888e5b0e0e3304bcd45a5903e23fc1bd95b08b3f1b642334597936a234c2c2c0030ba91016a0496f283eb07d420283188adf0d6c7a34565903e52522afc1fb117e218a294c7c9014d)) (q (ReplayFast.packedGroup 6 0x26dc46b82590a2643d420d84df0a1e0a9406685d50bc6530a152c5b90c9d096600887071cce1cbc28e85190fce1f1c9e38a610512193a127d7b921c107de00895e12a5e0dc49d140d3a9865784a979497054a4e8a025c04b0862205c40580d300ee096471c939d04e25ee409e921f18e20406ac184be81a701dc025880b102610c4069810106625a947258a9d027a5a7408e41018096204c21880df1b220dbc06580f9a8c605c48e040df83620b2472540d38096204c00888170862385c1068d91208645fc1b782cf085e06bc3ec95db0cc645d2025c077009600444118015103e029c23080df02023b2c158812103ee03e4138859301a6332a07cc011103e029c25a80f9251907de1b6964b213d03e640f82f9275a27246a992b5139e21544e58dcd29ca07dc08c80f92dc6093c690836f21de0d2417181eb06522d7c4fc87b107f65b34676424fadc6117c690870721de0b8c3f88abd0766275a0fbc1f71721040606f804b0022208c00a881f014e02440808473096a585c1888cf9049e00243ec909e849f207c66b824e8623012c008810108e6037c40f86c52a9a5764216960d059e4cba127d4b9103e57ac17c8cf9049e1f64013832d0b465b02080c0df0096004440f80a701220be419191a706da3b2c84f83a11e1e00244e4868d1aa60c44008881f05f212d4310810124f90c8e0258011002a029c17c80912bd6180c19141dfa86e56240ef805d08f90c8e025801110460054b9580df0096004400a82f9103e0e8419183a3064e31ca191c9cb1b9a271c4bf8461002a1fc4191873508d50e8e1f083a318ea0cc21d0d53d27590c9e06f804b0022005419392252b1250da193c04b0022208c00a881f014e0be49d695eb138e272c4e7897f1b9a215419183b307c20e841d883fb2f7a39ec1a48f172c250c8e2308823103e1fc46d6863481bf012c0088823002a207c053809105f2078410681b103fe3b2c06f812b07aa54f413c89c717ee235c71c9225064e0c8c08485dd09be1c143a78f9526f10f560958011103e0be425a93ad2b36491492697a5139625d46e6959c8257004440f84eb1f4e2e6434d8ae281f35394bc0924c81bf012c05380110c4606c40d6820d08c2207c06f812123121e3425687eb0e823e8c2bc84f30a99012e0258369197645f420f80770362392c1d8921f07aa047206fc00b00ee09c413c404b82561f7c41c804b02560be407c809101be4e3c301809105f2096c4e397d70fed096e46b85e30b0904ce2d185b1157d037e025917506c6037c39490992035037e03b89892a1a4f841678c70809703e43ef804b001633fc03b8643039e3bea025c7df025620e409582f901f2024436580df02662e3c5ac8b8d04b616840258b6b272a38ea12dc7df199a5f7a06fc6cb143e16f406f41338d96306c07c82f90122180c3e486cb1e1e2c040998c311edd03e615880f922e9093e12d85ed0bf503e609587df2b4e03e441c412b8fbe0be404887cd0b7220bc3e3824f2f9e20ac1588b4702562b8c5ce917306c63f5c5b68e5b0e9e1b0c50989892b862fd431842b181060f22085c10b0f9229ca085c79d0fbe042c38593ce82171f24085424f905e16e43ef82f901221f24158974f105606fca7286491ece2c14569824f1b32042a324c5b92e9e20ac41781bf29ca024417c836300d6190c16e8077039e0c2420d8707209a19247a581e10c26493472d959a8c932dcc035836300ee427c5b78b710362527490f80ca8c87002c4c4807704f24402158c82f0f921f1c2dc87df05f2024457f8b47173220ac6668b9d0d1a0ac45718643088654ba321c707047a01dc4c491592a1a034e069879485632bfc4158b9d17320be402280e1158a1524a97412b8e0e284c11e40d3885a034a08bd1510cc1015e17b809112fe235c223881f05ba1f7c05380030f9657ac9d486f11dc21c3437b870f0bba1754095885f112a3c6cb228057022e169c3198ac52a7e4aa480c8ae280af1a6c02b8c72822f374c25095bd04be0ac408b8bf31ad23db2312c17f081a11521d0c8230fbe029c4058ecb103e1f342e993ad138e25fc4e58dcd0c52005403b86350766273c42a82dd04aa06c41d0832906660db41b796a11a2230443124635903e0b743ef80a70fe21c1c31882550de62d2c5d78ba52bbe29ac8d38ae68c6346441d4462988c201da188c7cd1016174c40f87df014e00542398ecb0c4a0c44b2293790fee272420394b886231d641888f668c4b207ca5d4473ac2e11ca310c81f0fbe005466d881f05ba1f342e987df014e208c00a85fb139217b46a9961724fa1f2c94645fb85ba1f342e99033297117b64e58dcd08be57aa2f5c5eb1d9a174a2f5c81110162d3a2f3c1671671174e17c8bbe8ba313942708fc682af055c56c45cf8eae550a2e5c861221d172662787aa8b87078444345b38c7216542928ab88b4b07b43b8459d8d6208da2bac2e30b66061c8e18f1307663ac43d986410ab71c1c2ef87f08a8b1fc41d48269048514ae54f8cc70c7d149e2ad8fda8a471d644e144618bf2118228bcbe90fd63e1a242ce39273a05b421ec13d0239106e84c84890e010fe635e8cf8862b448c03b42c191223f7c24c8beb0b3a1d6c6f6409181222e1c160841b17090b3e7d182c98a560ec20cec00310990636210907a82c7026c64f40f9883e03e207dc1550319) (q (ReplayFast.packedGroup 6 0x1fcca4894011605093e025804308121fcc05d805f049e130ca46876300d62b1a127cb9b00d62b22115c0b114ad082e4e8905883771f1c008418d80be0b7400882f90446530a067c015002102ee025824f01761c1c06780830d720fac779822b0421033e06780bb0e0e063402f823d0022029c40f87f105ba02442ef880b2bd60be430187f70273271c46b8584821700fc84140cf849e042c362805f0176033c11e80110d1a202c17c881f05ba0244053818d104657ac30187f713963734a5b82412c8a00242ae96530f61042e02f80bb019e08f4008804b0086202c17c881f05ba0244053824f031a208caf586030fee273c42a94b70766090400488ff2d6a0ccc204845325520b8c3848ae6819f02ec383818d049e020c35c8663053e0fac0ec40bb83761ae4041818d049e012c03b8ef3041637ec244857d0fba02ec8c68c3e817706ec35c818d049e020c7798dfb0912012c222807707d602ec085805f019e202cab995db0c61033e1659185107102ee0dd86b9049e0634025882d103e00444098083007e042c779822b088a08447aa83eb182e1ed477884ab00fa0a4406780bb254604e40a183ac8177012c05d80428377063454181bb1016017c0dd82dd02160634127804b00860be476587f71396373413984c70d8a328c00494b52d6a102426193a884e7335cb2294bb1a2a57aa0ddc18d24e9042e048804b102a0be402f882b05ba029c2dc818d049e06ec041882f18c20e1408580088377029c8ba818d80be005400881bb031a02420ddc707047a1ae4783418d8096010c0dd881505f2093c596882f1d8e20ac02f8273277a272447582a505421ae40c68ef285430a9402f8015037620bc415881505f2012c0218273277a272c6e6801105422724475952d05a22a14b0942d18096010c0dd881505f2017c1278015002220ac41782dd04e64ef44e58dcd2a5a10241528cd71a6e130c57342a5802a06ec417804b049e2cb42dc80110c8a181a139c1bb102a0be4417882b0b72012c127805f0c2609cc4e58dcd054219145a090211ea62dc456e8e7716e50a860dd882f1056017c16e824f16822b745b98be51a6d09ce02581bb102a0be4417882b00be0b7470541bb802a0044025824f165a017c02181bb102e0dd417c882d05ba02441118ac3054228b45ac801104e62722111c60304b63bd20ddc0150022012c0dd84e9107106ee127804b165a0054008809110260a94168808f8bc6017c16e804b008603340dd8c0504461c2c0478b708447301412d8943132a0ac45f7845e8377088c59f8b4b169a2aec2d881ba85a30a9400a881300be0b7404880110096093c5968043010608f4066825b1286265411682b105a22d04b938aba85a3387c60242b195665c9c56e42a5802a204c02f82dd0022012c1278b2d171e2e445a28ae105c60a940418606854b2cb45618b9100862f545ac934b132e09ce4e88259819a3a8c5b5424f849e1b1cb1d884684a318e431d855d2171093e363824f04a106360f0818c84a30ac40ee86c710420904127c083108d09060258b3c842f2dc45b98b6d16aa114438486a504a106f6405801082c3208c008413f9016174a080c48d17b1017e025805f027e1d3c04880771c724e7409e810902c20404411880b17d20be476590f51c16137c7d589c68203058402f8077273a38e409e8109012204fc00881bd0202205c120821721e909068399174842f0be4066874f09be431c2ee41bd80be01dc71c909904e2428c0b0939d064e04f409f804b042e399c839851b10721dfc120858d015e0c1ca1b8215191606f2120c5bd0b8206f210bc05f00ee38e41ec82712146058400880cd01224e7409e811d00fa042402590f50836137c2ee895111ae27444ae82170b4216f42e0857f0fb61f5c2558bd7061a451434490592e765d1210bc05f00ee4e74084809102c2033487a84df0bba25446a989d11c7204f408e807d12b20c9c20d807b027e1d3c025858d060602bc18387dd286e19f410b8c8b01b21f1c116416180be01dc9ce8e39027a04740b08327090a16e4410864f105e040484c85190a1e43d2080d39d1c7204f408041df8f9200420c6cc87063a57545a041658a9614fc327413f9196017e03b8165074e463c02f8fe503be208c0c6813f0f6a1e0400595c2827f077c21282f902ca463c0c6813f2f5602441d38109182612e426f8539054a3b2c2ee88d7138e54f20efc165074e463c02f8fe502d6012c12794a109720a44409880b04e505961fd804b0086096403b8271244a0c9c1688fe521ea456494a950d00c21444287874f23ca001c0c6929f02ca39e417c82a5103e3b2cc1f801b0f2a2004c0e89c9139623ac6e683710482077c0f0868120ea0e8c6c9839f06310e8e57a8af721de2b4a120cc0f04021b1c25584cb286e16f41204371809639fcb0181dd03c2077a168c077244a117403b922517ee09c412c80912b060dc41d1929f0f0a12e44098273ab86002c16882728747004406682f92a7a271c12d97de86e301dc9128bf704b2560cbd58e79064e09c40258815052213c4a50945d049e1ed415293172b86020c2b9432784e20144289432389be1752188caf91e0a2bda164c82f29850ac68ba801084b309641e891d084b3024400a801107f6012c03b8989244a0ecc84c83db22c21d3c8f2824f02ca10d417c87f9138e) (ReplayFast.packedGroup 6 0xa7c023858c80bf029c3ef881505f2011402f8a2d2c7e00540b393c701770eec201862d0f8e0b8c5cc8453294e4d9202fc05f008a609a02fc815002a012c1b1804306f601140b380a70fbe0be48d487c720762d1c3e38dd9158a0514484404ba6f601162dc80a7102a0be432280830f9206fc99e4015802a063400840159046038c067804b002a011405d805f16822d2c5a487c9168a004440f8b4d2a4625dc4e5880b1b860be2071c01503be038c2de85c1019e011405d805f103e208c0ddcb4114ee2d2c5a48b4d1576289459f40e3819e005417b80450176017c0c68011103e208c5a08a7716962d245a681bb07062aec5128b3f01c65caa0ddc0451046005417b8e812e5506363e48014819f14a400ac045002a029c3ef80cf15ea06ec0c6806b2c7d06ee00a80a7008a033c2dc8af50fbe54ccb1f418d808a033c55d80150b722bd405d8b491682205417c804b00be010c56c81ed0122184cb14959b167e1a543228b46819f20bc00ac015105a0054067809082434594088c25b1285033e40f8011008a2d1405d8b4900be2d2c40982f900af1d8c1114015808a02ec02f804b00ae2d3453b8b4b16922bd45a2801500221c2cab8963b2a46023c04840579046205c02b8e83019e075408840cf8022033440b82f906ea4e6c0678a1f0223063404840cf80be0b7405d804b00863d2c79294e517c102de0d796d680af02ec02f8d87176a4a32022c045103e00443e38056811f096c4b94045811e015c32880bb00be0b7405b80cf014e20843e484972a5e299c02240cf819e015c328805f016e0b7404781110d1e04845b581bb03e62d5468a81e5132507ce00a85bd298209020f2c04b0376017c16e84470f9a3124705813e83770484a1980568243015c0dd80570ca20054af5801500ae194402f80b70222033c16e808f19ee0484a9f96448243005412041118096010c3e68b731722584c0048c05205a041609f8010819f015c328805f019d02de02f80570ca2041405b80cfa53a00543e594b6816f02ec02b84eb00be0b74047804b0086122c05b8b7315d2584c6ae85a7017e024498c8978816f023c02b86510096010ca8d903b00ae023c02580432a36194400a8c72811f015c05d805f174a023c16e811109b22e345bf80b72b2e1f2c4ca8b0104b6033a05bc0bb02421f342e9811100ae023c5d380b716ba1a940f240b78f9a04842e980bb02222e345b7804b0b7a530440580b683cb02ec5c6805f05ba2dbc5ae85a303ca06f2090c0bb02222e3426c805700be2e940478ba70e120b745b7804b008610249d6902d1cee272c5638ae51b9a54fc2338b5d0d1a3452088c057020b1f1c053408f8176159402bc44701761f3402b85d3011e2e644098070816f2a9c008408f8f9a015c2e988130f9a015c2e988150122111c05d805f00960b744058011019a02dc0478b7116d62dcc12d8973132a31fc6ff922116a9023e22387cd00ae174c04888151016004405b805f05ba02ec025808f2c96488401e95ab278a111c9a086992955023e3e680570ba6024422388151016004405b80cd0176017c02580430222178c96a96131e0a0484082853d011d0416171869b0096010c3e680570ba602444058011088e205405b80bb00be01ac3e48104824302ec56d86d1057d02de066805f05ba012c0218b9b16da08f45c58a61173a096c67b8d6d12e62d6c5628bd10b7a530457140578176017c10580a70096010c2048011103e4a5c4e788551392354c4758015307e1fcc765809105ba111c3e6822b214e563431b833500ae2dbc5b68b7116d631fc0fa81f31fa2592c55f8e7b218a061c05b83b30786174454f94010ab646fa02bc04b0086111c1058011014e08ac19a80bb0812207c94b89cb1b9a271c46b89c911d60054c1f87f31d96024454085850bbe015c02f82dd01762e645638b8d0242592ca7296e280af012c021805f0416004404880bb014e102440f9297138e235c3f98ecb002a60fc2c285df1396373416e805709862e6c0908a6a8457005402f881f0fe602ec025928d267a2bfc071c0e30241015e00a805f103e1fcc22380bb00961c1c02b94b7251a4cf409086d10d21015e383805f012202ec02580430812207c94b89cf10aa271c46b89c91aa623ac00a983f0fe63b2c16e87cd214e563486e858503e618dc2ef8ccf0fe20ecc229845500ae1e8c31981210231082e02580430812111c13989c911d6093c10587c900be08f402580430812111c05d8b011b3220ac150420b849e017c11e80bb00d6082cb1d853c8417111c0258043081209cc4e4824f00be08f40358d53017600f4ad5822b05ba5394152811927a2033416885a3041508ae025805f049e08f405d8447008601ac01e95ab10560b44223804b0086102413989c91aa602ec127805f047a20ac9ea806b012208ac5538b6e8457354c05d882b0096017c9ea806b13a21fcc02182cb22ca524c11542d19fc62d62165cd5313a21a8415893d4854b16e46a988eb0096010c20480bb00be01aca9986451e4a3e44690424f888e012c0218409049e09ca150cafd1f2204d4b258ad28457111c05d804b008601ac11584812b5614f49e88119205a298c63b8ac684e702ec025805f27d24e7c41580cc849f012c02184090fe602ec02f89c911d61f240018273049e034419f8a8528e62dbca4984c284e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa043c0150122007c02287cd127227444e4808721a25d9c04c82dd2066174c07a880b051258e2043d0930122007c49c89d112be252c478894312fe011400a81670f9a010c7638ef71a0a174c5a58813169a0b740438b471d5a020c0088f7d2681021e00190fa803f011400a8167168a0364068808715c2007c06e8b9116d606fc1b1804322ae23ac4848dd90022202c00f81bf06c6010c022801502ce03640688b6b22ae23ac4e482f91d963a420dfc04501ba2e440438ae1168a00540b38afd037e0be47658ffe837f011400f808701b203441c280dd007606fc0fa86b92f8633e20fac045168a021c06c80dd037e034401d97c300c903fe40f801106c613a206ec045103e004406680ff1392204c022801502ce037417c40ff808a2dac40f8015003e036406888eb22ae0d8cbef401f808a007c07f9739172103fe02280ff05f200540b38b45080607d476587fa83eb021c00f80451f7a2d14570801502ce03fc17c82e317162dac20180d906aa03444e489cf118e23ac42a87cb22ae114c57e83b31a2e06d411781a183c2427a00fc0ff05f201145b5801502ce2d1420180d9010e2b841aa8a050ca207d45c681a117223cd494b82e30d3627244e589cf1aa6373442a95df0f62114c22c812f222a14141dd817b04ce508400f41a1808a07d45c680ff05f22dac5a2801502ce207c36580110fba03342d08fc92fb627240d08b5883eb01140fa8b91103e3374bef41f598c2168435c80ff05f2011400a8167168a100c0438ae101b21e6441c85bd0cf62d649828949139503fe06c8045168a021c570835501a200545b581f5102628b45c88bd516b200c407f81e11a86230c5f6802b22ad03fe06c804516d607d4115820b091a03fc35c868881ff07d440980451722021c5168bd501b22dac115820b091a221c16e8b8f16b2034400a8167171657ac3848a2b01fe010a115c0b5017e0cb4021420b808a2dac06c8a2d16b216ac06880150b36252c478909f22ad07d60228b6b010e2b8406c80d1168a2e340fa8a1f16b22f0c01896290932010c03288131722082c0f08a2a84170d546648d4283eb01140dfc80b2985033e0019440810f03640688045010e033c40f801103ea0c7c0df803d124e4c420fac0cf103e00440228379262106fe0229739019f011406781bf037a0db43e487c715fa5abc5c541bf8122021c17c8045019e2e445c68b6b01b215248d38b58819f021c0228b6b01b2034400a967722ae23ac4e480cf252e0be2067c0d901a200540228b6b22ae23bc4538043037a1f2412c8afd2c762d62043c0cf1016011400880cd019e0364068801501ea10ec2d0808681eb03d44018cb8819f01145b582f9002a059c5a2840301b20344b0b915711d6272406740d9808a2b0c0fa81dd008a06fc56181f52a7e207c5a2801502ce202c17c84031e6a4a5c4e48d532c960362040c909139204bc22c8c89147602020fac1bf008a2b0c0eb804515c206fc40f9613168a00540b387cd15fa07d45c6813f017702ec7e541f5802a059c0228b4515fa0ed45618ae1037e207cb0981f5008657ac35c867b1016609477f908683eb17041b78c612bd506fe0df801083e73c3c2e08045002a5f7405792db007e09d4848857a837f011456187c915fa01ac9c74065808a019402281bf09b22b945ae8b01158e07940fa8ba683cb1e647348071173106fe0df880b2ba506fe0df81e503e6584c55a81f5903e077a0f9c091030e1eb40de41e596c2207cc0641bf812217fc40580110bc63c14c064175830e169c2ff83b51e2621e4484890b121a27446a98dcd1b2a5554b6a89391f4a3b620a2c7c9037904161dd81bc81c71d64afb40a985c600540b387cd235a275c20183bb0209029e0388b990f8e06f2025c7c7168e2e2c5718ac521624a9a022c82b0089011e00a81670086425477b8f4921110116054801502ce029c3ef881505f216e402280472a664344b1f963b2746024402585ab2c261f1c0ba8b988097100c4f389c913a21f7c9d18d6726ed011e9bd80450b72205417c80a7002a5d3cb2580431eba531404889e7139223ac3e48bfb156901162dc80a70fbe0114023804b01521f2407193c50f3a0b8c40a82f9002a059c05383bb080602444f389cf10aa114c1998c61256d038e054801502ce205417c804b0806011c02285b9028a038cb098b610b5606fc0218ccd0d7249245ec8090837f205417c8015146e059a0a2c06b102a0be400a8167080616e456d8ab30b5605146668043031b02fc79c8090828b205417c86b91e95038e035881505f200540b380a70776100c2dc82e301c6333435c809113ce273c42a845306aa2af40ba8ac681c700540b380a70776205417c84030086421c4828c49019f279c04840bb8eb24d92054c01502ce205400282f88097011c32880450b7200540b380a7102a0be459f8b4d15b202443e48af500d62aec002801502ce184c0ba85ab1e5e5e146668042808f029ca969827008e00540b380a70fbe205417c80bb009649d402fd36b2125012e048801502ce205405382f9008e609c05d8403008a1f7c02191a90f92279cae289c9077e02a4af04047814e54b402280a70fbe40ec00a80a70b720ccc3ee86e10fbe0cf41aa804324ea4dacaf040458b72029c3ef8015008a012c02f963f0c5a0cf41aa80432bc24b6c61680af2122) (ReplayFast.packedGroup 6 0x11c043814b002a0be4025815726ae27346ca89cb1b9a27246a989d10152007c02282dd256a02440af813316ba2af45b08b5b16aa4e8c0138ab12832169c07141338266085c6b3891282bf012c1bc80a9007a1b4ca6e821882af3b3400f414b8152011c043801f008a024440981bb1016004406685e304b625744ca924b030e18ec2d3813f8b622d52071c01502ce12bc6e9828309322af44fc8b5f16b6061c1c8800321f626144c3897f1b2a60f44ca8fa50b91012e09f8813010e011c05480e3002204fc17c8045002a03340259356827f038c02288390152021c022813f09b205ba09fc0e30022007c04885e3015204fc5a6961316c2061c2d89834827f038c008801f0bc602a40438047008a04fc0dd8b5515ba4b7455f413f81c6004400f85e3015212bc0ab8f0501ff169c55e40e39016038c0488087003e0be430180fe81c7207c0438045002a202c17c949b0122202c0548087103e539409f40a982be021c0718ac72c76021c5cc9497010e2b940238ba51692007c40f82dd174e02a4acb40e38122011c00f804501c658ec2de8ccd0d1a1b5c09f880b00224a742f181cb0fce270442a87c72d4104fe02382dd010e007c00a82f90c064afc4e48d530ce607840f740a9934e02a2071d63b010e011c0a58ad915c62b9c0718ae909d60684384804705ba010c00a816707fa1f34261813e8343011c16e8087002a0aac0b3414b8296038e40f881301c5052e0018043010e011c16e81a10296357434d93c68343011c043801502ce25cc4bd897f11e251dca3d94692b5d052e3ef881f096a04ac6ae40f5acb22d1a069ccb30ff5011e0268087002a034cb1d85bd0076109c0238363199a01dc36b909f035a06c4104830d1a2e02c45fa81a718e2032c98b880b069d011e04380d3009a58ec07a804d01a658ec7638087008a005440f880b05f23d74023929681eb007c02280150022033407a80911026178cb1c814b034225442c241a18086007c00a816711d627447fc82b12e4e37e455d40f5808a033407f40e3837e0042069c01501a6202c17c881f009a021c00f80451d964afc4e68d9501c62d245ae8b6f0b46244a071c01f010e034c071804d103e202c07a801505f201141bc96af1d964afc4e489d103e607949ac8b5b0342340a0f9c80b05f2207cb09828316e6169c5b341e58eb24afc4e489cd080e36540f240f5802a059c17c803d010e007c02280432b563d747f192971392272c4e689cf11d637346ca88551f9e3fe43ac869901ea297c0f2c2d5157d03d600f8045002a059c257860d0c1e29dc91989fd157e3cec07a40e3802a059c069880b05f2207c0268087003e01140f280431d8e3d7407f8fe3126213442b580e309b1079640f8ead06c61b8403b87dd0afe0f0484f416f803e2d245728b5d174e07945634157803e178c02280cd02a62d8455e8b3f15b609447f080a882a7007c2f18f052f2e2d340c3961281a700440698087008a20e4026803d02a6249c0b797630b4207da0a9c011008a033404382f9002a059c026801f02a603fc048804b1a4a055c5a08abb167e1a842d381cc8097004400f8091010e0be400a8167008a03340a9816f03e616843ee86cb009507ce4e78855139a36544e489d10bc65d148b297a3157a3fdc59f40ff85f200547ae8ec701fd011e6ab804682df0be400a8087008a0ccc1bc83631eba033407fd4e3008d034e008804d010e007c022801502ce024440980d306f20d8c0b79639029603347be85a31f12257a069c813010e03fc06987dd3046411437040d3809a021c2d098230022011406940ff861a0c24058801525560fdc87182951fc9013602280ff2fba02bc40581f3009a00fa0f9c0af0b820dec47f80452fba0054267906f061a42442c641d7830a139a07fc0ff05520dec02285c12ec503fe02280ff03ae07ca07fc37b055203fc72190d4813302acbf7408781321f34043813e81bb1bcc18d86f0810f0054043809901ba2b740fa80d9157d07d65a0801f103e2dcc00a816705c63fb404840f5867e061cab089ff1fcd037604c880b05f243442d0881f010e007c00a80d92c763b345a0801f16e600540b3845112b6312474887fd00861d3c65c4099810e007c022801502ce004406e8b551682033406c80f507762afc5b985b108a2259c42a87c71e262db404c8adc837f0be400a8167008a012a06ed619002228b404183630c0d021e00a80d9003e01140b38091010e037402180f503ea026435c80830cf60044b1c816f1efa257c4b389d110aa5c9c0df82b083eb03740218091002a036400f84af02ce07d440582f91eba32044e489c71396273447589d111ae37346ca8fcf045a5c9c7d78abb13c2082c7f185a31e3a436c3058c7a8417024406e8043003e00540b38c8113922744b9389cf10aa23ac06c963b0d8a3b1c7e2867883eb037400a80d90c0e00420dfcdd9157503fe022883881bb005402f4087802a021c06cd36b1669021e00f80870b42169c2d190d115762b245598abd01ea020cb0980dd1589021e84980870122007c2578045002a059c02180bf15762b2407a8a2f01fe0044756864701b2037455940ff87761c2c2f185970fcd03d607f8cdc81bb1e6438482dd1c3e033e067899481b32b2455d801502ce010c048801f008a1f3486897672c760b745178abd0aae1c244be82890452)) (q (ReplayFast.packedGroup 6 0x54fc59f85a3002e007600e8090814f202c04b804703be2bd204bc7cd014e174c0a28096814f025c3e580a7001a010c00f804b012e0cd400a8167076a0ff4026821b008a2db45ce92331412405c64082d91ab22b144e489c7139e031406189d111aa21541cb89df035254fc5ad85a303f21d6420340a782ae00340238015014e0134022964b1f6d029e0068043003e025c19a801502ce0ed41fe804d04361f342578c8105b227244e389cf0c6e03140618d5911aa21544ef83970352592c0299221010d014e4e88052812f01340068043008e029ca6c80972c962bfa053c00d0086011c00a816707fa029c57f804715f20134006801f2c96353204bc00d0086011c57c804b160a013400f94d92a7e2bdc071809705f1038e02380e30099029e0238af9001a010c00a816707fa013400f87cd014e174c6a680e3aa7e2bdc0ee81051601029e006804715f2012c582804d003e04d4a9f8af7012f5d940ee8b00809b011c00a800d0086012c00f8167009a0be47ae809701c652e4639972b001212bc640833d05c601a47ff89cb139e118c4f48aff1b9a21543539087025e0edc54f8d3b1db9025e00a8167009a0be40068f5d008a010c0258047003e025c57a8b4115b2320419b89c9126223ac35c887503c2289a04bc04d05f2011c006804300960114ac9809713724cf46ac80830d725cd204bc00d0096011c022801502ce024470a801502ce0ed4023800d0086564c026800305f23d7400f87cd0c06349457796151ffe22bc4e489c7139e18dc04b8add0226274446a88d710aa0e5c2ea8ce913be06a43198053999e07e2026c00d0096011c00f8045002a059c0488e15009a014c041880b00224b5c06685e304b6241c4ae966f213a4682029c047274d0136026804b008e0054006866b10164dc4008404d8096029a006c04b008e007c022800d234e585c026805315ea2be458289b915ee168c34c855d020a0be47b3900e820b007c023804b15f2168c02289b90122054c0de40538096011c00f801502ce1f340298b4d2c2651945b980ff18ca174a07fc4031e01014e00a8167009a0034b0b91a70096011c00f80ff08ce592c346805305f2024476693631392272c4e88d531b9a309408291652c8904163ac8b4116aa2db4a77876d1e76044c0878c7a80a703fc02680911016014a07fc145009a0034b0b91a7012200540b382f90096007c30181e5157a227459f404d801a585c0258047174e2c0400691a70f9a005cb0b804d00e305142e9404d802a059c00f8b4916de2b1c9a794d0802f012c00f8045002a059c0ee964b1692283426c8b6f16ba2e642ae85a3028a0be420193631e16272c4e680911b9a36545ec85e10bca38a424a8c7a801b012c0068017009a0244405801100a601c49bb4053803e00442f18045019a012c004804724ea1f240298310809b003400b804d009600247878047003e011400a816705f2100c94b89cf10aa03fc02992b71df22b9456d8add09a24df207fc01502ce012c0228403252e272c6e689c711ae27246a980030d1a011c00f94b918e64de425782e31ffe1d643d589e915fe3cecaaa8feb0e360244032cc370bb901360258009008e007c0228b4915ea2d0453b87c90022202c17c87591e36062cb954017801a011c026801715ea1f24008880b00962d345a4801f095e00ec17c80e30eb2109c78d8b3e802f00ec006804b008e00540b380ff002e0be40718403084e4ada00bc04d003e011c07f8ab50b4e061c0258b0515a60034580869b13d212bcb26803b002a059c04880650722109c57f81051212243446389d11aa63654615862713f616647d2849f0172326c53a8016820b0b8c00f801502ce04144eb40ff803e0134257804700760034095806501fe109c639412b8096007c00a816705f24d8c77f8dfc81ff0134023964d00760034025809100ca109cb21960b003e00540b383b5095e011c0c385a71e2621e465883911212243446389d10f9236549bc8c2b13f604ac7d2849f0b3202e47128a752119013601d800d0096011c00a81670f9a2dbc57c8b4115ba2dcc05d85d300ca109c8d7400d81fe0f2407f801502ce013417c80450cd6012c023801f24ea335c3ef80e31e1e0024a5c84af18e60bec00681fd2c8a3ffc17187fb0ebe15742d189e915fe272c4e68dcd1b2a1ecc7da8e290e3231ea071c04701c649d207fc04d0096011c0228a29010620e4071c7df297200540b382f90096011c00f84af18e60bec66d972b1ffe1fec92a8ab4809b011c0268083274d0136023804d0d724e9a054c087027e2afa026c047003e3c3c405804d2ba6021e2d180fe809b012c0488047003e011400893c5019a178c128825b12b9012e409804b0d7e207c0088047003e0be402692750f920f3457a808700860cf40418ef303c22bbc0484087808e207c0088045002a059c02687c915ea0f3417c804b0d7e007c78780cd254e56d2026c04b2c2e012c0ee82f9103e021c008404b903e004440982f90096167c0268087808e05f400f404d85f2011c00a801102ce007c8d387c915ea2c0457b8af908063072025c04b008a204c40f8011008e1f241e68b011d96011c57a82f9003e00540b3935f254e272455a88eb11fe37e451e404b903e4ec4023c04d008d009e0138b60808f012c054803d010e0114023881f2e6e168449381f6808f) (ReplayFast.packedGroup 6 0xcc461d843100b20cc400c81b1058a0e9482d40198012015415180190e96146c21883b100b20cac025922d0602011c3324055803210c41d8805900d6011e02a843106560cc433e820f08ca011a035c009086201641959811003210c41d8806b00ab5a7402a406b886201641958e1700e2198a00cc431076204f402c874700d60062038c30104a5006640c84310662006403882cd00fe470200cc43107620cc40d6805502da0064331407184261ddcb7286b72382151c0b9916880d7002421898110655016603b843100d609ac02c406ba43e015202cc0090862037c6c8804b04aa016440c861f238220743a7805f06be01ac0b480f90756020c20d8ef30e0e1a343e08bb1176e2bac10f8b4e80d710c406f8d9100be0d84065405f8012490202cc43101be364402580592382017c05a87c1001202445ba904f172604442cc405f80121684526928b06ce03cc04180890f7220f202cc0090862037c6c8817101960d84916404b801210c4025807700aa06c41988d9101960d849204055875210f41d8404b886201f403d804b02e205a416780c9238241e41d580b70e9e037c6c88e0300aa518c4a98059240e1af48ef824d0956576c262866880b300245dc8333177a2ddc56785ad15da0e2c35887d51356106c6e687072ce101563da87b90cc5012e2188331009647040b9816d2251012e218833100f601f403b8e17035a06c43c883b102da046c00c8c16808f00240778808808b002450c8b391762045408785d080870024bf18b4e803f072401440178b7e022200ac7c528d62bd2008d26b0ba500360048834801700245ba90291a7100263e6800d008e005c021800d10460044004801500160364043882f003e059c20887fb139227440388045002e010c02a800d1046021c00a816708221fec4e68d95139227440088091003e178cb938d5b2c25011600b804300aa00344118009105e021c00a816708221fec4e68d950022024400580d9003e12c45b58b730152606a00bc009002a017c005c09100162dbc006882f171a007c02a8ba7010e012c00885e30089002e00a816700160014060800c801700343e68047001a00244178055003e12c402c821b0cd601ac370804b0022033424c80170b5600c43508857124612ec23b809713924eb40058700812f007c02a804b0022029ca388499002e16ac04b40a78cd6003441780551e6a007c02c86a1019a213a035c01f00b21a843358055001a20bc40b882305f20044066806b014e3cd442740a7803e01ac0068009105e208c0088375019a205c33587dd0b420be402c86a100aa0054a3880a71392073498d40a7803e01ac24c800d00120dd43ee85a1102e0be402a809793a22d9a035c00d001220bc411801106ea033440b87dd0b420be402c801f002e00c43508055002a059c5b989fd16d61d642ae87f7032627244e589cd1bbe37346ca85511fb22aba00bc055003e005c17c9613001a20bc0358ac328e22afa035c059043619ac02a8009003e12c40068ca300d61b8202cc01502ce005c17c800500b2005c04382f900aa584c0068009105e007c4118db30b462b0c03594c280b301640258009001a2b74a9786d30f5d021e0068823001a20bc066801080b30034004882f06ea007c00a81670b56126400b82f900b20fec208804320860cac0f080b50b3627444e4804b0022033402a800d105e0be400f8db31722021c045c69328b1021e17c866b00aa0034004801f28e255f49d683f315d1016600f85ab00aa00344178087172201646d94087983a007a022c25b008901c612c8ac280ab20b4006404da9021bc2004c00d02c245d40068823105e5f7c006882300224684004800d0d72007c4178ca31046004440b82f9009a010c1b48c610b4220b49e2855d01221124883404d819a002400f801502ce3a444e488eb13a21f2457c8afd156a168c1908eba808b257484e4009801a208c00893550122011400688230022178c416801705f2180c00f80092b6a40349e2400985f200344118011105a02440048759044501160068823105e4c44008401f803e011400b804b001a022ca97404b90460032022cb55003f003400f8045105e2d62022c00d008a020c51688230a6501162de800d008a0dfc1ba83810076109cbf0800c808b003450188230591007e006801f06d2011441685bd140628b4411881705f20244026804b00110136048800d0b7a208c1b48a03145a205c93a82f9002220b4ae680770b4e427c0d681b11a2e117419580b50196136c03e931729420b72025c01104461d64a4b4045801a208c022804b0022007c3e4909315ed012e00a80d9301901160068817002200344168b61008a539456d8b5d13f20be43ac8d1d1392271c4e58d5311ae3734aaa8feb0a4e3f6404884af002a059c2f182c2808b0044006801f06d24e8cb5795c8803f003400f882300221f240228af721aa34c49d14045801a328c34688232c0255ec02a401f80860034022801f1046003401d80430096109c40b8011002a059c17c95e1017e29ec16c404b801a020c2998a2c803f007c0214047902e174a022c00d06fe0c7c00fc087157a02fc048801502ce24e44e889c9002e320417c4017902e003600a81670f9a0114023800d0086025c57a8b4114ee005c55d80bf26da01c200bc0971682012c5a6804715ea013400f80a705f2))) (q (q (ReplayFast.packedGroup 6 0x89cb6e84f100ce3a2a017d6bd2bfe01da016c36d005e00b457b8087810608aa016c36701be18ac00f8af5005e27a404885af060e2c0c01687070006017c1158737160a1abc8ff92030faa2b4c4d289a3135a25fc5f68d950de21d3c3aa96cf23fa021c57881e10bfa520c18c40338b5e1574bec81d2805b017c69183071606037c2d783670c56007c57a802f0cd627a404886af0aba1f544d589ad192237344948d95005a3c74b6197d902fe061c0e987090e1e0544430804f0eaa216c48d90ef0066397a0e9c44f0eaa008a016c0df0b5e1abc3ea89ad1b2a26ac4948dcd0aba27a430286010bfe074c8ff9203055e173c42c886f123e08d401681d70066138428684bd08f2129a11ac5e10469074e300860501be16bc35787d5135e21544d68d95135637343e08b090aba27a40a88641048a3fbc22d41518e1e1c340c2815110c2074a183ced506ce18ac02c80f301be2bd400f8b05005e1b9c33589e923260ae62d786af0faa26b46ca96c302fe0c1c2ef855d2fb2024478e89af10aa268c44889ab1b9a1fcc90584951b0a32843b882b92225075e2d7855d03ae47fa017c02f04550dd6200811307310dc627782cd2d4d00be017880d00bd0dbe33086670daa2752017c02f06db2bf4407805e848b19048a682358bca313a017c091005e2bdc580826701be0d9c315801f0b5e1f544d1889122ca2be20ebc1d70c81021e2ae863f1e3a075a017c36701be18ac00f8af5160a099c58089e90122021c017824506da2b4c1718af9083a26e43ea89ab134626b44d78dcd18de22446ca8855046a1674905893903d619bc8298d37051616cc67685e502b62a7a1b6c091090e0d9c06f862b003e2bd401c86d5156a0a240c387d5134626b44488d950c56037c57c89b92416531c31f4245a4420912043c09104ce037c1b38af5090e18ac00f80870b421f5412286d5135a36544d188910b4218ac06f8af91372482c24684d70b7e153c6758ab4848b099c06f836715ea2c14315801f0b421f544d78855135a36544d18891135631bc58089e901222b4c1718af91372482c49c8c2b093e16fc55a81872386275c313899b048a02e431f8fa51d6229d42f18507079d021e048826701be0d9c57a8b05090e4884569862b15f210744dc92711356268c4d68dcd11223654905848d09aa153c5528de720a618e43838aa911ba021a1b4cafd01be16bc12743679022017a19ecbcd02660cf40ab4363841a2762174c7ab0a0a1ec2172c2e505d1077e03881de86a71a6c22143218a860c8218fc17b063d01860309692869f1a64385833f8ea2157414287a8866f05b448941df83be5142154c16d2b3d0466154811880d3105c03441598b46056213ec27d14b90cd6232858e864f09f432343218b8a159a18fc61530790c6e70980f886231ad42b743078d5e240217dc423129900060008c3c85f3000c45742dd80c2596a16ac5bf06f90b463648de8859f0d7cb8842cd8b7e17d2165c5b71c790b262db8a58858716ec52a42bfa87203e213ed07f0151035613e80d4857b1cc4a7642b5b00201da158c6a302650aae96980f885535ae40a942a5ace603e2150c3530bcd0a26a2480de85074fd40774275a562174a139d097027909ae53280a884cf2f4c06f4259af2a055a00fc7c51da2007c1288af6803f2be412c89b9083a2bd41ac8ab515fa3b4410d823d22ee017c3e8801f161647cca2194591dfa44b415b89d112be2034582875b0881007e768823d0666099c3a796cf28863d9c6c58c1d0d9e0feca7e801f065d099e53887f7160227245ed89d11b8d09664dc841d1da208f40f082072886096457b869d28b109667688251a44245da127cdbb15ed09363e480de801300247bb4241801241aa11ec009179108b60048ece84570024965422980121aaa10fc009209d0866004902a808300240204217801226ca107c0090d51082e00491aa8413002462041fd80125c520fcc0092d2107de004942483eb0024b3241f38012509a0f7c0092665079600493ba83bf002491b41dd80122f1a0e6c0092571072e004926e837f00249cb41bd80124caa0d3c0091ad50686004923083170024945417d801248d20b9c00923290236004808c82e300247fe416f80123dd20b6c0091d0d05a60048a4c82cf0024264416180120e220afc0090715055e0048aea82a700245c9414b801228620a2c009169d04fe004883a827b00245d8413580120e1a099c009164104ae0048bb6823700244194105801220da07cc009177903ce004883c81df00245b140e380122dd206fc009160d03660048acc819b002437140c180122ea205bc0090db902a60048b9e814f0024372409780121b7a044c00917890166004805925e9021e58485e315f901ee26f85d880e300248d28b212df22d3a02cc8190eea1c9402c806ba2b201da02cc7750e4a1bf402c807b0d9a1b3c346806b00e21074048880d27ae268c44887c10ad901ee392807a80d71dd439286fd00b201ac366807b8cc637cc7df406b8eea1c9437e80590ae20af440d80090d9e1dd439286fd00d601c402c880d0f824904a2b92db186a0ad2038ca870eea1c9437e880d00122d8c5c984df16ea413c0358ba9225a0ef40048091209e2ef476485d480d75b9435b849080b31c94a1a40558192471a025c0092451011e004927a8033002493d843100b2) (ReplayFast.packedGroup 6 0x50c071821f031633e42c88133047a27244e389cf2c2a031406188eb11aa215405a90a7072e07bc4ef82610436014a051c0ef02a6052c071818b1fbe3c7461b409f85e203e408680a9013e3ab406f409f813e05140a9818705e203e409e87f3021a02a40a5834b051603fc2f382e722a60a3473d83fb03ca0dec1c089c7139e00244bf8307009e028c43b8109000650b41d8430789ee0c1c7a2428d85e20434145814502a6061c0a5828d07050b9e09e810d01520bc4145814502a6061c068814b120a24346248d9506f630bc17380c10706020c0b6914c86f71fcc0a9813d03ca0e0406097b501210b9e78080e281ff05140a983b501fe038a145c7f305cd027e3f9813f028a043409e82f106f6037c1a5850b02a6061c0a587990712013c14091530516241c482809f11ae25fc62480031ae21bdc3b58769180e255c2f786031a4a300c3fd438982a61794048437b86f603e2178c7f305e10e1e077808301810e161d983c70fe203e21c1c3c3078a013a1c0c08306ad0a36282850b09fe0244301863d1f9a1752145c28b051a454c65582fe86ff01dc8c481ad0392057c84f437d886201dc8c48461035a06bc3f8833107620f84064811c86af04fc35b8cf8864b53cc618912c860f09548c283a885e31f7c08242e78f3204fa10ec70f0e1a217a027c04f131a1c8a0d5c26100810436328837903ea209c086414f91ae23541ce86ed0bb904360868090824f04f4060800914ce53ca086c65103ea06ac0a98707043a049c08685d30c06051420587ff138e235c2c285e70ca20b9a086c1270ca207d410e85e702a606ac2e98707021a053c173c5df11fa08aa0a7c13d0c061fdc4e388d709c61752086c127043a179c0a981ab0ba6180c0a2865103ea04f438a87130e12052c383814f018238ec4e489c7139a273c6a988d71b2a21541738ab9060e46fc17885cb0ac224ec435810d0bad0c1e0c2817f1f250bc634984b30ce10b9e0a2814b0bbe17943f888fd10ce21841d980df11be2a5c206817f0c4a115c0b882e6829f19440fa821d0bce054c0d585d30c06051409e83790e2a1c4c384814b0e0e053c183818505e21034425893f064a32d455c432582a6174c07185a30ac246fa178c1530ba6180c17843078e0e053c30181450296218454b840d05e304e43ff41dd87ba44e20a7c603028a052c2ef85e50fe223f443083b3152e053c206817f0ef21ffc0ee890e824f054c0d585d30c0604f438a87130e121ba409382f10bba054c30188d72ff50bc637485d30ed61da40a98603028a052c2068c0710be17940c285d911ae25744e38ab90c7a0c94258818a824f04f437481ab0ba61dac00487690e9e19440fa821d0bce054c301814506f21c5438987090296042417883fb081a318c60380df03ba236c42f85e5030a0f1409385d512a2255447288551a8a368a178c1530ba6180c38387fb138e273c46b885505e223f42ef85d485e305140a580df05e2077606f81dd02e2281c0ab42f18c063f444308a970c4a3fbc2ea421d82a606ac2e98145043a000c0d585d3028a100c0a98603029604f4389871506ae1ffc4e4897f11ae235432881f506f21c1c37b85d504be177c2f285dd0fe221840898393152e0bc4183852120c603bc27a8a6e86af235c30187690ed61ba41ab85e510c22a5c08985dc86af1da43b586e90bb2044c0878f92860f1c4c38a8861072e0e64376825f04c2044c61b8a9708f6123c45142f18ca208aa139c40311ee08764e38d24835719441bc880d03e9056e013802d0122022494e8379101e1074bdb8811043a0df418385ff070209cc4d589a3135a0dfc4bb8891193a3654199835f22ba482c00781ab0e121c6c38c82f106ae2e94564815b1c0a127c76c41ab86f2482c8ae85ff01125ebc5cd8b99158a5554387870d094206aa139c21d06f21f548af827315890e0694e8811043a203cbdb837901120d841bf87d50f8613ea1bfc379011202444d589a312ee22448ae80b5065a07843e197af28cd0df6b7d837886db1f0cb50427384e60d643848aca86af34043848acb030e2e42178c709171e2b248e18ae6843b2d3410e8b4a855f19b410540678f12019cb7241d7acea2ba435a8b6080cf14ec40d82ae804f019c01681d7101a0df40138ead2df5009e1b6802d00ce075c1be82270f12203c21c8437085619ac3838091004e28445a58b8f05e22dc4b7a918b0bfe2b9c5af835705710bc6b82837c804f00b403381d706da0df421582270f12203c406852101221c2417882d123b65b3c1078027016a2d1c5048b8b0b5e2db42ae85ff1272251c4e88dcd12be0dfa178c709005a019c0eb836d06fa10ac40783fb05e22d1c5718b8b06ae470c562841d0a5a0ecc616437f8c7e05fc0a8437d901a04f4095870906f73ab40544379827a04ac38480a886db00b40eb80670e0e01dc10683291d1609246f787f111fa0c046cd81b2860f2dc43848b6c85e300b475681d780ce00b40eb82f10cda011a178c805087210dc113842b0e0e011c104918b08e25bd4246853b055e00ac1228ef316a203e45678b7715da2d94346915f135631bc4948e311eae3ea2157d6f50d6e55b417842458f82074a0ebc02d00ce00ac00c87071d1601dc4048def0eee4a7488081cf0cce366c8cf41d3827a1c2c0954067805a1c1c3bf806b005f1dfc37f96bd005e)) (q (ReplayFast.packedGroup 6 0x1a146c5530ebe35fc30d428b9052054a050c14b10d60104050885e850303e4077812b02a6087c0c5855d0bc6096c54a4267903a054a128c5eb0fed089e3c59660809b01340c9c3670479013611381930c560134396811a809b064c113804d025609d411e844704821b0c12842598c56038c0c5860b06890946383800300be1bc44c189cb0bd634ca026c22703261c1c0c1833b2db208e414186af0aba094439682411eca1ea4001804c84a318ac08d423984a208b20c9c183047a08e419d819315f908e611c8152849b184c24c86748473064c11e42278e6e017a110c60f0c1a1fd43d88287200e13e41724183830604ca10bc69b0d2e055a0f3c7c503cd07d617b835104b1079e17b80832442052c09e8029018204ac06c80e302ae174c3a8869b00be20a40b48153043e14c4a7990131c8e27240f381eb044222346a9955500023a5a0c9c82900bd053e4e3810d92fe1452029c26716022c0c5858af915fa5dbc3ea40178daa020c01c8016808b1f142c2860315f900a63838029008a014c1bc81d301f2203c2e9810d029e0304361812b01c64884048983301dd053e3838029008a014c1bc81d301f204f4095810d018217cc3f8880f105205142e986c302ae1a6c17180e31d5a024406f903314da02ec4e4854f0bce354c8c2837f11f6122493285bb01de163419084f4821b203c41481450be6174c361812b010619ac2e980e3029e055c04686bd2bb204320a7c08301de1fc435982e300ee3ab40488cf901be184c5368fff0a9e179c8c49185205e57fc27a410d89562f6a029c029104a07d438380291032014c2e980090182043433186cd0d9e03bc0ab80910287038c8198d5514a50436014882501f201dc0e7824c80a700a4022805303ea1adc1b88cf8814b0ce406c4053904a00a2022c707014a01140a1805330463cf2029c1430e0e00a4052810d008a014c060814501de04cc06b8157067a1a840f68819018204cc2e981e5001230020a1c029008a209412680f8808b02940e980f91d5a0294383810d03a603e401485f3027a203c2e9812b03ca435c4e488e5026605144758143029212244e78855138e23544e586c300a603bc06f823d1b26563409e87070052203c2e985f30e1e18ac04880770fe2068c07183b3230a02fc309845508a6277c0e687a51b72011424a85368293163404d8ead0cce1fc406f823d0291050e2f985bb01c603646838a810bce23f406f410d805204340e9882901f104364188028814b02940144053826600a402980a583ea20941bc4053805204f4383808306e203040e9812b01f21d444148175028900a609e8707021a02a402985d30052030405281d3025603e43a88811028a050c077814f026605d6243812b0182263c333821702ae06d4bbb414f827a48842438811029e16fc7568cdf015a0df42c19474829f038c10f80c102ae1a6c3a8815302d2374c25080d901c603040ab869b102205143a8809102963ab41bf80df02ea179a0a1c029014a04f4060812b0ea2054c071821f1e35029601480c100a6174c048810d0152054c383880d01f2178c071821f02a616144a889d122ca36ec077409f86160c3c0ea81608053043405480530ba61c1c04f80290d6e3cf429787770cc25b94052853b028502963cf87bf04725132014c09f021a02a402985d3027a1c1c0e9812b01f2064c113821f0e0e198434693a50cce00a40ab83130cd602444088077034651fc12187f1014a0df41bf40a58766051417180df02e206d4386870f0296179c1f897c92da6048c10c885f10c6034445d888303f608bc46288e3029e029417f4227844e1aec32e807702e606cc1fa85812312366c3f842278052198c4088077035a34ac1b18685182a057c402948480531af46fa96cf040e1e2411380290661064e04f810d0152064c04382738d7a211a0c9c09f010e027c0ab813300a6174c0e980f90256037c08680a9027a054c38380ef102205140c985e70c521fc48c283df0912199ca2682110f121a2c2a0853b0a3d08462bb84f524c9064e17183fd076a3be487b890b0dd60e3204fc10d0152014c2e9870705ee009c04f8067adea1adc79e852f0eee19840e782112dca019cb0787bf0287130478c409f821a02a40e98ead01f101961038e4c80af10442f3405380a603e40e9810d01521c1c02b80830d6e0fac03b405780a604f404880c101f2015c0a9405380a61c1c03283d7013e1fc2032c053027a043438385e702860194060882702561b0c386809102a602a4413812b010603bc2ae814b0fe20f9c1f48c5709121984333868d0d7a055ca268e0301c6062c32a8133045a136c6d88a6d018a064c4e484111932212c1108ddf1236397a0b7c0e3043e0c92032c13d0bce1f7c086815302960244027c04f138e5ed2027c60300061d8c46b897f0b0a17747d786f70a16044c12f828104c20e540278861153e01944008a97139a1274452414380a6027e04f813c81ff1af4a75409f82a6024430185df104e04ac09c8d3280a7043409e80530182054c05487f30e0e05bc09f8dbb01de0c940714053813e036417880f9021a02a43f9813d0e0e014c09f89630d6e461433085810fe1014e75680df028a054c0a585e7076a014c2ef80910c0609ca029c1450bce3ab406f83b50806020c3f9815302961c1c3f8813f1c023eec35b92692cf6) (ReplayFast.packedGroup 6 0x1740a58093027e024475687f10152038c10f816904d2179c1c8827b02ae08a4b6381db01360b6416e91ad1212242c44688a101ca02f454f42dd88023ac454f8f131142242a16cc63f1332379a0edd6c705c608a43f8818706260184187874903b606d48a284f703460b148d689091216231c6e688a1211a3c0c2af42c587f63a2c404874f2a9e3ac462c427b819e0172134c42f209210c472582c51cc1033e1af81be80f703640a98145012620342e980cf00f63ab405484b1101a174c3cc8153028a03640c3813d00ba052c3f88ca50e7a048c058830f06160d7c0ab915b01c6087c0b4827b0bce126c3de826884f73f244e489cb139a27444508d951f4a18fc70285ca84d33e8c87e809107f613cc3118bfd17b101ee40685d302a6051406c809300f6033e1d983dd0bce3f9c4828c491a4a024203dcead0fe204e4652405d828a024c75680a900f604ac02e85f3101e174c0f280cf015e16ec070858d0122055c11480e308ee279c17189c9139e25b442a845307661fc44b49138819f033c02e880f03ca174c2f98133028a036403b81f707ba179c002821981223dec54241f788fa02c418781dd8616071c0b0405d80f6033c7568145012604fc17f82b5015e04cc02e83b307ba418c3f585e7044a04ac0708157014e274c0608103ad7a1dfc704405d815e1fcc0a9812b0dce02a409987f10e0e01742df86ad227216340ab8229036a11dc171865712de25ac4668855132a527c6778de71c3e07a40f685550ee101763f8847d00ba087c0a9812b026603bc107818b0aba040c2f380ef0e0e038c0958c0b227241bc0ab80a7228a18bc4cb88eb1de607da081c0ef01c6077460580c10206055a09cc0b1018740e410c407b819e1b9c099814501262094406872702a6174c0f28139015e030c2ef8091048617e43f680371b42180c0ab89c9138e23ac46b807b0bce07cc3b990690526069a03dc26905ba5d24084807b22cd030e0578153026623f4a0a87f10bce08941d980e3043e2a2416c89c9138e27344e780c311d6274446a8d9510aa0c6470e839708aa114c0d4818504f6028c4674139901a174c4128153028a0364099902d01c5033e09c85d3101e092409c85d3101a3ab4014813d028a024cbe682ff015e033c112806100c5033e04880e3043e054c406812b015204cc0a580ef041e157409880c1019e1d5c3aa830707660f7483185e709ee0ff417c8113021e2a5c6278da9134e1eca183c80d00ee038489c81ad060d0776057880d03ba302c0309145060f029c77940cf819e345217fc153012204cc0a280d901c6087c0b497271296547c44985e72d320f7404d82e786160c3c8228160827300a409e8133028a10241738825026605140a982ff0bbe02446d0860302710bfe0a2813302a6038c62d89c912da40b406c80af00523ab405482ff194a1eec3f587b5060e16fc3568077227216340ab81b5035a11dc32b86850d2a0302183c0e3015203bc09380771de606b47c342ff827a0514099815301c6316c4e388d513922744475902d01b202bc10f84090296024c47e94150fe2179c27b82250766321c077818b1c3a0e5c7ef81a904ba30dc04842f1827a00a4173c6c309850a2e2018f38844b120c687409381260a2c112866d0f8613ec5a3422586660a2c04981bf080902660588ca481270a2c7568333012602d411292db185a0a7c04c82e5a28a0cb2112c3330516051406c835504490a7620184c28127051414580930132055c1aa80d925b602bc61685bf053e418c121971881330ccc0df828a81270a2c1998093013208960ab81bf80ee038409dc1ff213d0266406812b041e03bc0a2828b0666086c1aa803f014e036496d80af185a026414f81db04860d8c07180c1093204ec2c685a10b7641b42cd8153044a251c2ae8e50827715f440790828127038c2e980a9028a0a2c19980910c26024c2d0818b041617cc07092db015e0084616858d02ae456c2f390631fd23f2428d882513961c0c0958dcd037e1b0caca409389b63ce41fd84030bce0f7401083ab21fa0c2c1848a0f0276456c04991db08fa0022145c07101c209d619e8bcf028905760ae913484b30fe403b815f04af083484f42418302313a11ec7c5005108e66d580ff0912090c943422d8f862d6a043c193045a204408f8087027908b6115819387ce49e2043c193010e03ba0c9c6e70052209c09580e3045620443a084891b56174cb748156830704ac352812b1ba2034e40885d2814b177c048860301a63cb2026c0b12dea1af46db848900c601dc100829c804b08f4120822b045a029400b8239047a017c1458091032609d411c862b00be0134012817d0bce060c052823d0256180c74889cd1b2a271c46a89c913a21044077855d0c56052c06884470fe2038c0c583b31f6a182c86d863f1e3a0e5c12c8257198d009611c812b01de15740c982750c56060c2ef809101c6062c777895f12b62744624802484cf0d3c133428382a6178c0f84239845608e41168183067600b458582830d9e1af47b34283845a01346294241904e017a11cc7d100be08f441382390506060c19d802d16165b644f480a501a208f42238af90b5208ac4148afd1372157478d87f7160227244e589cd023e27446e68d950482182c143863f1f6a3ec466340a58306359405280de809b0134115426d84da)))) (q (q (q (ReplayFast.packedGroup 6 0x4e68ae843e824f0b9c03fc249012e1fc4383880f1d5a2034010809302d2049c134807f01121f544d58dcd019e04c63e18b47173a2b8cbd795df173101fe03b820d213e0c140d9829704ee01fc8e64127812e203c0b4809b1d5a20340108093024e08a4b474127812e203c02e80211d5a026c098880d0126049c04d816901125a3a093c6c900ee049c1008c26826322240ed412791221f0c13e40978492025c02e9139015e04c47568c0b22b630b40108093027201dc20e8091035a47ac987849b286201ec34289c9217e375a04bc249012d047681987f70c062daa04bc05d012e04c404881391d5a008404987f1023a126ca18873f02820c3c185835f228a1a14093843f23d61f0c4d180c324e6319a0a0c07703ba3e1a09cc13f026317cc2db8ead00ee16348cc84831a4d049e85f87d50f8609aa04bc0970492049a045c13901162d02093c0b1023b050409f40978042024c03b809701223ab4251811d104a04c411487d51346312404c81ca823b008404b8101812247ac0d086130f860c9a04bc05d0be616dc03b80b10042024c47e88251d5a128c0808127007608a43ea89a3112204743a4851b0a320b248c984dd091a025c2cd84a9016a4f8470b4101812600842f988fd1d5a128c412805d0b6e01dc058811d0e92146c28c8091232607dc3ea868d0562072c02184d3081204020fbc9a3189204e40e5411d84ca57f417d811c83bf268c624807b039506ee46b832280bb092402e40f58f8603d2061c5ff0c062de202ec05d08fa3e643f880b10376203c06181bb101e024402e8f990fe21c9c10780210126062c3ea89a3112201dc28b80e1035a029c779843f0f862d6c5b69165173106ee02e8f990fe21c9c107847d01620084049813f038e082c3ea89ab18de06ec187830b036a0d7c0538cf90122464c22587c3158a2d6c5d18549173906ee02e8f990fe21c9c09f81c7016f07dc03b405d80ba203c3f881df185a0084049880d1d5a083c0b687d5135a36544d188911356373401e8707012201dc8c981f9016e06ec21f82cf0bfe482c15497a3066e3c0c92441f980ee33e410680a706be427a0efc05d0fe22034756820f101e0084049818b0faa26ac4bb81df015e01dc07091992272029c8a28ef303f10896030874883f31f0cab541df841e062c3ea89ad193a030c04d81db8f86077a04cc1db044901763f88ead00ba30b40fc80c3013204fa0fccead03f2072a112cb4b1682282c5a641f980ba02440108093185a082c7568825041e1f544d18c49024e029c8c98cf925e240ca0edc1db16e22dcc88d8b2a83b7184c4f38fc925ee282c59b4159841e1f544d18c490272022a02ec05d0086008404987f1104a3ab40e381590395071e05785bb11e90566107820b0faa268c624808b012204e630993bc81172dc45898b730812435a03dcc5f13ce2daa02ecead004247ac75687f1027e329405880c30f76008403b8f8701c206b45228ef30f864a6a017d67d0fa90086049814500ba008403d83b307ba418c3f68ead0fd6179c045848301c6039409c8091101a203c0a9821f02d200bc03b81a3019e030406c81870256052c0ab8f13096e242431f89d10a9e165424681f88273418c3f680e501b2038c24183dd0bce1fac1f683b30ba603ac0a988250b6e01dc2c68303213e1e5c106827881d7100c981859081cb02bc112408b8152052c07780e501222034407812b041e054c2ae80e3043e062c01780c103e212648b2808b02b217946e9894713a20adc0c3817f0eb637344af8469088103962f385d3080603ac41280e525b602bc2dd858d1fd2534a072c0e3025603bc06c820b01223ce42a480b50182476c07240eb8bce174c201815301c6087c0c585911392273c4e888551fce036496d836100ee16640d6940a80f7008402e814500f617cc412880f0fe211f47cc812b0ba601dc383873301620f4c048851702ae08a48ad80e31cb60d4c3a780c1017b1c14aff84f080f701ec02e8021028a024c05e8ead056a02a4406812b185a03640a9818702961fc423e87070e6a1ccc058830f061606d41af904b043e055c114914522b60b64171842f0a9e179c16291ad1212242c4b68dcd0cae34dc23b874f0b1a1c140b384f10a8207e205ec021027e1c9c15a87f080f7017461680d90042051404980ef00f604ac05e85f3101e11f47cc85d301620c3c18580e3036a0d7c0ab80a7223e230c67c8c4901224ca406040bd985a3ab415a87f1027211f203dc0ef185a0364412880d0e4e054c0b685d30fe2061c2ef80910486180c0e8863b02ae257c4ad8031111a31240758d250ff6026c2f383fb1c810086124814500ba008403d80bd07ba179c4078029027a05142e986c3053902f675680bc8263071c9a440bd901e174c3618029027a02f4054880f0ba61b0c09e812b024e055caca8e77132a0fec4bf944721f9049e1af9056817b0a742f3407b904a0086014813d00ba054c03d92db015e00841b08c2d1d5a0a7c83180e3044a03bc0c580bd025604c406081bf01cb029c67c40bd8152179c0a9805d028a20342e9812701220a2c05a91db05c901ee0a98029027a05140a580d9030e01ec09580e507660f742f380e3043e05a40488ead01520e4413d815704525b1c78982d91216241416e88a1153e044c05e887a81cb01ec0958153028a03640c38029027a) (ReplayFast.packedGroup 6 0x22c3968f990e9e1bf437f9011052a1e5c34587c500f5005600a80328127004c935402f805e4d1c4e4402f8f8a00ba045d0330ff22d042018b2a80f72c2c2498af8805f2be45858b0314162c12007c80f104a00bc007801300f6051409985d30256037c0108083002e0304be0815680fb04f401484c280f7004c935802f001e004c11580130106005c3e2933c805f2094007802f03ca174c178807b0bce0014009802f01be051400781e50ba6009409982f100f6179c1da812b0456024403b89e727b2184c4e381e11ffe23540ab83970392467203dc0e30b76004c2f9822b1f321cb48c280910912279c4708148805f004c93585f300f6008403e8f5d002600940489193005e279a03ec72d1f32461403b918909120724330811f019901ee009926b002600940489193011600be4e48c91006600462d49684801f003c0a2813303ca174c071821901b1003e007801300424884017400f904a003c0f285d302660364105818d01c5003e0088091002617cc0108f9924d60ecc3968013004a082c01989a31892269446a800f1eba386c4f3874f1c462caa007c3b3004a082c01989ad193a003c4d78855134631248c284f70f8a42040a689e7020232240a08b40802300440484061938e25fc02ec0030f8a2c0c7b286f08023004c012820b0066268c624808b002100ce3e287d50e862c12017c7c527150086115801381260084009906307da0fbc2fb8ead00ba02bc072802f101a203c01992db06c2018405a922f041e062c3ea89a3112204e4048406186560cb421c9145033e08ec07e40338042024c00990630bee3ab402e80e5005e2034107880f03161f544d68d95134622445f689ab1b9a269446b809101a213dc1ee803313ea2c9c5a08b3f169a2d1453b8b0f241615747d796c302aa12540c48cc71cba0a1a019c0210126004c83185f71d5a0174072802f101a083c407818b0faa26ac4bb89a307ba0ecc01986e700f659dc05b806116260ff45954061912202442ff806107fa27b45889165057101ee0108ead245e024c00983b30042418c2fb8ead00ba0394017880d041e203c0c587d5135e215422a845307ba00cc4d1889117da024427b843f030a05fc905807b05b60b843e195bd092a2d6a03dc48d2c3e170c9244061812217fc4f88b37161a2ca416082b88067025c91780e5041e062c3ea89af10aa11544d68d95134622444d58dcd1922024427b843f0bfe482c0bf87c314122d6c5ce8b9b092a0544019402f8086024c010801320c617dc756805d01ca01840c5807b005e268c4488c4906c20f7404881df07f601f406180a716f23f2459540a79dd224e203ecb9708062cba017c02f00ed01ee00983dd1eba418c2fb805d01ca0084030818b1d5a024c04881cb00f6272464887d501c22912030c01320c617dc010805d01ca02bc75683ed07ba0ecc04985bb01c202440e380770b1a464c412803f1fd2018496d8361035a534c083832923d605dc1fd890f013101860538f5d00c21bf4381874f0f2e3bcc9c8937f02ca386c0bb890e80c347ac0ac85a904590176021802100ba203c756843f01ea024c010801320c63ab402e8091101a018440780eb02b605a43ea807d087e26b464e800f135e21546ca89a3112212c427b83b308b6464c156815d0bfe140c702863f046a0b7a0adc22905a2022203ec02100260ecc756805d101e024c03e40eb8026018402e880f02d2203475683b30042024c10787d5135e2154067836c80bb01740098ead07ba0ecc010809300861f0c0e58ac517162db40758b30805f00bc3ea820d0d1a3bca02ec0610026418c2fb815b090616dc02e80770b1a20943998303213e08340d8827882b720940098ead07ba0084980801320c63ab410784f707660084049820b0faa268c4d689af1892327442a800f012204040a6815b02822d4c4f38b408283114c0a0845482b71f544d18c491912072a0a6cabf13ce2b420a0c17b048104c624a86110b2904065dd89e716e5018603080131d5a0f740108091087e1f0c5b685ff064d02de9938b3680fb26bc42a807d087d025e3e192f280fb03d422a4061901e004c1ee8ead0202008202ed0630bee0fbc24185690fd6147c27a854300fa066c16540138492018400980af1d5a302c02e880d0452203c3f9830f036a30b4373802101261fc48c9841d0e0e1f543e189ab13462d1c5c58b19173a2b8c9548dcd18de22443058d37045e14d415b85a480bb092402e8013015e0c3c60580611d5a16fc61680210fe211f42c68077232602443838727035a04fc11487c3032e2d1c5d18b9d15c605341a98e5b24362e643a782c3098a1a2a009c24900c2008404987f108fa3e6438387270162025c40780b7061e0c2c1af822922b605a43ea9049134a26ac4d689af12d637346ca885500261f0c5628b4717162e745718575166102f63bf80bc824f13c438240b7816e018204bc06108fa02c43f887270e661c1c7cc8021027e01dc8c980910a2e05041e981af012e1f0c5a38ba3173a2b8c1a98b98812f01fc278826d03220534507816b1c2d01feaff82fc80c3017404b880d1d5a018412480af01ca08943f840618492025c756880d024e01fc185835f04520c3c17b815b101e008404987f100c244f40b48749228a1f5428d89ab0b1a464c6e6813104521f544d188910122059c4028e17016a)) (q (ReplayFast.packedGroup 6 0x2b2029c41d0106079c02940ad80de010c20e80551d7200cc4d18891012204747b0875322da2c74b938b70814705b4019406f80aa018402180070e5a1294346841d2532268c624806f0252121c1b786ff0e9e0474048406f823e018202ac06100aa02b4021841d004a086c0308007088e488401989ab134637344bb8c492be61abc05b92f125d6028c08c806f1a6502de03080b3a44209ca056c061014f1cb4003898f047204a2051cb03047a501a04cc7c5003501ce021933e80c35bec003822b07ce018461680990086028c11487c304d62b145cd8ae306b601ca051c0610143001c115835d0e89026603080070456171c1f3804301321f0c1358ac5014208a4571809706b62e6491985230fa902861158061000e540c1f381d10162090c23e4093812610a49614099800e0f9c6168060812f0d74049842901ee4e241794093a2b6543403f913c811b3dac003408b800e107c1eb83651446516c23692f104860b4c732817c80c30184115807b8326001a01bc007025200dc0c7406f8aba0882030c06f00c23ae411480430f862c641358b310faa268c62492331d2101beb7d806f00c23ae411480430f862e6c13580738faa268c62492331a6501be003807904550186115800707ce417a02ac00707ce342a021c829000d00b601489eb027900ae72e87708043559c060401d86be5bf200dcb032ee22bf2009c6c9040e2762008c2e907961ec2003c013004200440a2802d101a001c243808300361cb47cb836f131e1bfc3a797b90f0e20141cd801d02660ca419880c902bd007604181748037020c060812b005204f491082d702ad001e0088007004200b4406812b003600ac060872d003a03ba015c72d005500760a980e3043e44b44a389291b9611dc3308667175a033200dc01101de001c016880d025602440a9801301be0514014813d0036179c1da801d01821a643a88d15132a23544bf80610eca3a54379807b09ca138412f825d04c206142f2810f014204da00ec0130022051400d802d0052001c010880d0256007406f85e7076a054c077855d043e062c03b83eb003e1a340ab8de705b2267c0c3885501b23be484383fb0266083470b917f00aa465a00dc02d002204f401480ef000e203409581530036030434c833e8037001c0108011005a20340a28013003a18a40a9812b01de1574014827302ae18bc4cf885505c619ac00d80df0fe20e148c28453091201bc1fd8667035a45fc108401d804200b40088029000e054c406812b01de15740a2801318d601dc071821f0316007c0ab86b30c5e0b644cb8177030e274406c80ad012224e42ca80b5091a00740f7402d804200b40039579027d00b600885d3000e054c00980df028a0084016872d027e010c2f383b50806024469289c711aa0e5c12a87030dfe54343dc8661091213c2021c0070022054c2e9802d0122180c010813f00e6030439680ef0026038c0c5849922ca2f644e883fb1392047400a953d1cc61d3c8c283e11d5e07643678e6a805b00442e98145005a179c201801301be0ed409e800702a6038c10f85911392271c4e689d111aa36540e6839704ba09840518090805b00442e98007027e01cc07780070022030409e816f02a5004600980110f8a00b2015c77f0dfe5af408190110d7a221c0158444803f1af42c4401180861f1400380210022004c39b836915fa022c00f8091049e2c0434e87d513462244528408b8f8a022a039c0210d6e1cdc7dd89630106001c0098357230a1fc4121846101fe0a64149825305f6381c14880728117008404180110d6e1cdc6d289630026001c00f8b0b15ee2bf41b4808b15e6100c0488c5f139232446cf884715a5022e0108083000e004c1ab91850fe2090c2fc85870b1603fc9c58135021501ee0a58029027a1d4406e406182265422017c3ff20290076b52820d2e8d006e0168333004a0d240468d90802b1fec1fd8544802304fc003c80f104a001a007cb0315ee2be458086132375001e00785f30026001c2db80770042121c2c6947f00220b34bf9947500c646242b481ad24ca4d6c19093e08023001c2db85f30042121c2c69221010601dc007801302be3e7c059909f028e06c47cc87f1075e1c1c00881450ba604ac06f80c102ae02ec2f34011812249ac0308098800f003c0098007028a174c09580df01c6024403b86130022179c1da84031f923ffc4e3815711aa07fc1cb825503660724115401180ee0244071801301be04ac0778145001e17cc00a89c9139e354c42a822b002216ec00d815702e21acc171801d018203343ac8499049a23ec1a98677016a04f438381e1022e0cc200ec07719f2083403d83852312114c32e83fb0249004607180ef001e004c12c80110181005630990332a7a1b0a008c20b0039001e00780130042024403b9193002a00bc049808b13923244008836b03fe07241968329036603249f782c7000d022e045861301321d3c95f872d0dfa4044696402f802a16ec8c98021001e17cc009801b0022268c624802f24d501ee32c97f2803701dc1b581ff03920ca48c493ab00365fcc32c824a8023075c0089270805f024430985bb00ee0e844f3903300560fec3a7868b1c2e0ca48cb91cb0a8e03c43274015812200840078013002a0244009825906fe1cb40174015a4d6004c10580151346312401085f30132) (ReplayFast.packedGroup 6 0xcc0438073001e00e4023856300261a7c08180611a3e03741a6805e8207017c01c856300261a7c3cc82031b76005401480dd055e30746cf8f691356268c336892912ee31240228c7901ea1402043c05f0f8200e404380430d2e0344019800f008e040c02b80751e6632644e481ed1922004c085d2211a6204260148ce70089040e02f80470f8200cc04880870072010c34b866d008a005499485ad26a502a601b86030fee272464881090fa9021e418805f0f82011c1f28013012200cc0078039006e180c04380571e62355c748408780be1f040198091006e180c01c804707ca004c34f80a902061f5469e8086821303f4072410780be0d7475e829b020b017c244872f0e01040e02f835d1d7a5a9a080c23115d103fe1f9805e81fb017c1b982b281f70bdc02f40f9915203ea078c41501e103de72e8e4e81eb187420a87fa81e701cc4f3801481e318643fd40ed980e449c435400180020a02075c001260d039600082be8033000400c4035800200d206fc0010ad9037600093e481a700049d040d1800252a2064c0013059031e0008e308187000418d40bb80025f1a05bc0011ea102b60009292815700049ee40a980020aaa053c00125010296000967081470004a2b40a18002523a04cc0010549025e00095728127000499d408d80024f5a045c001255d011e000804680970004025408780024c2203dc001258901e600092de80eb000497e407380024be202fc00100bd01be00090ae80cb000450e400d80020032030c00117650176000810480af00045914055800203e2029c00116a1013e00080f2808b0004567404380022ee201cc001175500de0008b94806700045e0402980022d9200ac00116ed004e0008aec801f000459d40078c2639f2002c11b0003001c4148007002a00cc413800f00f6036476580150066001c0148827001e174c03c85e7000204cc74889c911d6004c208815706862fec0024029802a3ab40198091006e04f405481530ba6180c022812b007234ca00ac007102200dc0a9801302ae000409980070ba608ac01488270e5a1294048812b0d1a180c00a85e71d22047c4e480c11aa66012014c22b006e174c0a9801302ae00040998007088e00a409e804502561b0c12889c91396354c6e68bd11bc60e1a00ac091000e0f5c3f880150bbe090c4e381bb25d900de0038827001d0006003882700010096350838e800300947568000804b001c408800f01c6003c2e98025027a00a436181530256053c6e14025801e174c000801302ae04ac003872d01c6087c04880250bce000c08f84a5015a030434689d50eb24ca437f950d1392271c3ca8d5311ae0a9c7f595552842177408a811300810096000872d000e0f5c20f85448003001c408800f0152054c09585d3000204f401c8dc301c5000600785d30456004c00385c707ce02a4114812b004a03043ac80e3000e0f9c0a9801302ae18243fb89c913a2354ca088feb2aaa508493c809102d2036400089f28027001c4138007001e034c009800f01c6029c09e922101de00dc13980c0806f003c09588fb1e4e010c0a940138142003c00980330ba5004e007812b002604f405480e30086013c0a94013801e001c069800f002600dc060812b000e1d6402982eb0455014e00388290266038c0b480d9017e136c04840378252001a009c043006e00cc00785d3000e0d9407180130316023404883fb23d202d479c4037801e001c069800f0152010c01b813d02a6038c095804f9b8600e64e3897f00065fd201bc0370d92003c099804302a6001c01985d3009e0bac01c808705aa0cd45f4806305da071403a8316809f038c0b480d9017e024407184db1e721d3c1fd84111196179a01bc00f0086087c0a980a9000e03bc01b8183027900de02780370455013e0218033001e174c077813302a60364115800f0256001c0c7807900ae0292022c827000d003e0038811001d00ce408800680370dcc0ca80ab020d003e0078ead0035003e00781ca804b0d740498096803749ac007c0611d5a024491c804f01a2010c00380250626003c99f860300061f144f48b031eca006c4e489c713a2235c4bf80450bba01742f28109043a240c442841d15f22bcc26d8f6d0226031a007c061000e013c012800f00861cb425280ad083a1a344ea865d0e061bfca868aa50e9e10a408e89c9138e274464888d70faa01140fa811f0bbe2bf457c812901da27ec2df8d40804b003c02180250f8a2b4c00d86b11392324420e9298804b003c0308043000e1cb4252841d0d1a4a644d18c49023a1d3c37f89d51f2e121c08f8128801f018401280a724420fe43e2800e804b009403080a72442010c03987c500362bdc4e485af192200ca027c0611d5a48e40308ead012201bc0308043000e013c9f88053009e4fc4037804302da00cc4d18c490131013e039860300de015403086510086001c3ef9221216e00f43fb89c9138e272c648897f1b9a028c04582a100ca1f1402e89e91606013c580406586ca1af41028064811701bc030922100aa010c003890307f238ccb41808a80df0244030872d014e3ab405689d50dfe1d3c00384a50d1a4fc4021806f0c061fdc3e289c90512375a056c0071f2e122462b82b51f3101be0308ead00e501560308ead2472018475680551d720184021800700de107402980331896))) (q (q (ReplayFast.packedGroup 6 0xa2052c0a3008d02263bf806a80cf122408b401780920224b418017014a040202cc0b502a9012605688190f82003c0238049015a016400c815f007214bc35b843300ce3d5439c81590239057e05680910f82005401b85ff083a003c02380490026016400c80570d3e07b4a2c805f80a200a200ec01d00bd035e06b805e809b013402f409f813e017a033c06700bd03ee157805e804f03ec013415d98d2017a0adc41b00bd0566276805e82ab5bf402f41519a62017a06ac0fb01a9053eb45805e829b0a6c02f4149a146017a0a3d12300bd05060e0805e827f142402f413b8576017a09cc3e500bd04de941805e826b0c3402f4131b02a017a097d10100bd025607d8094825b5bd402f41298412017a093d56f00bd04969fb805e823f4e6c02f411da59e017a08dc1a700bd045e84c805e821b43fc02f4109a9ba017a07ccebd00bd03de716805e81eb36dc02f40f386ba017a058c0b100bd02be057805e81e30c2402f40eb81f6070a06fc30f00bd03161e8805e81870c0402f40b7839e017a05ac37700bd02b60078047012e017c04887c10066011c0088039021200a400a80dd0b522f6433680ac812f017c057896321320c52049c05f042a2e22024c05f06ee024a007c049001e025c02f800f06660acc02340a58d2e475a04bc7c10045020602f85f10b6e020c2b482c900ee3a7c0e793db250501be02f819903c50126024800f01c21f0401a4049801e0ccc0244065821a25ca024c1bf00bd00d602b83470089008e009835b0089006e029834100ad00460dc805e801f1f0400780650022006c0488047002a046c01485a90102010c35787d5134626b44d78bed1122365442a803500ae04c4011805300de03ac6838d0503c20114062804900260b8c84381e9025e0edc4358d8910be178484e404980be1af4b7a81d5044e0bd4b70402380be111c01a8057005216a402186af0faa26b46ca8c9d134622445f689ab1b9a0244966801300460184024862b01fa01145fd80bf0c4e00c42078eb5018603a4435812d01f101260218065006e02ecb9385ff1f6a182c07b975f1e3a14aa011c057005216a402186af0faa268c4488bed1356373404887f30cd61b9c067881d0e0e00dc05d920b0c16008c07b84950ee100d607d805f005216a402186af0faa268c44889ab18de3734048866b062600740138049014a19b401485a90a6a004c021805305c61abc02280350c4e00c418881a51fe24092040c7c10236006c0488011008e14bc0f08097103601bc47788a70101025e02f8015005216a4048801d0026367c4d188910103206406f407580be5bd4177809680e7020c023406d80be00542d68c2d0089012602f809118fa207405a915d006d006e3e0800f0066006c021811b00521abc0398075009200542d4976a8093015c3578033002a16a43ea89a5134623546248bed2206104c07a90d710ea3bdc432806d11362344024407380be011c3e0801b0086046c01486af0066003c008866b062600740098091010a014c0398081055e367a040c2e30d5e268c6248413191203c462f806d118226ac6488c6f0d0e0202042c05f0066005415786130faa268c6248891281a1fea024c0850352098c13f80492a4d006e3e080330022011c35b811b0052024408e805700ea006c02f87c100a6003c00a80f30b520a2c05f89c9008a32446988d9f0025006e01480b7002600fc35a86b700f2258c08b80631346006c3ea411d99f2004208dc0470106004208cc76b0ff1045e6248c5f106200da08ac25700ed025e02f801d2dea36dc69880970a3600f4031804d0546027a081c70100bd033eb5e877f0dfe11148088886816f017c35b97008037017c2d0801b041102ae02f896307c61adc03c806301620c52050c0cf00bd021e02f86bb0efe0af47358d8f0d061e5c254812680f355b402f40118f8200e400880dd0052028402280150b5a021c021869719ce2a644d580bf125225dc02b8079008e0114081810b02f2004a008c7c1014200540088087016e011440e8053008600e434b85ad0faa26ac4bb8dcd0b6e011c9108487002600ec08580c9015638d4829410b80be080c38040a1810e1f0402180390d2e02dc008881d002a042401485a90faa268c5f6804700be34c433680a082130144023410380ee017c1af813a816f021c00887c1016e0114072804f0072010c34b87d51346224401b809102061cec02b410380be00dc0488c7d016a457400a40b7810e013c02f8087008e34c402880cd016d014602f8487015e16fc2c680770e02014489140b780be0dcc2664087816e1f040438013006e00e40488103005216bc6cf89a31122459400a410380be0d3402340878f8200dc04380e101ca011c367804500a6003c048810300ae58c400a40e181c2017a081c46f00bd02de40c8010814719b402f4093a41a017a043c81b0023017c02380870f8200e4007803300e6028c068804301261a5c4d889c91396273c6a98c911b9a2154b6d86710216010c34b805300ca004c052905323f60b8c0f591150a4a12cc1dc8ced0021028e02f87c10072021c023810301461a7434f802900260dc4b7f80b68147017c3e0810300ae00cc0438073001e00e402380a30116018470d8e71098627240098707192234c411f81088147017c08187c1010e011c1018c691b76028a081c05f0f82) (ReplayFast.packedGroup 6 0x38c01b80ef103a001c0078283001500de00380910266001c00780e3006e01440a9821f01b205a40888d388073003c0058007004a024406080f3103a04fc0a985e3008e03fc0718c3503e2084c0778109024a0122012c009000e002c00780c10ba6012c3ac802501de1a6401c81330082074c09e803d01ee00ec0ab403d800e002c0998759007a179a020c00b000e00e409980910182009407786990ba61d6402580ff02ae07b46c080e28073001c01280c1003e001c077803901c500f620884c28073001c007800b027a000c90a40258012001c005800f0182174c3ac804b004a04cc01c81d3027a48840ab8217007701947884039800e00140258037890e16dc014c103029e41cc80080b10b1900960038005009603cc91080510b6e03e401d814d0ad20b242f88077016e3a7c9ed8136803f001c083804a800b0024002400b8012001c0954009804a2064003804700121adc0718091003e051404180ef0ba6184c014813324ce272447589d1001603640a8809704ea3bcc65385e68053011c00486b70051009600480470106009404887772dca1234003800f02a6038c10f818b02221652014c08319f1009602e801f801202ac023401d801e0eec1ba4013800e126425d8923125a224418f8cbd0082173423a400980122064003800f0026051404880c102a6178c02380e3043e096c4a1895d22ca03bc0288007043e054c06c81691abd00560088007002a139476f810f10ee0e7404e81aa802b176c1ca86f48027206c004c00f000e004c04880470ba6030402f8157002a0024111815306e2050c0774015800e004c023805f02ae02442e980c10e4a36ec07786a101c6184c00a874f109d0056392806a8027001c2f380470ba6030400e8015028a36d44e48d53003e004c071401f800e174c201807c802b003c003801d0122011c2e980c1027200540ab80e3027a088c0a9837101fa03bc1058024803b001c2f38091008e174c06080090e4a05746dd815701de00540a2840301c612644f38bd91392082c47580a303e5005600380470e4a36ec04885d3018220c4003800f01c6184c077812102a5004e003872502ba36ec0ab8a5301dd0046003814a801f0154003c0070f82003c02180990d620044009400f808e1f0400a8007001e020c02f80290d6a004a008c00f175a005409680f50a3604740088083007a013200ac047000e003c3e080390d2e1a7c021805f0025001e00887c1008a001c023800f002a020c8c98077002e00a400f80b70032004c02b80bf003a05840b18134803b001c023800f002a464c00887c1008a005c00c8057017e01dc041801f002600a40628163028d005e03b80b701121cbc02c9072802b1f0400a87c1003a00dc0648017001e001c00c80570022011402983590072011c8af80bf1b3a2a640099221005100de3e08015008e003c00b801d00be00dc08b84890f8200e4003801900ae004c0f68011007601142d680bf2c5241b4014848d0d9a55a200ec0110f82011400b80530072003c0038047040600548af89a31122007402b90b3005201262438102803b042c0338032802f1f0401c800f000e011c21280f7002e05240098255003a018400c80c900ae35740ce8972806f003c0238007003200d608d80b700ed00ce21891168047041408b401d884a006e0629116802f206c003c7c10022006c01a8057008e005c09480330faa268c4488011008a0054003809080371f040238017010600a4008812900660114328801d0122006c009802300c200c401b80530faa26ac4d18dcd18de31240248f09116601b402180d3018e5b546a181a501d501b601b87c1002e006c0308011008e007401181290faa268c624800f012200cc02980491e1221fc4d68c9d135631bc0418029008a004c01886b712c601e408b8063024602c404a80df036a08dc00a844d13cd00de3e08011002e011c00e80230122020c0424017802e003400b87c100a600e40198047001e017c01b805700da003c02f8092806f024400887c1008a005c0298359007200cc023807b00c200dc1b880290b6a0e3c8c940378f8200cc00880e5006e1f5462597b480f702443e08047002e014c01c8033002201141018dbb002a037407d915f0c263c32036c061258e01ea00bc7c10022011c00780f70046004c01c8033008a194403f80d1012201b402b81ed002e018403d80a712e625ec4bb86190c2e25fc46688f11356272c0768003011a22cc18e86f701aa036c119406d808e1f04019807f01a2004400780f700460244054803b018a00e40868107029a018400a806d01020e3c014407f8f820044023800f01ee008c019809100fe029404588310151029600780f7012501fe04887c10022011c00780f7004600cc08688310e8e02a43a7806b0115017e5d686cf01ae286c3a380598162047200bc00f01ee024c0078017018a004409b80f3083e479c1cd8a0f065d012620581188037003c008807704e2083412b807f286e030c7d14017884209bc0a4401180921f0402180110132005c3588059002500463e0800f008e004402480530036017c01c80ad1356373402c80430026379c057805100ee051c01480b7022e02ec244813a80bf006c3e08015008e029402b80e100264cdc02f40ad808e003c38380af00ee056c0a3401b8f8200540238011014a006c3ea80510b52)) (q (ReplayFast.packedGroup 5 0x743aa8757152e0eec43085e9021e060400a8398801b2074002c009001a002400b80070026006c00e800b008e00b407180f702ae111c00281330ba61b0c041811f01de036409486b3051a395401880bf0686130c28a806908322604432888d115a03a427e80e6803b005c003813c8037005c00780090489005e0098047003a005c003800b0ba6006c0a2801f03ca008c13a815705c6038c048813324ce273c42a8453076600d4023401f8026002400e80470106009403b8173024d006e00380130122007c09980e3003a011c08f80d9025202fc79c83fb003500760098007001e008400580470046055c37385e7005a1fcc048808701de1acc0138033028a00bc09982751bb22424483890b11d623546e6801d0c5e34dc2a9802a805f00240038013001e00b40488047010e00043bf91f9005e1cbc2f38033028a0eec0118157014601dc06c80cb017a385c12a83fb1f3600da017c013008e00b4043877f2d7a00bc80884708067004c0038009008e00b40438091103a0002013c013008e00b404380230e0e009c067402f8026011c01680870046033a016c00b001e001c2f380470046055c2e98005026600b40a2827507760b8c6ec90f7121209544758c8703c204bc03b402d800e174c2f38005026602440038013008e008c0ab80fd01b204a451980e2800b00240068023000a00a401f801301e601bc08a402980e6004a012ccf90025008e00980b3008d00863358013800e002c023801302660304011813d0ea200840ab922102a203bc06c869901c6082c05f805a8043003c0048007001604f40e980130266009401081448047002400780070026009401181bd0126011a011c007008e004c0128bad02a20364038922101de038c01485e70046027c07880b1026204148398063048e071403b4029800e0304012814500264ce40994013808e00b40098019004600ca009c009000e003c0058025028a179c1dd8091018200a40778699008e01dc05081a3016e038c0ab80a3019a126406c820b0cc619941aa80310e0e11dc7d48925124624b44db889110aa5cf4615859b005e02e4009402d804a00b201bc00700163b5c0a2402d80120032014c00b000e011c0128145018205042438157042e0b8c01b80390b6e00a409e8285005900e6004804e806f1c1c0814025800e03040128037027a011c01c803d0016001c01d800e807b0024003800b001e04cc09e875103a648840ab821700ca357201cc00f0016001c01b813d004a030401c803b84ce03ba01cc025103a002c0038009001e030402380250282085c09f81e1006e02440a9821f011e07f201bc007004a02440608039008e) (q (ReplayFast.packedGroup 3 0x1acc03a8156801b024400b80130012001c00d801d001e002c2f38029008e038c000800300ea055c006814505c6008c008851529024d2a008c0090026005c00e800f0036002c00383bb0052011c03a815701de1d543ab886f152e22fc0108011003e1f9cb778995137a26d44e081330c5e260c47988d30146156400a80d880230244007801108fd008600780090026005c00e801b000e00840058029008e01d40ab82e3077603bc12e90f70dea04cc4c089870146231c14780d9036e0d5401881fb1a85008e00780910776044c30a840105f1007e0078091003a006c4db88d712fe5d4c3f340158016004400780910036) (ReplayFast.packedGroup 2 0x5c0488009000a001c009801d0036011c01480ef0016003400c8133000601d403b80e30002055c05b881d023609d408b8489027603640948161017e00c409a809b11ce039c0f0888b025e25fc12a86f48017005c004800b0026001c01480ef008e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477948 : (runProg 6 (evenMask 217) (s2477948,get4 s2477948 0) p2477948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  intro h58 h105 h106 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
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
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2477948 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3237 u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,(R Z3921 u109 109),Z928,Z928⟩,Z1537,Z2384⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3413,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z3988,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1718 u42 42),Z2639⟩,⟨⟨Z576,Z3611,Z576,Z576⟩,⟨Z1306,Z4057,Z1306,Z1306⟩,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨Z751,Z3805,Z751,Z751⟩,⟨Z1420,(R Z4135 u109 109),Z1420,Z1420⟩,(R u106 (R u105 Z2148 105) 106),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3302 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3937,Z957,Z957⟩,Z1562,Z2418⟩,⟨⟨Z427,Z3460,Z427,Z427⟩,⟨(R u70 Z1102 70),Z4006,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,Z2657⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3651,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4074,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1958,Z2778⟩,⟨⟨Z790,Z3854,Z790,Z790⟩,⟨Z1456,Z4151,Z1456,Z1456⟩,Z2223,Z2869⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z991,Z3954,Z991,Z991⟩,Z1584,(R Z2461 u64 64)⟩,⟨⟨Z487,Z3505,Z487,Z487⟩,⟨(R u71 Z1144 71),(R Z4023 u109 109),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,Z2679⟩,⟨⟨(R u70 Z670 70),Z3716,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1382,(R Z4092 u107 107),Z1382,Z1382⟩,(R u71 Z1997 71),Z2796⟩,⟨⟨Z860,Z3879,Z860,Z860⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,(R u106 Z2265 106),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z3972,Z1022,Z1022⟩,(R u128 Z1622 128),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z548,Z3563,Z548,Z548⟩,⟨Z1178,Z4040,Z1178,Z1178⟩,Z1860,Z2696⟩,⟨⟨(R u71 Z714 71),Z3761,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4109,Z1404,Z1404⟩,Z2034,Z2815⟩,⟨⟨Z898,Z3903,Z898,Z898⟩,Z1517,Z2331,(R u58 Z3176 58)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z3263 u123 123) u125 125),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z935,Z3925,Z935,Z935⟩,Z1541,Z2388⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3432,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z3992,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u106 Z1736 106),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,⟨(R (R Z1317 u89 89) u122 122),Z4061,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2754⟩,⟨⟨Z760,Z3813,Z760,Z760⟩,⟨Z1426,(R Z4139 u109 109),Z1426,Z1426⟩,(R u106 Z2158 106),Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3306 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z3942,Z961,Z961⟩,Z1566,(R (R Z2434 u107 107) u109 109)⟩,⟨⟨(R Z447 u42 42),Z3469,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u7 Z1113 7),Z4010,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,Z2661⟩,⟨⟨(R u6 Z641 6),Z3656,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4078,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2782⟩,⟨⟨(R u1 Z804 1),Z3861,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4155,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2231,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,(R Z3960 u107 107),Z998,Z998⟩,Z1588,(R u128 Z2477 128)⟩,⟨⟨Z506,Z3512,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1833,Z2683⟩,⟨⟨(R u70 Z677 70),Z3722,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z4096,Z1386,Z1386⟩,(R u71 Z2003 71),Z2802⟩,⟨⟨Z875,Z3883,Z875,Z875⟩,Z1496,Z2269,(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z3976,Z1039,Z1039⟩,(R u128 Z1629 128),(R Z2593 u122 122)⟩,⟨⟨Z552,Z3574,Z552,Z552⟩,⟨Z1189,Z4044,Z1189,Z1189⟩,(R Z1875 u5 5),Z2703⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,(R (R Z4123 u107 107) u109 109),Z1408,Z1408⟩,Z2048,Z2820⟩,⟨⟨Z903,Z3907,Z903,Z903⟩,Z1522,Z2339,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3294 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,Z3929,Z945,Z945⟩,Z1547,Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3437,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z3998 u109 109),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2649⟩,⟨⟨Z593,Z3620,Z593,Z593⟩,⟨(R Z1321 u122 122),Z4065,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),Z2758⟩,⟨⟨Z769,Z3825,Z769,Z769⟩,⟨Z1431,Z4143,Z1431,Z1431⟩,Z2177,Z2855⟩⟩,⟨⟨⟨Z161,(R u128 Z3310 128),Z161,Z161⟩,⟨Z974,Z3946,Z974,Z974⟩,Z1573,Z2446⟩,⟨⟨(R u106 Z466 106),Z3486,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1122 7),Z4014,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2665⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4083,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2786⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4159,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2241,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3335,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z3964,Z1002,Z1002⟩,Z1608,Z2541⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,Z1842,Z2687⟩,⟨⟨(R u7 Z688 7),Z3737,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1390,Z4100,Z1390,Z1390⟩,Z2016,Z2807⟩,⟨⟨Z882,Z3895,Z882,Z882⟩,Z1508,Z2285,(R u58 Z3067 58)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3386,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z3980,Z1048,Z1048⟩,(R u1 Z1647 1),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z559,Z3579,Z559,Z559⟩,⟨Z1210,Z4048,Z1210,Z1210⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,(R Z4127 u107 107),Z1412,Z1412⟩,Z2059,Z2832⟩,⟨⟨Z911,Z3911,Z911,Z911⟩,Z1528,(R u106 Z2366 106),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3298 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3933,Z950,Z950⟩,Z1553,Z2398⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3445,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1095 70),Z4002,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2653⟩,⟨⟨(R Z602 u5 5),Z3633,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4070,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,⟨(R (R Z1451 u25 25) u61 61),Z4147,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R Z2193 u41 41) u59 59),Z2859⟩⟩,⟨⟨⟨Z187,(R u128 Z3314 128),Z187,Z187⟩,⟨Z978,Z3950,Z978,Z978⟩,Z1579,(R Z2456 u64 64)⟩,⟨⟨Z478,Z3495,Z478,Z478⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1821,Z2675⟩,⟨⟨(R u70 Z661 70),Z3686,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,(R u71 Z1988 71),Z2791⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,⟨Z1484,Z4163,Z1484,Z1484⟩,(R u106 Z2261 106),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3351,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1009,Z3968,Z1009,Z1009⟩,(R Z1612 u64 64),Z2579⟩,⟨⟨Z535,Z3539,Z535,Z535⟩,⟨Z1170,Z4035,Z1170,Z1170⟩,Z1849,Z2691⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1394,Z4105,Z1394,Z1394⟩,Z2023,Z2811⟩,⟨⟨Z892,Z3899,Z892,Z892⟩,Z1512,(R Z2300 u61 61),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3403,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3984,Z1057,Z1057⟩,Z1694,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z565,Z3595,Z565,Z565⟩,⟨Z1286,(R Z4053 u107 107),Z1286,Z1286⟩,(R u6 Z1909 6),Z2729⟩,⟨⟨Z743,Z3791,Z743,Z743⟩,⟨Z1416,(R Z4131 u107 107),Z1416,Z1416⟩,Z2063,Z2838⟩,⟨⟨Z921,Z3915,Z921,Z921⟩,Z1533,(R u106 Z2374 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3245 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,(R Z3922 u109 109),Z929,Z929⟩,Z1538,Z2385⟩,⟨⟨Z315,Z3415,Z315,Z315⟩,⟨(R u6 Z1069 6),Z3989,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u106 Z1730 106),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z577,Z3613,Z577,Z577⟩,⟨Z1307,Z4058,Z1307,Z1307⟩,(R u6 Z1920 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z752,Z3806,Z752,Z752⟩,⟨Z1421,(R Z4136 u109 109),Z1421,Z1421⟩,(R u106 (R u105 Z2150 105) 106),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3303 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z3938,Z958,Z958⟩,Z1563,(R (R Z2429 u107 107) u109 109)⟩,⟨⟨Z433,Z3462,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4007,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1768,Z2658⟩,⟨⟨Z633,Z3652,Z633,Z633⟩,⟨Z1353,Z4075,Z1353,Z1353⟩,(R u7 Z1962 7),Z2779⟩,⟨⟨Z792,Z3858,Z792,Z792⟩,⟨Z1457,Z4152,Z1457,Z1457⟩,Z2228,Z2872⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,Z3955,Z992,Z992⟩,Z1585,(R u128 Z2471 128)⟩,⟨⟨Z490,Z3508,Z490,Z490⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,Z2680⟩,⟨⟨(R u70 Z673 70),Z3718,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1383,(R Z4093 u109 109),Z1383,Z1383⟩,(R u71 Z1999 71),Z2797⟩,⟨⟨Z870,Z3880,Z870,Z870⟩,Z1492,Z2266,(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3973,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1623 128),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z549,Z3564,Z549,Z549⟩,⟨Z1181,Z4041,Z1181,Z1181⟩,Z1866,Z2698⟩,⟨⟨(R u71 Z717 71),Z3762,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1405,Z4110,Z1405,Z1405⟩,Z2035,Z2817⟩,⟨⟨Z899,Z3904,Z899,Z899⟩,Z1518,Z2332,(R u58 Z3177 58)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3291 128),Z35,Z35⟩,⟨Z937,Z3926,Z937,Z937⟩,Z1543,Z2389⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3433,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),(R Z3995 u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1742 u97 97),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z581,Z3617,Z581,Z581⟩,⟨(R (R Z1318 u89 89) u122 122),Z4062,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2755⟩,⟨⟨Z761,Z3816,Z761,Z761⟩,⟨Z1427,Z4140,Z1427,Z1427⟩,(R u106 Z2161 106),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3307 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,Z3943,Z964,Z964⟩,Z1567,Z2435⟩,⟨⟨Z459,Z3470,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4011,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1794 u97 97) u107 107),Z2662⟩,⟨⟨(R u6 Z642 6),Z3658,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4080 u107 107),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2783⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3862,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4156,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2232,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,(R Z3961 u109 109),Z999,Z999⟩,Z1589,(R u128 Z2478 128)⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z3514,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,Z2684⟩,⟨⟨(R u70 Z679 70),Z3724,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,Z4097,Z1387,Z1387⟩,(R u71 Z2004 71),Z2803⟩,⟨⟨Z876,Z3884,Z876,Z876⟩,Z1497,(R Z2274 u107 107),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z3977,Z1041,Z1041⟩,(R u128 Z1633 128),Z2594⟩,⟨⟨Z553,Z3575,Z553,Z553⟩,⟨Z1194,Z4045,Z1194,Z1194⟩,(R Z1876 u5 5),Z2704⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,(R Z4124 u107 107),Z1409,Z1409⟩,Z2049,Z2821⟩,⟨⟨Z905,Z3908,Z905,Z905⟩,Z1523,Z2343,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3295 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z3930,Z947,Z947⟩,Z1549,Z2394⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3439,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z3999,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2650⟩,⟨⟨Z596,Z3623,Z596,Z596⟩,⟨Z1322,(R Z4067 u107 107),Z1322,Z1322⟩,(R u70 Z1940 70),Z2759⟩,⟨⟨Z771,Z3826,Z771,Z771⟩,⟨Z1436,Z4144,Z1436,Z1436⟩,Z2188,Z2856⟩⟩,⟨⟨⟨Z162,(R u128 Z3311 128),Z162,Z162⟩,⟨Z975,Z3947,Z975,Z975⟩,Z1575,Z2448⟩,⟨⟨(R Z468 u73 73),Z3488,(R Z468 u73 73),(R Z468 u73 73)⟩,⟨(R u7 Z1124 7),Z4015,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1804,Z2666⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1375,Z4084,Z1375,Z1375⟩,(R u7 Z1977 7),Z2787⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3868,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,Z4160,Z1481,Z1481⟩,Z2242,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3337,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z3965,Z1003,Z1003⟩,(R Z1609 u64 64),(R u58 Z2559 58)⟩,⟨⟨Z529,Z3527,Z529,Z529⟩,⟨Z1163,Z4032,Z1163,Z1163⟩,Z1846,Z2688⟩,⟨⟨(R u7 Z691 7),Z3739,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1391,Z4101,Z1391,Z1391⟩,Z2017,Z2808⟩,⟨⟨Z884,Z3896,Z884,Z884⟩,Z1509,Z2291,(R u58 Z3068 58)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3388,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z561,Z3589,Z561,Z561⟩,⟨Z1212,Z4049,Z1212,Z1212⟩,(R (R (R Z1903 u69 69) u97 97) u109 109),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1413,(R Z4128 u107 107),Z1413,Z1413⟩,Z2060,Z2833⟩,⟨⟨Z913,Z3912,Z913,Z913⟩,Z1529,(R u106 Z2367 106),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3299 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3934,Z951,Z951⟩,Z1555,Z2399⟩,⟨⟨Z421,Z3446,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4003,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1757,Z2654⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R (R Z1345 u25 25) u59 59),Z4071,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1950 70),Z2766⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,⟨(R Z1452 u61 61),Z4148,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2194 u41 41) u59 59),Z2860⟩⟩,⟨⟨⟨Z188,(R u128 Z3315 128),Z188,Z188⟩,⟨Z980,Z3951,Z980,Z980⟩,Z1581,(R Z2458 u64 64)⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,⟨Z1132,Z4019,Z1132,Z1132⟩,Z1823,Z2676⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,(R u71 Z1991 71),Z2792⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,⟨Z1485,Z4164,Z1485,Z1485⟩,(R u106 Z2262 106),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3352,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1011,Z3969,Z1011,Z1011⟩,(R Z1613 u64 64),Z2580⟩,⟨⟨Z536,Z3545,Z536,Z536⟩,⟨Z1172,Z4036,Z1172,Z1172⟩,Z1850,Z2693⟩,⟨⟨(R u7 Z703 7),Z3758,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4106,Z1395,Z1395⟩,Z2025,Z2812⟩,⟨⟨Z894,Z3900,Z894,Z894⟩,Z1513,(R (R Z2301 u41 41) u61 61),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3405,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3985,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,Z2626⟩,⟨⟨Z567,Z3596,Z567,Z567⟩,⟨(R u58 Z1287 58),(R Z4054 u109 109),(R u58 Z1287 58),(R u58 Z1287 58)⟩,(R u6 Z1912 6),Z2730⟩,⟨⟨Z745,Z3792,Z745,Z745⟩,⟨Z1417,(R Z4132 u109 109),Z1417,Z1417⟩,(R u106 (R u105 Z2144 105) 106),Z2839⟩,⟨⟨Z924,Z3916,Z924,Z924⟩,Z1534,(R Z2379 u109 109),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3246 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3923,Z931,Z931⟩,Z1539,Z2386⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z3990,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z578,Z3614,Z578,Z578⟩,⟨Z1309,Z4059,Z1309,Z1309⟩,(R u6 Z1921 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z755,Z3808,Z755,Z755⟩,⟨Z1422,(R Z4137 u109 109),Z1422,Z1422⟩,(R u106 (R u105 Z2152 105) 106),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3304 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z959,Z3940,Z959,Z959⟩,Z1564,(R (R Z2430 u107 107) u109 109)⟩,⟨⟨(R Z443 u42 42),Z3465,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1105,Z4008,Z1105,Z1105⟩,Z1769,Z2659⟩,⟨⟨(R u6 Z635 6),Z3653,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1356,Z4076,Z1356,Z1356⟩,(R u7 Z1965 7),Z2780⟩,⟨⟨(R u1 Z795 1),Z3859,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1462,Z4153,Z1462,Z1462⟩,Z2229,Z2875⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,Z3956,Z993,Z993⟩,Z1586,(R u128 Z2475 128)⟩,⟨⟨Z493,Z3509,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,Z2681⟩,⟨⟨(R u70 Z674 70),Z3719,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1384,Z4094,Z1384,Z1384⟩,(R u71 Z2000 71),Z2800⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,Z1493,Z2267,(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,(R u128 Z1626 128),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z550,Z3566,Z550,Z550⟩,⟨Z1184,Z4042,Z1184,Z1184⟩,Z1869,Z2699⟩,⟨⟨(R u71 Z720 71),Z3763,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,Z4111,Z1406,Z1406⟩,Z2038,Z2818⟩,⟨⟨Z900,Z3905,Z900,Z900⟩,Z1519,Z2333,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3292 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z3927,Z939,Z939⟩,Z1544,Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3434,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),(R Z3996 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2647⟩,⟨⟨Z584,Z3618,Z584,Z584⟩,⟨(R (R Z1319 u89 89) u122 122),Z4063,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1926,Z2756⟩,⟨⟨Z763,Z3817,Z763,Z763⟩,⟨Z1428,Z4141,Z1428,Z1428⟩,(R (R u106 Z2169 106) u122 122),Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3308 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3944,Z972,Z972⟩,Z1571,Z2436⟩,⟨⟨(R u106 Z460 106),Z3472,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1118 7),Z4012,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1796 u97 97) u107 107),Z2663⟩,⟨⟨(R u6 Z644 6),Z3660,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4081 u109 109),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2784⟩,⟨⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),Z4157,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2233,Z2882⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3331,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,(R Z3962 u109 109),Z1000,Z1000⟩,Z1595,(R u128 Z2481 128)⟩,⟨⟨(R (R Z524 u73 73) u107 107),Z3515,(R (R Z524 u73 73) u107 107),(R (R Z524 u73 73) u107 107)⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,Z2685⟩,⟨⟨Z682,Z3733,Z682,Z682⟩,⟨Z1388,Z4098,Z1388,Z1388⟩,Z2005,Z2805⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,Z1502,Z2278,Z3052⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3384,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z3978,Z1043,Z1043⟩,Z1634,Z2600⟩,⟨⟨Z555,Z3577,Z555,Z555⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,(R Z1878 u5 5),Z2710⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,(R Z4125 u107 107),Z1410,Z1410⟩,Z2051,Z2823⟩,⟨⟨Z907,Z3909,Z907,Z907⟩,Z1525,Z2345,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3296 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z948,Z3931,Z948,Z948⟩,Z1550,Z2395⟩,⟨⟨(R u1 Z370 1),Z3441,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4000,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2651⟩,⟨⟨Z599,Z3625,Z599,Z599⟩,⟨Z1327,(R Z4068 u109 109),Z1327,Z1327⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨Z777,Z3827,Z777,Z777⟩,⟨Z1442,Z4145,Z1442,Z1442⟩,(R (R Z2191 u41 41) u59 59),Z2857⟩⟩,⟨⟨⟨Z163,(R u128 Z3312 128),Z163,Z163⟩,⟨Z976,Z3948,Z976,Z976⟩,Z1576,Z2450⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨(R u7 Z1127 7),Z4016,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1805,Z2667⟩,⟨⟨(R u6 Z653 6),Z3677,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1376,Z4085,Z1376,Z1376⟩,(R u7 Z1978 7),Z2788⟩,⟨⟨Z845,Z3873,Z845,Z845⟩,⟨Z1482,Z4161,Z1482,Z1482⟩,Z2243,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3339,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3966,Z1004,Z1004⟩,(R Z1610 u64 64),Z2560⟩,⟨⟨Z533,Z3531,Z533,Z533⟩,⟨Z1167,Z4033,Z1167,Z1167⟩,Z1847,Z2689⟩,⟨⟨(R u7 Z694 7),Z3741,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1392,(R Z4103 u107 107),Z1392,Z1392⟩,Z2019,Z2809⟩,⟨⟨Z886,Z3897,Z886,Z886⟩,Z1510,(R (R Z2297 u41 41) u61 61),(R (R Z3077 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3390,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z562,Z3591,Z562,Z562⟩,⟨Z1213,Z4050,Z1213,Z1213⟩,(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,⟨Z1414,(R Z4129 u107 107),Z1414,Z1414⟩,Z2061,Z2834⟩,⟨⟨Z916,Z3913,Z916,Z916⟩,Z1530,(R u106 Z2368 106),Z3231⟩⟩⟩,⟨⟨⟨⟨Z88,(R u128 Z3300 128),Z88,Z88⟩,⟨Z952,Z3935,Z952,Z952⟩,Z1559,Z2401⟩,⟨⟨Z422,Z3452,Z422,Z422⟩,⟨(R u70 Z1099 70),Z4004,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1758,Z2655⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3642,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4072,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1951 70),Z2767⟩,⟨⟨Z787,Z3831,Z787,Z787⟩,⟨(R (R Z1453 u25 25) u61 61),Z4149,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R Z2195 u59 59),Z2863⟩⟩,⟨⟨⟨Z189,(R u128 Z3316 128),Z189,Z189⟩,⟨Z981,Z3952,Z981,Z981⟩,Z1582,(R Z2459 u64 64)⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,⟨(R u71 Z1139 71),Z4020,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1824,Z2677⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1380,Z4089,Z1380,Z1380⟩,(R u71 Z1993 71),Z2793⟩,⟨⟨Z856,Z3877,Z856,Z856⟩,⟨Z1486,Z4165,Z1486,Z1486⟩,(R u106 Z2263 106),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z3970,Z1013,Z1013⟩,(R u128 Z1617 128),Z2583⟩,⟨⟨Z537,Z3546,Z537,Z537⟩,⟨Z1174,(R Z4038 u107 107),Z1174,Z1174⟩,Z1851,Z2694⟩,⟨⟨(R u7 Z706 7),Z3759,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1402,Z4107,Z1402,Z1402⟩,Z2028,Z2813⟩,⟨⟨Z896,Z3901,Z896,Z896⟩,Z1514,(R (R Z2302 u41 41) u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3408,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3986,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,Z2627⟩,⟨⟨Z574,Z3602,Z574,Z574⟩,⟨(R u58 Z1289 58),Z4055,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u6 Z1914 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z746,Z3801,Z746,Z746⟩,⟨Z1418,(R Z4133 u109 109),Z1418,Z1418⟩,(R u106 (R u105 Z2145 105) 106),Z2840⟩,⟨⟨Z925,(R Z3919 u107 107),Z925,Z925⟩,Z1535,Z2382,(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3247 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z3924,Z933,Z933⟩,Z1540,Z2387⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z3991,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u106 Z1733 106),(R Z2643 u113 113)⟩,⟨⟨Z579,Z3615,Z579,Z579⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,(R u6 Z1923 6),Z2753⟩,⟨⟨Z758,Z3809,Z758,Z758⟩,⟨Z1423,(R Z4138 u109 109),Z1423,Z1423⟩,(R u106 Z2154 106),Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3305 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z960,Z3941,Z960,Z960⟩,Z1565,(R (R Z2431 u107 107) u109 109)⟩,⟨⟨(R Z446 u42 42),Z3467,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1110,Z4009,Z1110,Z1110⟩,Z1772,Z2660⟩,⟨⟨(R u6 Z638 6),Z3654,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1365,Z4077,Z1365,Z1365⟩,(R u7 Z1967 7),Z2781⟩,⟨⟨(R u1 Z798 1),Z3860,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,Z2230,Z2878⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3321,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z995,(R Z3959 u107 107),Z995,Z995⟩,Z1587,Z2476⟩,⟨⟨Z495,Z3510,Z495,Z495⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,Z2682⟩,⟨⟨(R u70 Z676 70),Z3721,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1385,Z4095,Z1385,Z1385⟩,(R u71 Z2002 71),Z2801⟩,⟨⟨Z873,Z3882,Z873,Z873⟩,Z1494,Z2268,(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z3975,Z1037,Z1037⟩,(R u128 Z1628 128),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z551,Z3572,Z551,Z551⟩,⟨Z1186,Z4043,Z1186,Z1186⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨(R u71 Z721 71),Z3764,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1407,Z4112,Z1407,Z1407⟩,Z2042,Z2819⟩,⟨⟨Z902,Z3906,Z902,Z902⟩,Z1520,Z2337,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3293 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z3928,Z942,Z942⟩,Z1545,Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3436,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,(R Z3997 u109 109),Z1079,Z1079⟩,Z1747,Z2648⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,⟨(R (R Z1320 u89 89) u122 122),Z4064,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2757⟩,⟨⟨Z766,Z3823,Z766,Z766⟩,⟨Z1430,Z4142,Z1430,Z1430⟩,Z2175,Z2854⟩⟩,⟨⟨⟨Z141,(R u128 Z3309 128),Z141,Z141⟩,⟨Z973,Z3945,Z973,Z973⟩,Z1572,Z2439⟩,⟨⟨(R u106 Z463 106),Z3479,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u7 Z1120 7),Z4013,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1798 u97 97) u107 107),Z2664⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1373 u123 123),Z4082,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1974 7),Z2785⟩,⟨⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4158,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2240,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3333,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z3963,Z1001,Z1001⟩,Z1598,Z2483⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z3522,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2686⟩,⟨⟨Z686,Z3735,Z686,Z686⟩,⟨Z1389,Z4099,Z1389,Z1389⟩,Z2011,Z2806⟩,⟨⟨Z880,Z3886,Z880,Z880⟩,Z1506,Z2280,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3385,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z3979,Z1045,Z1045⟩,(R u1 Z1644 1),Z2613⟩,⟨⟨Z556,Z3578,Z556,Z556⟩,⟨Z1207,Z4047,Z1207,Z1207⟩,Z1881,Z2716⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,(R Z4126 u107 107),Z1411,Z1411⟩,Z2054,Z2824⟩,⟨⟨Z909,Z3910,Z909,Z909⟩,Z1526,(R Z2354 u42 42),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3297 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z3932,Z949,Z949⟩,Z1552,Z2396⟩,⟨⟨(R u1 Z379 1),Z3443,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4001,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,Z2652⟩,⟨⟨(R Z601 u5 5),Z3632,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,Z4069,Z1328,Z1328⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨Z778,Z3828,Z778,Z778⟩,⟨(R (R Z1450 u25 25) u61 61),Z4146,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R Z2192 u41 41),Z2858⟩⟩,⟨⟨⟨Z164,(R u128 Z3313 128),Z164,Z164⟩,⟨Z977,Z3949,Z977,Z977⟩,Z1578,Z2453⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,⟨(R u7 Z1129 7),Z4017,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1820,Z2674⟩,⟨⟨Z656,Z3684,Z656,Z656⟩,⟨Z1377,Z4086,Z1377,Z1377⟩,Z1979,Z2790⟩,⟨⟨Z846,Z3874,Z846,Z846⟩,⟨Z1483,Z4162,Z1483,Z1483⟩,(R u106 Z2260 106),Z2888⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3341,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,Z3967,Z1006,Z1006⟩,(R Z1611 u64 64),(R Z2564 u49 49)⟩,⟨⟨Z534,Z3534,Z534,Z534⟩,⟨Z1168,Z4034,Z1168,Z1168⟩,Z1848,Z2690⟩,⟨⟨(R u7 Z697 7),Z3742,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,(R Z4104 u109 109),Z1393,Z1393⟩,Z2022,Z2810⟩,⟨⟨Z889,Z3898,Z889,Z889⟩,Z1511,(R (R Z2299 u41 41) u61 61),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3401,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z3983,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R Z2619 u59 59)⟩,⟨⟨Z564,Z3593,Z564,Z564⟩,⟨Z1269,Z4051,Z1269,Z1269⟩,Z1905,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨Z1415,(R Z4130 u107 107),Z1415,Z1415⟩,Z2062,Z2837⟩,⟨⟨Z919,Z3914,Z919,Z919⟩,Z1531,(R u106 Z2372 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3301 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z3936,Z954,Z954⟩,Z1561,Z2416⟩,⟨⟨Z424,Z3458,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4005,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2656⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3645,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,⟨(R Z1347 u59 59),Z4073,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1952,Z2768⟩,⟨⟨Z789,Z3832,Z789,Z789⟩,⟨(R (R Z1454 u25 25) u61 61),Z4150,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2196 u41 41) u59 59),Z2865⟩⟩,⟨⟨⟨Z190,Z3317,Z190,Z190⟩,⟨Z985,Z3953,Z985,Z985⟩,Z1583,(R Z2460 u64 64)⟩,⟨⟨Z484,Z3501,Z484,Z484⟩,⟨(R u71 Z1142 71),(R Z4022 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1825,Z2678⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1381,Z4090,Z1381,Z1381⟩,(R u71 Z1994 71),Z2794⟩,⟨⟨Z858,Z3878,Z858,Z858⟩,⟨Z1488,Z4166,Z1488,Z1488⟩,(R u106 Z2264 106),Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z3971,Z1019,Z1019⟩,(R u128 Z1620 128),Z2586⟩,⟨⟨Z545,Z3550,Z545,Z545⟩,⟨Z1176,(R Z4039 u109 109),Z1176,Z1176⟩,Z1852,Z2695⟩,⟨⟨Z709,Z3760,Z709,Z709⟩,⟨Z1403,Z4108,Z1403,Z1403⟩,Z2033,Z2814⟩,⟨⟨Z897,Z3902,Z897,Z897⟩,Z1516,Z2329,Z3158⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3412,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1715 u42 42),Z2630⟩,⟨⟨Z575,Z3610,Z575,Z575⟩,⟨(R Z1290 u25 25),Z4056,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u6 Z1915 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z749,Z3803,Z749,Z749⟩,⟨Z1419,(R Z4134 u109 109),Z1419,Z1419⟩,(R u106 (R u105 Z2147 105) 106),Z2843⟩,⟨⟨Z926,(R Z3920 u107 107),Z926,Z926⟩,Z1536,Z2383,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477948 ok2477948)
